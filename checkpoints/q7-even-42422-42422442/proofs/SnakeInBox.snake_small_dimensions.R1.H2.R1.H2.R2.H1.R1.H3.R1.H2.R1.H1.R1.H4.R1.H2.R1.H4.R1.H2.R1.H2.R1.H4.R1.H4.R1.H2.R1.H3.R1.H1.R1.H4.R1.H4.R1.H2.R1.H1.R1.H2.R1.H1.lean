import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit012347
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

-- A reusable local statement. The two lists of six distinct neighbors
-- certify the decomposition directly, without choosing a cube isometry.
def neighborhood (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y
instance (x ns) : Decidable (neighborhood x ns) := by unfold neighborhood; infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem exclusive_demand (w : List Nat) (x y : Nat) (shared left right : List Nat)
    (nx : neighborhood x (shared ++ left)) (ny : neighborhood y (shared ++ right))
    (dx : w.countP (adjacent x) ≤ 2) (dy : w.countP (adjacent y) ≤ 2) :
    4 - missing w shared ≤ missing w left ∧
    4 - missing w shared ≤ missing w right := by
  have a := demand w _ x nx dx
  have c := demand w _ y ny dy
  rw [missing_append] at a c
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pair_geometry (b : Bool) :
    odd6 (fstPort b) = odd6 (sndPort b) ∧
    (List.range 6).countP (fstPort b ^^^ sndPort b).testBit = 2 ∧
    (common b).length = 2 ∧ (exclL b).length = 4 ∧ (exclR b).length = 4 ∧
    (region b).Nodup ∧
    neighborhood (fstPort b) (common b ++ exclL b) ∧
    neighborhood (sndPort b) (common b ++ exclR b) := by
  cases b <;> decide

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  obtain ⟨_,_,_,_,_,_,nx,ny⟩ := pair_geometry b
  obtain ⟨dl,dr⟩ := exclusive_demand w _ _ _ _ _ nx ny
    (degree _ (by cases b <;> decide)) (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at bound
  exact ⟨eight,dl,dr,by omega⟩
end Q7.Orbit012347
namespace Q7.Orbit012347
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit012347
namespace Cert012347
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert012347
namespace Q7.Orbit012347
open Cert012347
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s31695 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506553) (lf 57349) (lf 57349)) (node (lf 4094042149) (lf 13690830888) (lf 4094042149) (lf 4094042149)) (node (lf 130306960629957) (lf 14966636582) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584194637) (lf 129752305074196) (lf 7584194637) (lf 7584194637))) (node (node (lf 109961364447364) (lf 13422362659) (lf 109961364447364) (lf 109961364447364)) (node (lf 16443023509) (lf 7527136375461634375738) (lf 16443023509) (lf 16443023509)) (node (lf 64327135043605) (lf 6789032397843495747592) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662515) (lf 8560036937906308562980) (lf 16443662515) (lf 16443662515))) (node (node (lf 14295441557) (lf 7822320290746845429784) (lf 14295441557) (lf 14295441557)) (node (lf 69823216705591) (lf 8855446067257749012544) (lf 69823216705591) (lf 69823216705591)) (node (lf 614427) (lf 6493893502061884063756) (lf 614427) (lf 614427)) (node (lf 14093884496544365527102) (lf 97868346441776) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 120957017735308) (lf 105563719991326) (lf 120957017735308) (lf 120957017735308)) (node (lf 1630279) (lf 9372063005305799114848) (lf 1630279) (lf 1630279)) (node (lf 7047258149) (lf 114358605185036) (lf 7047258149) (lf 7047258149)) (node (lf 3522881) (lf 134152767569976) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630585349) (lf 10200834072) (lf 4630585349) (lf 4630585349)) (node (lf 16040468647) (lf 1144046255204073512) (lf 16040468647) (lf 16040468647)) (node (lf 100949364644899552838074382) (lf 1099000916437008432) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13503584176538450182222) (lf 1044926383753330726) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1171471) (lf 6715326495137909162008) (lf 1171471) (lf 1171471)) (node (lf 7010591510958326464662) (lf 8265060181606887161914) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 581655) (lf 882793497022201864) (lf 581655) (lf 581655)) (node (lf 1117027414004498644) (lf 855774093315112996) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10671546503) (lf 8265096191712208519192) (lf 10671546503) (lf 10671546503)) (node (lf 12819325087) (lf 9150512912042392404040) (lf 12819325087) (lf 12819325087)) (node (lf 9224371956932425629850) (lf 1062937482385784844) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3547567) (lf 11811651632) (lf 3547567) (lf 3547567))) (node (node (lf 8191210140077751713934) (lf 8855446048566051340318) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 57729259970569) (lf 950360685840629772) (lf 57729259970569) (lf 57729259970569)) (node (lf 9003074085041038983332) (lf 8707601871202370748430) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3539277) (lf 15570108476) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1105927) (lf 1597480) (lf 1105927) (lf 1105927)) (node (lf 401449) (lf 7600923349557583544374) (lf 401449) (lf 401449)) (node (lf 62128917192783) (lf 122609505796156) (lf 62128917192783) (lf 62128917192783)) (node (lf 1974385) (lf 882806692772347960) (lf 1974385) (lf 1974385))) (node (node (lf 3288457225) (lf 1116976278524985368) (lf 3288457225) (lf 3288457225)) (node (lf 66524279021593) (lf 9150593969139103825978) (lf 66524279021593) (lf 66524279021593)) (node (lf 2023575) (lf 6789194527430081380360) (lf 2023575) (lf 2023575)) (node (lf 9372063017957968363702) (lf 134151425392676) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 101715631349897) (lf 837756396002148382) (lf 101715631349897) (lf 101715631349897)) (node (lf 1441187619047669808) (lf 8855365009061525962828) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1827023) (lf 6789194529629104635916) (lf 1827023) (lf 1827023)) (node (lf 3522841) (lf 9003056039848619868208) (lf 3522841) (lf 3522841))) (node (node (lf 15302172804) (lf 1008906378532012072) (lf 15302172804) (lf 15302172804)) (node (lf 7969930299079227113608) (lf 950356288330924052) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66528037642343) (lf 104463134605326) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473761) (lf 127556503011396) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1122313) (lf 1008913531397734458) (lf 1122313) (lf 1122313)) (node (lf 12282388627) (lf 9371873831031705026614) (lf 12282388627) (lf 12282388627)) (node (lf 132505178595529) (lf 1062977069569114216) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192107185) (lf 1062957274937262148) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12013756563) (lf 7527109335172172431384) (lf 12013756563) (lf 12013756563)) (node (lf 12819325107) (lf 7600977398250670227520) (lf 12819325107) (lf 12819325107)) (node (lf 14564368537) (lf 9127297032) (lf 14564368537) (lf 14564368537)) (node (lf 1121531562716496056) (lf 11140562982) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1532059) (lf 8855256897381701435422) (lf 1532059) (lf 1532059)) (node (lf 1613893) (lf 9150666037728258162766) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 8707691942095406694412) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195187) (lf 12348522552) (lf 3195187) (lf 3195187))) (node (node (lf 57727112241161) (lf 954868679756480552) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928551710733) (lf 950356289404665892) (lf 59928551710733) (lf 59928551710733)) (node (lf 1117020816129425608) (lf 96766955749396) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3285391) (lf 130857453863016) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (node (lf 7315365937) (lf 1117005965339246632) (lf 7315365937) (lf 7315365937)) (node (lf 8707854109071898132676) (lf 122607358148656) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1080994218402152652) (lf 828752502127525924) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1155211) (lf 1080977173353726030) (lf 1155211) (lf 1155211)) (node (lf 134152365310100) (lf 9150449853951027707962) (lf 134152365310100) (lf 134152365310100)) (node (lf 134704470204565) (lf 8707493781512778776584) (lf 134704470204565) (lf 134704470204565)) (node (lf 66528306159701) (lf 7010555471708161441828) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 14295408773) (lf 109961363914776) (lf 14295408773) (lf 14295408773)) (node (lf 12953575611) (lf 9150666030031676768320) (lf 12953575611) (lf 12953575611)) (node (lf 1810643) (lf 8707502790911056789516) (lf 1810643) (lf 1810643)) (node (lf 140204310388927) (lf 7674674293757002055728) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10551960965571011592206) (lf 8265042151815214858270) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 13893181639) (lf 139654620758136) (lf 13893181639) (lf 13893181639)) (node (lf 7852564517) (lf 9003074034455920082956) (lf 7852564517) (lf 7852564517)) (node (lf 3227973) (lf 1098982770468175932) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630814725) (lf 878307491057238046) (lf 4630814725) (lf 4630814725)) (node (lf 1564839) (lf 7084387493895012302902) (lf 1564839) (lf 1564839)) (node (lf 8781650092566125297862) (lf 1062965522482430002) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203907735783) (lf 96767761154096) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 5301854223) (lf 8264852997332330070040) (lf 5301854223) (lf 5301854223)) (node (lf 9076653869361651826838) (lf 9371864826031473524794) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827033) (lf 6493992579054663139336) (lf 1827033) (lf 1827033)) (node (lf 8121147495) (lf 11006345252) (lf 8121147495) (lf 8121147495))) (node (node (lf 1253401) (lf 9371900836136794882072) (lf 1253401) (lf 1253401)) (node (lf 17114325175) (lf 9150539933640156676168) (lf 17114325175) (lf 17114325175)) (node (lf 6241820749) (lf 6789140486433576091660) (lf 6241820749) (lf 6241820749)) (node (lf 3440913) (lf 9002866888664269963312) (lf 3440913) (lf 3440913))) (node (node (lf 106113677910169) (lf 9150666011339979096094) (lf 106113677910169) (lf 106113677910169)) (node (lf 99135754527523827993837576) (lf 950373879980359692) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7449927719) (lf 7674638246268285353998) (lf 7449927719) (lf 7449927719)) (node (lf 3457359) (lf 15972810812) (lf 3457359) (lf 3457359)))) (node (node (node (lf 2617368583) (lf 918841538581725238) (lf 2617368583) (lf 2617368583)) (node (lf 925745) (lf 105565330604086) (lf 925745) (lf 925745)) (node (lf 62127843418185) (lf 134154579509308) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856913489) (lf 104464342564924) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5435924489) (lf 7084369463003828371480) (lf 5435924489) (lf 5435924489)) (node (lf 16711622839) (lf 131953878499386) (lf 16711622839) (lf 16711622839)) (node (lf 5973385289) (lf 8560081958509419560968) (lf 5973385289) (lf 5973385289)) (node (lf 13872496543863466164312) (lf 8560081975002093977638) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 7969714099905612644488) (lf 927828389891735582) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 106115691323553) (lf 123158993305676) (lf 106115691323553) (lf 106115691323553)) (node (lf 12986944728738600517712) (lf 7674638245168773726220) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3473695) (lf 129754184122416) (lf 3473695) (lf 3473695))) (node (node (lf 15503646887) (lf 864793387331960872) (lf 15503646887) (lf 15503646887)) (node (lf 8560262142083443753096) (lf 116009483894820) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 66527500509225) (lf 129751902421006) (lf 66527500509225) (lf 66527500509225)) (node (lf 3162467) (lf 8707908152260916215888) (lf 3162467) (lf 3162467)))) (node (node (node (lf 2751668233) (lf 13087752250) (lf 2751668233) (lf 2751668233)) (node (lf 102816619585683) (lf 9371900852629469298742) (lf 102816619585683) (lf 102816619585683)) (node (lf 132506252353741) (lf 1099008065611399276) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507057856721) (lf 1071971071261786192) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 46730922074117) (lf 8855274908481676066840) (lf 46730922074117) (lf 46730922074117)) (node (lf 16845856947) (lf 112163071557696) (lf 16845856947) (lf 16845856947)) (node (lf 16711885001) (lf 7674728314962298044424) (lf 16711885001) (lf 16711885001)) (node (lf 8523833451) (lf 8560172046994641551398) (lf 8523833451) (lf 8523833451))) (node (node (lf 12550627475) (lf 7084387480700872769566) (lf 12550627475) (lf 12550627475)) (node (lf 97926681115943859833552900) (lf 9372062995410194464846) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876163) (lf 936825693676208140) (lf 1876163) (lf 1876163)) (node (lf 3359031) (lf 7674728341350577111096) (lf 3359031) (lf 3359031))) (node (node (lf 31338833158153) (lf 12885426216) (lf 31338833158153) (lf 31338833158153)) (node (lf 59928551661581) (lf 122606552842276) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040960235) (lf 8781478922788425629716) (lf 16040960235) (lf 16040960235)) (node (lf 3457393) (lf 134156391448686) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1597575) (lf 3441023) (lf 1597575) (lf 1597575)) (node (lf 7315169293) (lf 1117009263874179112) (lf 7315169293) (lf 7315169293)) (node (lf 8707854107422429315212) (lf 950373882396278832) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 130307833233612) (lf 936838893184614436) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 1663115) (lf 15033983072) (lf 1663115) (lf 1663115)) (node (lf 34638441930791) (lf 7600959380553625829434) (lf 34638441930791) (lf 34638441930791)) (node (lf 9002984002601856041108) (lf 6493893499862860808200) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1675405039932047444) (lf 96768029491236) (lf 1675405039932047444) (lf 1675405039932047444))) (node (node (lf 2080563219) (lf 8855355973274968883224) (lf 2080563219) (lf 2080563219)) (node (lf 106115691372703) (lf 139650862661696) (lf 106115691372703) (lf 106115691372703)) (node (lf 2056415) (lf 8707529812508821061644) (lf 2056415) (lf 2056415)) (node (lf 1148553160883421374) (lf 101166881374256) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 86441664369572064459407374) (lf 9371846796239801221150) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 13893165191) (lf 14161084424) (lf 13893165191) (lf 13893165191)) (node (lf 15638241477) (lf 6789068429939049660430) (lf 15638241477) (lf 15638241477)) (node (lf 3293511) (lf 1062957271447273532) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221568645) (lf 1080971123556745246) (lf 13221568645) (lf 13221568645)) (node (lf 1958079) (lf 7822257256844736544822) (lf 1958079) (lf 1958079)) (node (lf 8781650092016033906830) (lf 1004407182856798264) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17114734831) (lf 1044931881311469616) (lf 17114734831) (lf 17114734831))) (node (node (lf 10671480967) (lf 837753097467265048) (lf 10671480967) (lf 10671480967)) (node (lf 35737953558553) (lf 9150512904345811009594) (lf 35737953558553) (lf 35737953558553)) (node (lf 1728711) (lf 8707601867903835865096) (lf 1728711) (lf 1728711)) (node (lf 17114800375) (lf 8560226089090658467876) (lf 17114800375) (lf 17114800375))) (node (node (lf 10330573011789929414664) (lf 9371954879332323426328) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1581121) (lf 123158724870216) (lf 1581121) (lf 1581121)) (node (lf 14832804045) (lf 8560027917512914272268) (lf 14832804045) (lf 14832804045)) (node (lf 3178773) (lf 8707746005082144538672) (lf 3178773) (lf 3178773))) (node (node (lf 123708011454617) (lf 9372062969021915398174) (lf 123708011454617) (lf 123708011454617)) (node (lf 114912455614601) (lf 14161117196) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257863) (lf 828740400788733966) (lf 15638257863) (lf 15638257863)) (node (lf 3359063) (lf 8707800055974254477374) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11208302727) (lf 1080971125167358006) (lf 11208302727) (lf 11208302727)) (node (lf 7583834161) (lf 109963377180726) (lf 7583834161) (lf 7583834161)) (node (lf 62128917192777) (lf 1826876) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722695729) (lf 129753110380604) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1225023080049508360) (lf 7822239225953552613400) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 12953526425) (lf 139650460008506) (lf 12953526425) (lf 12953526425)) (node (lf 8120967257) (lf 8560117987306438590472) (lf 8120967257) (lf 8120967257)) (node (lf 136905775456441) (lf 7674674288259443916838) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 7969822190145161560200) (lf 1116979577059868702) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 106115624272032) (lf 136353133035596) (lf 106115624272032) (lf 106115624272032)) (node (lf 1585320401457315920) (lf 9002803818478277361676) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3195173) (lf 127555295051826) (lf 3195173) (lf 3195173))) (node (node (lf 31338833174565) (lf 1008908577555300392) (lf 31338833174565) (lf 31338833174565)) (node (lf 5167996939) (lf 14161281084) (lf 5167996939) (lf 5167996939)) (node (lf 132506789404873) (lf 90169885884436) (lf 132506789404873) (lf 132506789404873)) (node (lf 3178857) (lf 8781713142954398154832) (lf 3178857) (lf 3178857)))) (node (node (node (lf 79791760605869319544422404) (lf 954870336271843392) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12416606357) (lf 9371954895824997842998) (lf 12416606357) (lf 12416606357)) (node (lf 1080987069898670284) (lf 15973736558) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1085498367919587536) (lf 15570567272) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10268876947) (lf 7379562404179991855128) (lf 10268876947) (lf 10268876947)) (node (lf 1564735) (lf 8855365002464456196160) (lf 1564735) (lf 1564735)) (node (lf 761939) (lf 114358336749576) (lf 761939) (lf 761939)) (node (lf 17114816699) (lf 8707800042780114944038) (lf 17114816699) (lf 17114816699))) (node (node (lf 10403094669) (lf 102265185058846) (lf 10403094669) (lf 10403094669)) (node (lf 117111478853765) (lf 131955623329876) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990891) (lf 1098955282677465100) (lf 1990891) (lf 1990891)) (node (lf 3359035) (lf 8707800052675719594040) (lf 3359035) (lf 3359035))) (node (node (lf 57728186064937) (lf 954873077803057192) (lf 57728186064937) (lf 57728186064937)) (node (lf 114912724082829) (lf 1062965521542905892) (lf 114912724082829) (lf 114912724082829)) (node (lf 16846282987) (lf 1044916484390223892) (lf 16846282987) (lf 16846282987)) (lf 3277173)))) (node (node (node (node (lf 873778601320824964) (lf 878301993096364056) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 1450127) (lf 15033172008) (lf 1450127) (lf 1450127)) (node (lf 100949364644900102929465414) (lf 1062972119417978928) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69826438324303) (lf 792724804620124198) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 630797) (lf 17046683683) (lf 630797) (lf 630797)) (node (lf 93696104730989123407757334) (lf 9150485882748046737466) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 729111) (lf 738678308946083848) (lf 729111) (lf 729111)) (node (lf 136905641205973) (lf 7674674287159932289060) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10268893319) (lf 8855364980474223640600) (lf 10268893319) (lf 10268893319)) (node (lf 140200686117023) (lf 9150503904843137646664) (lf 140200686117023) (lf 140200686117023)) (node (lf 1728667) (lf 828750301762093068) (lf 1728667) (lf 1728667)) (node (lf 3285391) (lf 1044931877553012784) (lf 3285391) (lf 3285391))) (node (node (lf 8191075032088930599054) (lf 8265069173412979130398) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 57729796874311) (lf 950350790235832332) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676901) (lf 936836692953399310) (lf 15906676901) (lf 15906676901)) (node (lf 3457353) (lf 1098992666072973372) (lf 3457353) (lf 3457353)))) (node (node (node (lf 11074183301) (lf 107214866432040) (lf 11074183301) (lf 11074183301)) (node (lf 16040583311) (lf 102266795671606) (lf 16040583311) (lf 16040583311)) (node (lf 5436465229) (lf 14966784056) (lf 5436465229) (lf 5436465229)) (node (lf 17114718439) (lf 11812470832) (lf 17114718439) (lf 17114718439))) (node (node (lf 927828394254614662) (lf 927825091356852248) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 66524279136281) (lf 8855392020763685584954) (lf 66524279136281) (lf 66524279136281)) (node (lf 2023647) (lf 747672308961034248) (lf 2023647) (lf 2023647)) (node (lf 16577880247) (lf 127554355527716) (lf 16577880247) (lf 16577880247))) (node (node (lf 88520954929289) (lf 136349643374616) (lf 88520954929289) (lf 88520954929289)) (node (lf 35738222010417) (lf 136352864600136) (lf 35738222010417) (lf 35738222010417)) (node (lf 778319) (lf 6789149493632830849036) (lf 778319) (lf 778319)) (node (lf 3408153) (lf 8781587024572645507120) (lf 3408153) (lf 3408153))) (node (node (lf 417827) (lf 900819985864507432) (lf 417827) (lf 417827)) (node (lf 119311039013001) (lf 1004403881503293454) (lf 119311039013001) (lf 119311039013001)) (node (lf 16577781927) (lf 101164599672846) (lf 16577781927) (lf 16577781927)) (node (lf 3318163) (lf 127556100358206) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355835527) (lf 1144021519950659638) (lf 13355835527) (lf 13355835527)) (node (lf 11289668611578869858322) (lf 8265069186607118663734) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 114912858317001) (lf 14966833214) (lf 114912858317001) (lf 114912858317001)) (node (lf 13577312605488242360368) (lf 1044939577892864062) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 3422724115) (lf 100065759117336) (lf 3422724115) (lf 3422724115)) (node (lf 1116998273120780440) (lf 8265042170506912530496) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 8120901657) (lf 882780298319200264) (lf 8120901657) (lf 8120901657)) (node (lf 1121531563521933528) (lf 855775192826740774) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 3959676955) (lf 7084369466302363254814) (lf 3959676955) (lf 3959676955)) (node (lf 581699) (lf 116562057658446) (lf 581699) (lf 581699)) (node (lf 1013431976714764448) (lf 828739301277106188) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3309863) (lf 1044936275599523896) (lf 3309863) (lf 3309863))) (node (node (lf 26940786663433) (lf 1144016568389681192) (lf 26940786663433) (lf 26940786663433)) (node (lf 15772278987) (lf 129756533358700) (lf 15772278987) (lf 15772278987)) (node (lf 136904835899593) (lf 6789194534027151147028) (lf 136904835899593) (lf 136904835899593)) (node (lf 3195245) (lf 130855843250256) (lf 3195245) (lf 3195245)))) (node (node (node (lf 900803497552822404) (lf 1144021520621748288) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 16443138197) (lf 136351656640566) (lf 16443138197) (lf 16443138197)) (node (lf 1745107) (lf 720652915320127496) (lf 1745107) (lf 1745107)) (node (lf 1085498367650955440) (lf 6494001601647080685604) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10268876933) (lf 9150449835259330035736) (lf 10268876933) (lf 10268876933)) (node (lf 35738356211743) (lf 8265096213702441074752) (lf 35738356211743) (lf 35738356211743)) (node (lf 680011) (lf 130851011411976) (lf 680011) (lf 680011)) (node (lf 2089087) (lf 129753513033766) (lf 2089087) (lf 2089087))) (node (node (lf 14832279693) (lf 7600923336363444011038) (lf 14832279693) (lf 14832279693)) (node (lf 7822338331541218279556) (lf 9150666047623862812768) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876069) (lf 104463000387596) (lf 1876069) (lf 1876069)) (node (lf 3408193) (lf 127555697705016) (lf 3408193) (lf 3408193))) (node (node (lf 89464347826477860678565896) (lf 1144024264971190312) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 130306155323589) (lf 1004399485067329574) (lf 130306155323589) (lf 130306155323589)) (node (lf 1925323) (lf 104463537258516) (lf 1925323) (lf 1925323)) (lf 3408249))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3539321) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288637453) (lf 1144026463994478632) (lf 3288637453) (lf 3288637453)) (node (lf 121509793800333) (lf 950360688256548912) (lf 121509793800333) (lf 121509793800333)) (node (lf 13429734148749317144652) (lf 130851816718356) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 9814001127880497659915) (lf 13422362691) (lf 9814001127880497659915) (lf 9814001127880497659915)) (node (lf 101167016476820) (lf 7600923351756606799930) (lf 101167016476820) (lf 101167016476820)) (node (lf 102762974726248130400632900) (lf 630578718649188360) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16846315699) (lf 91270471270436) (lf 16846315699) (lf 16846315699))) (node (node (lf 1220741) (lf 8265042148516679974936) (lf 1220741) (lf 1220741)) (node (lf 69823216705567) (lf 9150593972437638709312) (lf 69823216705567) (lf 69823216705567)) (node (lf 1007643) (lf 6789041407241773760524) (lf 1007643) (lf 1007643)) (node (lf 14093884494345342271550) (lf 828759092486406192) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 120956615032972) (lf 9371810767442782191646) (lf 120956615032972) (lf 120956615032972)) (node (lf 5302198343) (lf 139653010145376) (lf 5302198343) (lf 5302198343)) (node (lf 7315693637) (lf 8707908114877520871436) (lf 7315693637) (lf 7315693637)) (node (lf 3547567) (lf 882809985133166652) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483134469) (lf 10201096216) (lf 2483134469) (lf 2483134469)) (node (lf 12819243151) (lf 16643981352) (lf 12819243151) (lf 12819243151)) (node (lf 114912858300559) (lf 14161412144) (lf 114912858300559) (lf 114912858300559)) (node (lf 140203907735787) (lf 11141382182) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 2080497675) (lf 7084261376612771282968) (lf 2080497675) (lf 2080497675)) (node (lf 9076653869361651925158) (lf 8855355991966666555450) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 974871) (lf 1044923083607834632) (lf 974871) (lf 974871)) (node (lf 2023543) (lf 936838887815741476) (lf 2023543) (lf 2023543))) (node (node (lf 12282224791) (lf 8855392002071987912728) (lf 12282224791) (lf 12282224791)) (node (lf 17114325179) (lf 113263120072776) (lf 17114325179) (lf 17114325179)) (node (lf 1810525) (lf 10738565132) (lf 1810525) (lf 1810525)) (node (lf 3326217) (lf 7674701315354766327856) (lf 3326217) (lf 3326217))) (node (node (lf 10805829785) (lf 9150593953745941037086) (lf 10805829785) (lf 10805829785)) (node (lf 57729796874249) (lf 116007872462860) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449944167) (lf 90169483231246) (lf 7449944167) (lf 7449944167)) (node (lf 3359055) (lf 1071986461069115452) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1006706695) (lf 139651063988264) (lf 1006706695) (lf 1006706695)) (node (lf 7583703081) (lf 7822284278442500816950) (lf 7583703081) (lf 7583703081)) (node (lf 6510223439) (lf 127557509644348) (lf 6510223439) (lf 6510223439)) (node (lf 62129856946281) (lf 1044936279357980728) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5435940873) (lf 10200875032) (lf 5435940873) (lf 5435940873)) (node (lf 11511308769138242404392) (lf 123157785346106) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 9076798002143725928598) (lf 792708305234821128) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2039929) (lf 6789194543922755797030) (lf 2039929) (lf 2039929))) (node (node (lf 119307817394313) (lf 864777994169024542) (lf 119307817394313) (lf 119307817394313)) (node (lf 1441187618913452080) (lf 113263388508236) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 2089183) (lf 792710504258076684) (lf 2089183) (lf 2089183)) (node (lf 3359007) (lf 127555160834096) (lf 3359007) (lf 3359007))) (node (node (lf 10847144904496058220550) (lf 1080963973643681832) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8560226109437932765320) (lf 1004399483859370004) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66528037642313) (lf 107761669537806) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490145) (lf 129755526299716) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1677795335) (lf 1080971125435793466) (lf 1677795335) (lf 1677795335)) (node (lf 16308953267) (lf 8265096208204882935862) (lf 16308953267) (lf 16308953267)) (node (lf 132506252353743) (lf 15570985064) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192074449) (lf 13154648132) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7748434236364146507923) (lf 7600896311467144855576) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819325083) (lf 8265060184905422045248) (lf 12819325083) (lf 12819325083)) (node (lf 15101272265) (lf 7231979435594699227144) (lf 15101272265) (lf 15101272265)) (node (lf 1121530463204868280) (lf 7231979452087373643814) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 10671579283) (lf 9150404802561591132190) (lf 10671579283) (lf 10671579283)) (node (lf 46734412161093) (lf 131955220676686) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892581) (lf 101164465455116) (lf 1892581) (lf 1892581)) (node (lf 3277107) (lf 7231979461982978293816) (lf 3277107) (lf 3277107))) (node (node (lf 31339370061861) (lf 1008911876090232872) (lf 31339370061861) (lf 31339370061861)) (node (lf 59928820162629) (lf 1004399484933111844) (lf 59928820162629) (lf 59928820162629)) (node (lf 1117024664621465800) (lf 828743699323617300) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3309935) (lf 134155988795496) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1597573) (lf 3359103) (lf 1597573) (lf 1597573)) (node (lf 7315267597) (lf 13825065000) (lf 7315267597) (lf 7315267597)) (node (lf 8117504253868195217548) (lf 1004407182319927344) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 131957302051044) (lf 90170691387428) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 13624254603) (lf 1117005970372755534) (lf 13624254603) (lf 13624254603)) (node (lf 134152767963284) (lf 105565599039546) (lf 134152767963284) (lf 134152767963284)) (node (lf 9003002018649834406084) (lf 9002641686692668473352) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 66528306045013) (lf 7674638258362913259556) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1237015) (lf 9371846792941266337816) (lf 1237015) (lf 1237015)) (node (lf 106115691405471) (lf 131954281152576) (lf 106115691405471) (lf 106115691405471)) (node (lf 1810635) (lf 78074720927756) (lf 1810635) (lf 1810635)) (node (lf 1148555360443678942) (lf 8560118009296671146032) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10551960982613777399830) (lf 8855337962174994251806) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 15503794375) (lf 1004392885984198664) (lf 15503794375) (lf 15503794375)) (node (lf 6778560549) (lf 129751768203276) (lf 6778560549) (lf 6778560549)) (node (lf 3260741) (lf 12751192124) (lf 3260741) (lf 3260741)))) (node (node (node (lf 9463472261) (lf 900827138461597726) (lf 9463472261) (lf 9463472261)) (node (lf 1368207) (lf 7379535399074901999670) (lf 1368207) (lf 1368207)) (node (lf 8191291231262545068174) (lf 116010825252920) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507192058063) (lf 855780696961564720) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10671480971) (lf 86871619387416) (lf 10671480971) (lf 10671480971)) (node (lf 9076653868811560468630) (lf 7822347331036307374138) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777863) (lf 6789140484234552836104) (lf 1777863) (lf 1777863)) (node (lf 8121147447) (lf 8707718976887310499876) (lf 8121147447) (lf 8121147447))) (node (node (lf 13745439023113) (lf 8855446045267516456984) (lf 13745439023113) (lf 13745439023113)) (node (lf 140200551833759) (lf 116561655005256) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101305045) (lf 738667308729532428) (lf 15101305045) (lf 15101305045)) (node (lf 3457297) (lf 104465416306736) (lf 3457297) (lf 3457297))) (node (node (lf 12953329817) (lf 131951999451166) (lf 12953329817) (lf 12953329817)) (node (lf 99135754527527676485877768) (lf 1044951121422778380) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 6912794663) (lf 9002803819577788989454) (lf 6912794663) (lf 6912794663)) (node (lf 3539279) (lf 16375513148) (lf 3539279) (lf 3539279)))) (node (node (node (lf 4765048839) (lf 954870335600754742) (lf 4765048839) (lf 4765048839)) (node (lf 4362477609) (lf 9371810780636921724982) (lf 4362477609) (lf 4362477609)) (node (lf 5436448841) (lf 679996) (lf 5436448841) (lf 5436448841)) (node (lf 62129856913457) (lf 107762877497404) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5436219405) (lf 7379517368183718068248) (lf 5436219405) (lf 5436219405)) (node (lf 106115288719513) (lf 9372026955618059157562) (lf 106115288719513) (lf 106115288719513)) (node (lf 8120901717) (lf 8707655911099364409352) (lf 8120901717) (lf 8120901717)) (node (lf 13872496543863466033208) (lf 8707655927592038826022) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 7969822190145161576596) (lf 954849988058611742) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 106115288670369) (lf 9371954907919625748556) (lf 106115288670369) (lf 106115288670369)) (node (lf 12986944728738600517712) (lf 8560081960708442816524) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3490079) (lf 130853695766576) (lf 3490079) (lf 3490079))) (node (node (lf 15503515783) (lf 900822184887795752) (lf 15503515783) (lf 15503515783)) (node (lf 1663051) (lf 122606553661476) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205487820840) (lf 130851414065166) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3195235) (lf 8781695128555888640080) (lf 3195235) (lf 3195235)))) (node (node (node (lf 4899151881) (lf 1144021520219095098) (lf 4899151881) (lf 4899151881)) (node (lf 133603213631667) (lf 8855446061760190873654) (lf 133603213631667) (lf 133603213631667)) (node (lf 132506252353737) (lf 1099008066416705644) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057856689) (lf 1098992669026058320) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10182981044251920580612) (lf 9150422813661565763608) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1126004372998078618) (lf 9371864829330008408128) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14564270233) (lf 107761266884616) (lf 14564270233) (lf 14564270233)) (node (lf 8523833403) (lf 8781532975879558823974) (lf 8523833403) (lf 8523833403))) (node (node (lf 12550627467) (lf 7379535385880762466334) (lf 12550627467) (lf 12550627467)) (node (lf 117111747322053) (lf 139651802185806) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925351) (lf 1044912086343712780) (lf 1925351) (lf 1925351)) (node (lf 3424567) (lf 8781532985775163473976) (lf 3424567) (lf 3424567))) (node (node (lf 57728185999397) (lf 1144019866924613672) (lf 57728185999397) (lf 57728185999397)) (node (lf 100344237589254090412032012) (lf 1004407181514620964) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16846266603) (lf 101165002326036) (lf 16846266603) (lf 16846266603)) (lf 3482023)))) (node (node (node (node (lf 1204363) (lf 3473791) (lf 1204363) (lf 1204363)) (node (lf 7315365901) (lf 14227767336) (lf 7315365901) (lf 7315365901)) (node (lf 8707854109071898083468) (lf 1004417077924724784) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 131957302001868) (lf 1044925284241702948) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 1155085) (lf 16107724912) (lf 1155085) (lf 1155085)) (node (lf 34638307680295) (lf 7822320309438543102010) (lf 34638307680295) (lf 34638307680295)) (node (lf 9003002017000365523092) (lf 78074452492296) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905641320661) (lf 97867541135396) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 3691241495) (lf 9150503878454858579992) (lf 3691241495) (lf 3691241495)) (node (lf 140200686117047) (lf 7600977402648716738632) (lf 140200686117047) (lf 140200686117047)) (node (lf 1826971) (lf 81373255860236) (lf 1826971) (lf 1826971)) (node (lf 9408965512754617893054) (lf 855780690384879664) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 88521357582479) (lf 8265060166213724373022) (lf 88521357582479) (lf 88521357582479)) (node (lf 15503777927) (lf 14966390792) (lf 15503777927) (lf 15503777927)) (node (lf 15638241445) (lf 738678309348737038) (lf 15638241445) (lf 15638241445)) (node (lf 3342663) (lf 1098986069003108412) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10000375941) (lf 13087522846) (lf 10000375941) (lf 10000375941)) (node (lf 1958031) (lf 8264979114614571089974) (lf 1958031) (lf 1958031)) (node (lf 1712209) (lf 1044957721445335096) (lf 1712209) (lf 1712209)) (node (lf 16175194319) (lf 1062946279820984368) (lf 16175194319) (lf 16175194319))) (node (node (lf 113810124955783) (lf 864774695634141208) (lf 113810124955783) (lf 113810124955783)) (node (lf 66524816023607) (lf 113262180548666) (lf 66524816023607) (lf 66524816023607)) (node (lf 2023635) (lf 90169080578056) (lf 2023635) (lf 2023635)) (node (lf 16712130791) (lf 8707800041680603316260) (lf 16712130791) (lf 16712130791))) (node (node (lf 10330573028832560988180) (lf 9150666008041444212760) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35738356260921) (lf 9150666034429723279432) (lf 35738356260921) (lf 35738356260921)) (node (lf 1810645) (lf 8707601870102859120652) (lf 1810645) (lf 1810645)) (node (lf 3277077) (lf 107763951239216) (lf 3277077) (lf 3277077))) (node (node (lf 1008911880453079192) (lf 139648580960286) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 128106595147913) (lf 122606285078542) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257831) (lf 7231952417295469838350) (lf 15638257831) (lf 15638257831)) (node (lf 3424599) (lf 114361960628286) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13355786375) (lf 12214255651) (lf 13355786375) (lf 13355786375)) (node (lf 16174817457) (lf 9371846809433940754486) (lf 16174817457) (lf 16174817457)) (node (lf 6510223433) (lf 950373883335802942) (lf 6510223433) (lf 6510223433)) (node (lf 62129722499121) (lf 1310780) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1225023082331226124) (lf 8264961083723387158552) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 16711688377) (lf 7527172407557188288576) (lf 16711688377) (lf 16711688377)) (node (lf 6510288921) (lf 8707691939896383438856) (lf 6510288921) (lf 6510288921)) (node (lf 136905641238745) (lf 8560118003799113007142) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1269787) (lf 10603528222) (lf 1269787) (lf 1269787)) (node (lf 106115624206496) (lf 9372062994310682837068) (lf 106115624206496) (lf 106115624206496)) (node (lf 123709622460577) (lf 96766418878476) (lf 123709622460577) (lf 123709622460577)) (node (lf 3326245) (lf 855785088431390776) (lf 3326245) (lf 3326245))) (node (node (lf 22542605918217) (lf 1080966172666970152) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893214411) (lf 14966587452) (lf 13893214411) (lf 13893214411)) (node (lf 136904835915977) (lf 747678906030800916) (lf 136904835915977) (lf 136904835915977)) (node (lf 3211625) (lf 9003074071839315427408) (lf 3211625) (lf 3211625)))) (node (node (node (lf 110511187370119) (lf 1008913531800387648) (lf 110511187370119) (lf 110511187370119)) (node (lf 16443187379) (lf 9150666024534118629430) (lf 16443187379) (lf 16443187379)) (node (lf 1080987069898670280) (lf 16376291444) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1085498367919587504) (lf 15839002732) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10268876947) (lf 7527136356769936703512) (lf 10268876947) (lf 10268876947)) (node (lf 35738356244535) (lf 9150512907644345892928) (lf 35738356244535) (lf 35738356244535)) (node (lf 761931) (lf 8707908112678497615880) (lf 761931) (lf 761931)) (node (lf 16846315707) (lf 9002947947960004640806) (lf 16846315707) (lf 16846315707))) (node (node (lf 10805747853) (lf 9371783745845017919518) (lf 10805747853) (lf 10805747853)) (node (lf 125908377247941) (lf 9372026969911710318676) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925315) (lf 9395732492) (lf 1925315) (lf 1925315)) (node (lf 3178813) (lf 9002947957855609290808) (lf 3178813) (lf 3178813))) (node (node (lf 57727649128457) (lf 1008916274136809512) (lf 57727649128457) (lf 57727649128457)) (node (lf 130305886871749) (lf 1062972118612672548) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943819) (lf 1062930883168141332) (lf 16040943819) (lf 16040943819)) (lf 3309941)))) (node (node (node (node (lf 872488965) (lf 878304192119652376) (lf 872488965) (lf 872488965)) (node (lf 1958065) (lf 1144037459110920232) (lf 1958065) (lf 1958065)) (node (lf 100948774286038799349235726) (lf 1071972721602969648) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 69826438291535) (lf 828753601639153702) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 13758472331) (lf 17046683715) (lf 13758472331) (lf 13758472331)) (node (lf 101717107957927) (lf 109963645616186) (lf 101717107957927) (lf 101717107957927)) (node (lf 679959) (lf 792721504474628104) (lf 679959) (lf 679959)) (node (lf 16712114405) (lf 8560118002699601379364) (lf 16712114405) (lf 16712114405))) (node (node (lf 12282175639) (lf 9150512885654113337368) (lf 12282175639) (lf 12282175639)) (node (lf 12819325111) (lf 112163608428616) (lf 12819325111) (lf 12819325111)) (node (lf 2056395) (lf 87970325954572) (lf 2056395) (lf 2056395)) (node (lf 3293443) (lf 1062946276330930224) (lf 3293443) (lf 3293443))) (node (node (lf 8191210140627843104918) (lf 113260301500446) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729259986953) (lf 950356287794053132) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547845) (lf 1062937482520002574) (lf 16443547845) (lf 16443547845)) (node (lf 3375437) (lf 13959299132) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13221666949) (lf 109964249595944) (lf 13221666949) (lf 13221666949)) (node (lf 1071961176731336846) (lf 9371783759039157452854) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 53331750412361) (lf 122608297689148) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040911055) (lf 936846589766008882) (lf 16040911055) (lf 16040911055))) (node (node (lf 1006739465) (lf 954846689523728408) (lf 1006739465) (lf 1006739465)) (node (lf 35737953443865) (lf 116560715481146) (lf 35737953443865) (lf 35737953443865)) (node (lf 1826967) (lf 8560036922513145774088) (lf 1826967) (lf 1826967)) (node (lf 17114783975) (lf 8781713118765142343716) (lf 17114783975) (lf 17114783975))) (node (node (lf 101715094462601) (lf 9372062965723380514840) (lf 101715094462601) (lf 101715094462601)) (node (lf 11806208975238779568176) (lf 9372062992111659581512) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1040479) (lf 747674507984289804) (lf 1040479) (lf 1040479)) (node (lf 3424537) (lf 114361021104176) (lf 3424537) (lf 3424537))) (node (node (lf 1351717) (lf 918834384642424872) (lf 1351717) (lf 1351717)) (node (lf 128107132035209) (lf 1062965520066510862) (lf 128107132035209) (lf 128107132035209)) (node (lf 15503777959) (lf 1062927584633257998) (lf 15503777959) (lf 15503777959)) (node (lf 3375457) (lf 129755123646526) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11208417415) (lf 878307492936286266) (lf 11208417415) (lf 11208417415)) (node (lf 11289920815357227327522) (lf 8855364996966898057270) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 123709085573325) (lf 1099000917779185732) (lf 123709085573325) (lf 123709085573325)) (node (lf 13577312604388730732592) (lf 1062953976402378814) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10134659219) (lf 9371765728147973521432) (lf 10134659219) (lf 10134659219)) (node (lf 1531963) (lf 9150485886046581620800) (lf 1531963) (lf 1531963)) (node (lf 15101272277) (lf 1044909887320457224) (lf 15101272277) (lf 15101272277)) (node (lf 1121531563521933496) (lf 882796790993616934) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1302683) (lf 7379517371482252951582) (lf 1302683) (lf 1302683)) (node (lf 1614019) (lf 8855446074954330406990) (lf 1614019) (lf 1614019)) (node (lf 1013431976714698912) (lf 7231952416195958210572) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3326247) (lf 1062950674377441336) (lf 3326247) (lf 3326247))) (node (node (lf 57727649128487) (lf 900825483422728232) (lf 57727649128487) (lf 57727649128487)) (node (lf 13893197963) (lf 129757338665068) (lf 13893197963) (lf 13893197963)) (node (lf 136905372803273) (lf 792714902304587796) (lf 136905372803273) (lf 136905372803273)) (node (lf 3244397) (lf 134154378182736) (lf 3244397) (lf 3244397)))) (node (node (node (lf 109960357789828) (lf 918844288233209928) (lf 109960357789828) (lf 109960357789828)) (node (lf 12416491669) (lf 9372062982216054931510) (lf 12416491669) (lf 12416491669)) (node (lf 1728707) (lf 6051162634893771505672) (lf 1728707) (lf 1728707)) (node (lf 1085497268139327664) (lf 6789149506826970382372) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1253525) (lf 105563317338136) (lf 1253525) (lf 1253525)) (node (lf 69823350956087) (lf 9150539929242110165056) (lf 69823350956087) (lf 69823350956087)) (node (lf 1007699) (lf 134149546344456) (lf 1007699) (lf 1007699)) (node (lf 69827243663423) (lf 134151559610406) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 87971266199692) (lf 7822284265248361283614) (lf 87971266199692) (lf 87971266199692)) (node (lf 8412634141899923931268) (lf 131956428636256) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315726437) (lf 8707745985290935238668) (lf 7315726437) (lf 7315726437)) (node (lf 3440961) (lf 129754720993336) (lf 3440961) (lf 3440961))) (node (node (lf 1532043) (lf 1008918473160097832) (lf 1532043) (lf 1532043)) (node (lf 114912724033677) (lf 1004403883113906214) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941613) (lf 107762072190996) (lf 1941613) (lf 1941613)) (lf 3424633))))) (node (node (node (node (node (lf 1106053) (lf 3187075) (lf 1106053) (lf 1106053)) (node (lf 7315267621) (lf 1008919572671741992) (lf 7315267621) (lf 7315267621)) (node (lf 130305886822541) (lf 1004403883784994864) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057873101) (lf 747687708834709540) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 9597722763) (lf 13423370312) (lf 9597722763) (lf 9597722763)) (node (lf 134152768077988) (lf 7822284280641524072506) (lf 134152768077988) (lf 134152768077988)) (node (lf 102762089264516544363790356) (lf 7010393326728413020168) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9224480056519836713138) (lf 6789194542823244169252) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14295408773) (lf 8855337958876459368472) (lf 14295408773) (lf 14295408773)) (node (lf 69823216672799) (lf 123158187999296) (lf 69823216672799) (lf 69823216672799)) (node (lf 104576584825608356753915930) (lf 639588116927201292) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 115457101795695841518534718) (lf 7010591507102250238000) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 120957017686156) (lf 7527172388865490616350) (lf 120957017686156) (lf 120957017686156)) (node (lf 6912811079) (lf 136355548954736) (lf 6912811079) (lf 6912811079)) (node (lf 7315693605) (lf 127552744914956) (lf 7315693605) (lf 7315693605)) (node (lf 3178821) (lf 1044939574134423612) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483200005) (lf 13087473688) (lf 2483200005) (lf 2483200005)) (node (lf 16040583345) (lf 1144050653250650152) (lf 16040583345) (lf 16040583345)) (node (lf 131405666967751) (lf 14966718512) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507192090831) (lf 801737501433020464) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 5301723147) (lf 7379409281792660979736) (lf 5301723147) (lf 5301723147)) (node (lf 9076653869361651925142) (lf 9150503897146556252218) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038938879508502) (lf 10738532360) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8121147507) (lf 1044925280483246116) (lf 8121147507) (lf 8121147507))) (node (node (lf 12282159239) (lf 9150539907251877609496) (lf 12282159239) (lf 12282159239)) (node (lf 140200551866527) (lf 9371873840927309676616) (lf 140200551866527) (lf 140200551866527)) (node (lf 6510321749) (lf 6125057699778824273932) (lf 6510321749) (lf 6510321749)) (node (lf 3457291) (lf 8560145030894435418160) (lf 3457291) (lf 3457291))) (node (node (lf 12953329823) (lf 123155906297886) (lf 12953329823) (lf 12953329823)) (node (lf 99135754527527676485877828) (lf 122604942229516) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047274567) (lf 7231871352502177021966) (lf 7047274567) (lf 7047274567)) (node (lf 3408207) (lf 1099008059235991612) (lf 3408207) (lf 3408207)))) (node (node (node (lf 2617319431) (lf 878304194132918326) (lf 2617319431) (lf 2617319431)) (node (lf 532529) (lf 8265006136212335362102) (lf 532529) (lf 532529)) (node (lf 7583965263) (lf 129756532932668) (lf 7583965263) (lf 7583965263)) (node (lf 62129856946257) (lf 1062950677867495480) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5436219407) (lf 1143997876691861528) (lf 5436219407) (lf 5436219407)) (node (lf 12953526455) (lf 9371954898024021098554) (lf 12953526455) (lf 12953526455)) (node (lf 1777753) (lf 7231916385199915925512) (lf 1777753) (lf 1777753)) (node (lf 66528440295481) (lf 792724797909237798) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 119309428007049) (lf 900806791724859422) (lf 119309428007049) (lf 119309428007049)) (node (lf 106115691389105) (lf 116561923440716) (lf 106115691389105) (lf 106115691389105)) (node (lf 1826975) (lf 7010555458514021908492) (lf 1826975) (lf 1826975)) (node (lf 3408159) (lf 8781713125362212110384) (lf 3408159) (lf 3408159))) (node (node (lf 10847144912192639614982) (lf 1116992771199516712) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8560262138234951729288) (lf 116008409333780) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 66528037642281) (lf 8707800029585975410702) (lf 66528037642281) (lf 66528037642281)) (node (lf 3514795) (lf 130855037943876) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1677795333) (lf 12482723875) (lf 1677795333) (lf 1677795333)) (node (lf 12550824083) (lf 8855392018564662329398) (lf 12550824083) (lf 12550824083)) (node (lf 123709085556937) (lf 15571083368) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192074417) (lf 1044949473497514064) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1220629) (lf 7822257240352062128152) (lf 1220629) (lf 1220629)) (node (lf 16845889723) (lf 8855355995265201438784) (lf 16845889723) (lf 16845889723)) (node (lf 16711950553) (lf 8707718961494147710984) (lf 16711950553) (lf 16711950553)) (node (lf 2056315) (lf 8707718977986822127654) (lf 2056315) (lf 2056315))) (node (node (lf 10671579275) (lf 100066161770526) (lf 10671579275) (lf 10671579275)) (node (lf 97926681079912863791333380) (lf 9372026966613175435342) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925349) (lf 855760899175579660) (lf 1925349) (lf 1925349)) (node (lf 3309875) (lf 8707718987882426777656) (lf 3309875) (lf 3309875))) (node (node (lf 26940786647049) (lf 1080969471201902632) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535388872717) (lf 1004403882979688484) (lf 44535388872717) (lf 44535388872717)) (node (lf 1117024664621449416) (lf 7674674278363839266836) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3342703) (lf 130857722298476) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1138823) (lf 3383707) (lf 1138823) (lf 1138823)) (node (lf 4093943821) (lf 1144027563506122792) (lf 4093943821) (lf 4093943821)) (node (lf 8707800064226900869260) (lf 950367285326413872) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1080994218402152652) (lf 855774099891798052) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1171595) (lf 13826023502) (lf 1171595) (lf 1171595)) (node (lf 1499191) (lf 9371810782835944980538) (lf 1499191) (lf 1499191)) (node (lf 8117540287063797563540) (lf 76974940848136) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13724918087124272316500) (lf 8560081973902582349860) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 2080579607) (lf 7600977376260437671960) (lf 2080579607) (lf 2080579607)) (node (lf 140200686117051) (lf 136352327729216) (lf 140200686117051) (lf 140200686117051)) (node (lf 2056413) (lf 6493920523659648335884) (lf 2056413) (lf 2056413)) (node (lf 1148555360443547838) (lf 8707691961886615994416) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 10551960982613777399822) (lf 9150485867354883948574) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 13490512007) (lf 1004393985495842824) (lf 13490512007) (lf 13490512007)) (node (lf 15906709733) (lf 134149814779916) (lf 15906709733) (lf 15906709733)) (node (lf 3293509) (lf 936856480001851452) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10000343173) (lf 954870333990141982) (lf 10000343173) (lf 10000343173)) (node (lf 1958055) (lf 7527109351664846848054) (lf 1958055) (lf 1958055)) (node (lf 8781650092566125297806) (lf 122607895019576) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194343) (lf 882802294725836848) (lf 16175194343) (lf 16175194343))) (node (node (lf 113810124955787) (lf 9371657641756916432920) (lf 113810124955787) (lf 113810124955787)) (node (lf 1515577) (lf 8265069188806141919290) (lf 1515577) (lf 1515577)) (node (lf 2023641) (lf 738665109706276872) (lf 2023641) (lf 2023641)) (node (lf 8523800631) (lf 104464611000356) (lf 8523800631) (lf 8523800631))) (node (node (lf 31337759285257) (lf 9150593950447406153752) (lf 31337759285257) (lf 31337759285257)) (node (lf 17114325151) (lf 8855446071655795523656) (lf 17114325151) (lf 17114325151)) (node (lf 15101305037) (lf 7010501415318493364236) (lf 15101305037) (lf 15101305037)) (node (lf 3490065) (lf 7674728336952530599984) (lf 3490065) (lf 3490065))) (node (node (lf 15100813465) (lf 9372026940224896368670) (lf 15100813465) (lf 15100813465)) (node (lf 99135754527527676485861384) (lf 1062965519932293132) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040927463) (lf 96766553096206) (lf 16040927463) (lf 16040927463)) (node (lf 3391829) (lf 8560172060188781084734) (lf 3391829) (lf 3391829)))) (node (node (node (lf 9597689991) (lf 1080963973643681827) (lf 9597689991) (lf 9597689991)) (node (lf 62126769446953) (lf 7822320307239519846454) (lf 62126769446953) (lf 62126769446953)) (node (lf 6510223437) (lf 1728572) (lf 6510223437) (lf 6510223437)) (node (lf 62129856716849) (lf 114359947362364) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5436219401) (lf 7527091320773662916632) (lf 5436219401) (lf 5436219401)) (node (lf 136902151184567) (lf 136351925076026) (lf 136902151184567) (lf 136902151184567)) (node (lf 5973385241) (lf 96766150443016) (lf 5973385241) (lf 5973385241)) (node (lf 13872496543862660726840) (lf 96768163708966) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 7969822186296669536392) (lf 1008893184392364062) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 869299194036617376) (lf 131955086458956) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1585320401457348696) (lf 8707655913298387664908) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3522847) (lf 134152230699056) (lf 3522847) (lf 3522847))) (node (node (lf 126456052375686) (lf 927843783054671912) (lf 126456052375686) (lf 126456052375686)) (node (lf 5302231115) (lf 122607358967856) (lf 5302231115) (lf 5302231115)) (node (lf 108807456308923179341512744) (lf 792721505279934484) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3260771) (lf 9003056057440805912656) (lf 3260771) (lf 3260771)))) (node (node (node (lf 4899282953) (lf 900827140743299136) (lf 4899282953) (lf 4899282953)) (node (lf 1089973376620322962) (lf 9150593966940080570422) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1008921229322191048) (lf 15839420524) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 132507057660081) (lf 13959954512) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1243039678052057092) (lf 102264782405656) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 4362575931) (lf 7822347334334842257472) (lf 4362575931) (lf 4362575931)) (node (lf 16711884953) (lf 8560226073697495678984) (lf 16711884953) (lf 16711884953)) (node (lf 17114816755) (lf 107763280150566) (lf 17114816755) (lf 17114816755))) (node (node (lf 10805797013) (lf 8264979101420431556638) (lf 10805797013) (lf 10805797013)) (node (lf 125907840344261) (lf 9150593983432754987092) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990887) (lf 1062926485121630220) (lf 1990887) (lf 1990887)) (node (lf 3506487) (lf 9002893914660080746552) (lf 3506487) (lf 3506487))) (node (node (lf 57727112224777) (lf 918844280247222312) (lf 57727112224777) (lf 57727112224777)) (node (lf 100344827939109294114947084) (lf 1004417077119418404) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726091) (lf 855765297222090772) (lf 15906726091) (lf 15906726091)) (lf 3506545)))) (node (node (node (node (lf 1597579) (lf 3506559) (lf 1597579) (lf 1597579)) (node (lf 1450151) (lf 1144030862041055272) (lf 1450151) (lf 1450151)) (node (lf 1695823) (lf 1044957720908464176) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 1062939682751217700) (lf 1957999) (lf 1957999))) (node (node (lf 106507) (lf 1144046259834699888) (lf 106507) (lf 106507)) (node (lf 93696104730989123407855638) (lf 8265042167208377647162) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 729159) (lf 666607515668217864) (lf 729159) (lf 729159)) (node (lf 16712114419) (lf 828752495416639524) (lf 16712114419) (lf 16712114419))) (node (node (lf 10268893331) (lf 112160387203096) (lf 10268893331) (lf 10268893331)) (node (lf 12953575583) (lf 8265060189303468556360) (lf 12953575583) (lf 12953575583)) (node (lf 1728715) (lf 738678309214519308) (lf 1728715) (lf 1728715)) (node (lf 3162371) (lf 882802288551755824) (lf 3162371) (lf 3162371))) (node (node (lf 105014166282391) (lf 9150503881753393463326) (lf 105014166282391) (lf 105014166282391)) (node (lf 8486430125394151096454) (lf 950349690724188172) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443613413) (lf 792721504877281294) (lf 16443613413) (lf 16443613413)) (node (lf 3408201) (lf 13153894460) (lf 3408201) (lf 3408201)))) (node (node (node (lf 11074117765) (lf 1144021518340046878) (lf 11074117765) (lf 11074117765)) (node (lf 16040583335) (lf 8855274924974350483510) (lf 16040583335) (lf 16040583335)) (node (lf 44535523156041) (lf 1062965522885083192) (lf 44535523156041) (lf 44535523156041)) (node (lf 17114718443) (lf 1071953479075741744) (lf 17114718443) (lf 17114718443))) (node (node (lf 13892706439) (lf 900803493189976088) (lf 13892706439) (lf 13892706439)) (node (lf 31339772715033) (lf 9371873833230728282170) (lf 31339772715033) (lf 31339772715033)) (node (lf 1728663) (lf 6494001586253917896712) (lf 1728663) (lf 1728663)) (node (lf 16712130743) (lf 114360215797796) (lf 16712130743) (lf 16712130743))) (node (node (lf 10330573028832560988168) (lf 131951596797976) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35738356260913) (lf 131954818023496) (lf 35738356260913) (lf 35738356260913)) (node (lf 1810637) (lf 8781388846397831544844) (lf 1810637) (lf 1810637)) (node (lf 3293461) (lf 8560226095687728234544) (lf 3293461) (lf 3293461))) (node (node (lf 303139) (lf 837769590141796392) (lf 303139) (lf 303139)) (node (lf 114912455598217) (lf 1004393985898496014) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577847527) (lf 8707691943194918322190) (lf 16577847527) (lf 16577847527)) (node (lf 3490135) (lf 8707908142365311565886) (lf 3490135) (lf 3490135)))) (node (node (node (lf 10134610055) (lf 12214362166) (lf 10134610055) (lf 10134610055)) (node (lf 16107700401) (lf 8265060179407863906358) (lf 16107700401) (lf 16107700401)) (node (lf 7583965257) (lf 1062965523287736382) (lf 7583965257) (lf 7583965257)) (node (lf 62129454063665) (lf 882809991307231294) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1225023082331226120) (lf 8855256894083166552088) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 16711622809) (lf 7600959383852160712768) (lf 16711622809) (lf 16711622809)) (node (lf 8120901705) (lf 101164197019656) (lf 8120901705) (lf 8120901705)) (node (lf 136905641238713) (lf 8707691956389057855526) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 2080595987) (lf 1144001175226744862) (lf 2080595987) (lf 2080595987)) (node (lf 106115221553312) (lf 139651667968076) (lf 106115221553312) (lf 106115221553312)) (node (lf 1013431976714764496) (lf 801717703512834060) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3162407) (lf 882806686598266936) (lf 3162407) (lf 3162407))) (node (node (lf 57727112241189) (lf 1116994970222805032) (lf 57727112241189) (lf 57727112241189)) (node (lf 15772262603) (lf 116012436684880) (lf 15772262603) (lf 15772262603)) (node (lf 136905372803301) (lf 7674593213570546450452) (lf 136905372803301) (lf 136905372803301)) (node (lf 3342697) (lf 129756331606096) (lf 3342697) (lf 3342697)))) (node (node (node (lf 110511187370117) (lf 1080971125838446656) (lf 110511187370117) (lf 110511187370117)) (node (lf 12013838485) (lf 131953610063926) (lf 12013838485) (lf 12013838485)) (node (lf 1080987069898653896) (lf 5239505895649074839560) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 8892402629997261095088) (lf 15973220462) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1220755) (lf 7600923333064909127704) (lf 1220755) (lf 1220755)) (node (lf 35738356244511) (lf 113262583201856) (lf 35738356244511) (lf 35738356244511)) (node (lf 1007709) (lf 127552476479496) (lf 1007709) (lf 1007709)) (node (lf 16846250171) (lf 114360350015526) (lf 16846250171) (lf 16846250171))) (node (node (lf 14832378005) (lf 7379562407478526738462) (lf 14832378005) (lf 14832378005)) (node (lf 117111747289221) (lf 136353669906516) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990851) (lf 7674701295563557027852) (lf 1990851) (lf 1990851)) (node (lf 3350935) (lf 114361557975096) (lf 3350935) (lf 3350935))) (node (node (lf 57728185999369) (lf 1117002666804314152) (lf 57728185999369) (lf 57728185999369)) (node (lf 112713566560397) (lf 14161313828) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958123) (lf 9932603412) (lf 1958123) (lf 1958123)) (lf 3252619)))) (node (node (node (node (lf 1409359877) (lf 878307490654584856) (lf 1409359877) (lf 1409359877)) (node (lf 12819243175) (lf 1117024657037197352) (lf 12819243175) (lf 12819243175)) (node (lf 100949364644900102929465358) (lf 1071979318672736304) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13503584177088541573222) (lf 91270203015206) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 13758472325) (lf 17047249022) (lf 13758472325) (lf 13758472325)) (node (lf 105015777091751) (lf 9371846811632964010042) (lf 105015777091751) (lf 105015777091751)) (node (lf 778263) (lf 828750301493657608) (lf 778263) (lf 778263)) (node (lf 16712114389) (lf 8707691955289546227748) (lf 16712114389) (lf 16712114389))) (node (node (lf 10671546515) (lf 113259898847256) (lf 10671546515) (lf 10671546515)) (node (lf 105015911309471) (lf 9371864833728054919240) (lf 105015911309471) (lf 105015911309471)) (node (lf 1663131) (lf 855771899526365196) (lf 1663131) (lf 1663131)) (node (lf 3318163) (lf 1071953475719888944) (lf 3318163) (lf 3318163))) (node (node (lf 8191210140627843104910) (lf 9371873817837565493278) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 57729796874309) (lf 1004399483322499084) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547813) (lf 10738581518) (lf 16443547813) (lf 16443547813)) (node (lf 3391821) (lf 1062977062656868412) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13221798021) (lf 123158389325864) (lf 13221798021) (lf 13221798021)) (node (lf 1450033) (lf 7379562420672666271798) (lf 1450033) (lf 1450033)) (node (lf 62127843434569) (lf 116011630624828) (lf 62127843434569) (lf 62127843434569)) (node (lf 17114718415) (lf 101165807665208) (lf 17114718415) (lf 17114718415))) (node (node (lf 3288457229) (lf 1008889885857480728) (lf 3288457229) (lf 3288457229)) (node (lf 66524816023593) (lf 9371900854828492554298) (lf 66524816023593) (lf 66524816023593)) (node (lf 2023623) (lf 8707610875103090622472) (lf 2023623) (lf 2023623)) (node (lf 17114783927) (lf 129753378816036) (lf 17114783927) (lf 17114783927))) (node (node (lf 88520954912905) (lf 139648178307096) (lf 88520954912905) (lf 88520954912905)) (node (lf 1441187619047702584) (lf 139651399532616) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 778271) (lf 8707610877302113878028) (lf 778271) (lf 778271)) (node (lf 3473689) (lf 8707908134668730171440) (lf 3473689) (lf 3473689))) (node (node (lf 10773348921001831055364) (lf 927841584031383592) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 128107668906121) (lf 1071979316391034894) (lf 128107668906121) (lf 128107668906121)) (node (lf 9076870068535266164902) (lf 1098956382189092878) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408225) (lf 134153170223166) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13356032135) (lf 900827140340645946) (lf 13356032135) (lf 13356032135)) (node (lf 11289920815357025861650) (lf 9150512902146787754038) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 132505178595533) (lf 14161576004) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192107241) (lf 12751994942) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12013707411) (lf 7084387477402337886232) (lf 12013707411) (lf 12013707411)) (node (lf 34638710399027) (lf 109964048269376) (lf 34638710399027) (lf 34638710399027)) (node (lf 14564368585) (lf 1062924286098374664) (lf 14564368585) (lf 14564368585)) (node (lf 1121531563521802424) (lf 1044926379994873894) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1269907) (lf 7600878300367170224158) (lf 1269907) (lf 1269907)) (node (lf 1630403) (lf 123159127523406) (lf 1630403) (lf 1630403)) (node (lf 1013431976446263456) (lf 7674674273965792755724) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3457321) (lf 1071957873766400056) (lf 3457321) (lf 3457321))) (node (node (lf 31338833174537) (lf 918839882200645672) (lf 31338833174537) (lf 31338833174537)) (node (lf 8634004080183119200394) (lf 1826976) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9150666052579048063176) (lf 8560081965106489327636) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3309933) (lf 8781713156148537688168) (lf 3309933) (lf 3309933)))) (node (node (node (lf 900803497552822404) (lf 954873085252239432) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 16443187365) (lf 139650191573046) (lf 16443187365) (lf 16443187365)) (node (lf 1990867) (lf 6493884492663606050824) (lf 1990867) (lf 1990867)) (node (lf 7852679219) (lf 747687702123823140) (lf 7852679219) (lf 7852679219))) (node (node (lf 14295441557) (lf 7527172385566955733016) (lf 14295441557) (lf 14295441557)) (node (lf 69823350956063) (lf 116561118134336) (lf 69823350956063) (lf 69823350956063)) (node (lf 679963) (lf 720654015100207116) (lf 679963) (lf 679963)) (node (lf 14093884496544902529118) (lf 801737494722134064) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 990879889287708812) (lf 8265006123018195828766) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 8412670170696942895236) (lf 9372026976508780085344) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852597349) (lf 107761535320076) (lf 7852597349) (lf 7852597349)) (node (lf 3473729) (lf 9003083065844430651448) (lf 3473729) (lf 3473729))) (node (node (lf 1925307) (lf 1080976068271767592) (lf 1925307) (lf 1925307)) (node (lf 121510062301325) (lf 116009617293350) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129722712141) (lf 114359142055956) (lf 62129722712141) (lf 62129722712141)) (lf 3449251))))) (node (node (node (node (node (lf 1138821) (lf 3219847) (lf 1138821) (lf 1138821)) (node (lf 4094042125) (lf 1080977167783411752) (lf 4094042125) (lf 4094042125)) (node (lf 130306960629901) (lf 116010288382000) (lf 130306960629901) (lf 130306960629901)) (node (lf 132507057823949) (lf 792723705108496420) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10403029131) (lf 13691805772) (lf 10403029131) (lf 10403029131)) (node (lf 134152768077972) (lf 8265006138411358617658) (lf 134152768077972) (lf 134152768077972)) (node (lf 102762974726248130400632852) (lf 7231754255613330292744) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007157) (lf 792723698397610020) (lf 2007157) (lf 2007157))) (node (node (lf 1745045) (lf 9150485864056349065240) (lf 1745045) (lf 1745045)) (node (lf 106115691405495) (lf 9371954901322555981888) (lf 106115691405495) (lf 106115691405495)) (node (lf 1827037) (lf 7674485122781442850828) (lf 1827037) (lf 1827037)) (node (lf 140204578889967) (lf 7231952435987167510576) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 1302559) (lf 7822320294045380313118) (lf 1302559) (lf 1302559)) (node (lf 98531217785703672605851654) (lf 139654083887216) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852564549) (lf 8781713105571002810380) (lf 7852564549) (lf 7852564549)) (node (lf 3195205) (lf 1062953972912341052) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630683653) (lf 878301993499017246) (lf 4630683653) (lf 4630683653)) (node (lf 16040468623) (lf 17046683688) (lf 16040468623) (lf 16040468623)) (node (lf 131405666967695) (lf 116010422599730) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175194347) (lf 828759099197292592) (lf 16175194347) (lf 16175194347))) (node (node (lf 2080497671) (lf 7526983234382605828120) (lf 2080497671) (lf 2080497671)) (node (lf 9076626847213796245654) (lf 112162668904506) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777875) (lf 6125057697579801018376) (lf 1777875) (lf 1777875)) (node (lf 8523817079) (lf 1062939679261163556) (lf 8523817079) (lf 8523817079))) (node (node (lf 6715326495144419672198) (lf 116558433779736) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12819292319) (lf 8265096218100487585864) (lf 12819292319) (lf 12819292319)) (node (lf 6510321741) (lf 6493992581253686394892) (lf 6510321741) (lf 6510321741)) (node (lf 3375377) (lf 8707718983484380266544) (lf 3375377) (lf 3375377))) (node (node (lf 15100813471) (lf 9371954882630858309662) (lf 15100813471) (lf 15100813471)) (node (lf 99135164195684672269221896) (lf 950367282910494732) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047274535) (lf 7231916388498450808846) (lf 7047274535) (lf 7047274535)) (node (lf 3440975) (lf 15838576700) (lf 3440975) (lf 3440975)))) (node (node (node (lf 4764803079) (lf 900827140072210486) (lf 4764803079) (lf 4764803079)) (node (lf 7583834161) (lf 9150449851752004452406) (lf 7583834161) (lf 7583834161)) (node (lf 53331750395977) (lf 129757338239036) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856946225) (lf 12349341752) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 3288440841) (lf 6863008534118911098904) (lf 3288440841) (lf 3288440841)) (node (lf 12416639129) (lf 9150666026733141884986) (lf 12416639129) (lf 12416639129)) (node (lf 6510288981) (lf 7674638242969750470664) (lf 6510288981) (lf 6510288981)) (node (lf 66528306077753) (lf 7674638259462424887334) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 6789122479188201341064) (lf 918821190502776862) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106115691389089) (lf 8855446073854818779212) (lf 106115691389089) (lf 106115691389089)) (node (lf 1843297) (lf 7231916387398939181068) (lf 1843297) (lf 1843297)) (node (lf 3440927) (lf 9003074054247129382960) (lf 3440927) (lf 3440927))) (node (node (lf 12282290311) (lf 12214255656) (lf 12282290311) (lf 12282290311)) (node (lf 8560262142083443769480) (lf 14161182740) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 62129453998121) (lf 114358739402766) (lf 62129453998121) (lf 62129453998121)) (node (lf 3539297) (lf 134153572876356) (lf 3539297) (lf 3539297)))) (node (node (node (lf 40133852209157) (lf 12482797626) (lf 40133852209157) (lf 40133852209157)) (node (lf 16308986035) (lf 116560447045686) (lf 16308986035) (lf 16308986035)) (node (lf 132505178579145) (lf 1071986467847127148) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507191877809) (lf 1062963872007028816) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 46730922074131) (lf 8264979098121896673304) (lf 46730922074131) (lf 46730922074131)) (node (lf 12550824091) (lf 9150503900445091135552) (lf 12550824091) (lf 12550824091)) (node (lf 15101272217) (lf 104462731952136) (lf 15101272217) (lf 15101272217)) (node (lf 8523833459) (lf 7674728331454972461094) (lf 8523833459) (lf 8523833459))) (node (node (lf 12550660251) (lf 9371765731446508404766) (lf 12550660251) (lf 12550660251)) (node (lf 97926681115941660810297348) (lf 136353267253326) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990885) (lf 882782497342455820) (lf 1990885) (lf 1990885)) (node (lf 3326259) (lf 104465953177656) (lf 3326259) (lf 3326259))) (node (node (lf 57727649128485) (lf 1116998268757737512) (lf 57727649128485) (lf 57727649128485)) (node (lf 59928820162573) (lf 116009483075620) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449976939) (lf 8560117993903508357140) (lf 7449976939) (lf 7449976939)) (node (lf 3375473) (lf 134156257230956) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1204359) (lf 3408255) (lf 1204359) (lf 1204359)) (node (lf 7315365925) (lf 1008922871206674472) (lf 7315365925) (lf 7315365925)) (node (lf 8707854109071898132620) (lf 1004410480854859824) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 131957302051020) (lf 882795697656070180) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 1269899) (lf 14228676692) (lf 1269899) (lf 1269899)) (node (lf 31339772796967) (lf 7527172404258653405242) (lf 31339772796967) (lf 31339772796967)) (node (lf 9003002018649834406036) (lf 720654014831771656) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1675403390463279188) (lf 8707655926492527198244) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 3691192343) (lf 8265060162915189489688) (lf 3691192343) (lf 3691192343)) (node (lf 12953575607) (lf 9372062987713613070400) (lf 12953575607) (lf 12953575607)) (node (lf 1810587) (lf 666609714691473420) (lf 1810587) (lf 1810587)) (node (lf 1148555359906676926) (lf 9002839867066505691184) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 10551960982613777367054) (lf 109961766567966) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 15503843527) (lf 1004399483054063624) (lf 15503843527) (lf 15503843527)) (node (lf 16443580645) (lf 6493920524759159963662) (lf 16443580645) (lf 16443580645)) (node (lf 3342661) (lf 1044942872669356092) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11074084997) (lf 1008913529518686238) (lf 11074084997) (lf 11074084997)) (node (lf 1564815) (lf 7600896327959819272246) (lf 1564815) (lf 1564815)) (node (lf 8781650092566125265038) (lf 950363987328352312) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203907735759) (lf 936845490254381104) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 13892706443) (lf 819738698689347608) (lf 13892706443) (lf 13892706443)) (node (lf 35737953558569) (lf 8855364999165921312826) (lf 35737953558569) (lf 35737953558569)) (node (lf 1777815) (lf 8560027915313891016712) (lf 1777815) (lf 1777815)) (node (lf 16712130803) (lf 107763145932836) (lf 16712130803) (lf 16712130803))) (node (node (lf 10330428896601853558792) (lf 123155503644696) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9371810785588751548574) (lf 9150593976835685220424) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1843421) (lf 7674584201973245181964) (lf 1843421) (lf 1843421)) (node (lf 3522833) (lf 8560172052492199690288) (lf 3522833) (lf 3522833))) (node (node (lf 15101075617) (lf 136350046027806) (lf 15101075617) (lf 15101075617)) (node (lf 110514274869385) (lf 1098994316951322636) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577798375) (lf 97866064740366) (lf 16577798375) (lf 16577798375)) (node (lf 3539285) (lf 107764890763326) (lf 3539285) (lf 3539285)))) (node (node (node (lf 10134560903) (lf 1080963973643788342) (lf 10134560903) (lf 10134560903)) (node (lf 7583703081) (lf 9150485880549023481910) (lf 7583703081) (lf 7583703081)) (node (lf 7583965261) (lf 778300) (lf 7583965261) (lf 7583965261)) (node (lf 62129722695761) (lf 127554087092284) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1225005487863463944) (lf 7600878297068635340824) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 136901614297241) (lf 9372062984415078187066) (lf 136901614297241) (lf 136901614297241)) (node (lf 6510288969) (lf 828737102253850632) (lf 6510288969) (lf 6510288969)) (node (lf 13872496542763149099064) (lf 828753594928267302) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 7969822190145161576584) (lf 1080950779504033822) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 106115624272048) (lf 9372026965513663807564) (lf 106115624272048) (lf 106115624272048)) (node (lf 1585320401457348688) (lf 8781442889593360089100) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3178789) (lf 11945869362) (lf 3178789) (lf 3178789))) (node (node (lf 26940786663461) (lf 954865381221548072) (lf 26940786663461) (lf 26940786663461)) (node (lf 7181279307) (lf 116010826072120) (lf 7181279307) (lf 7181279307)) (node (lf 136905372803303) (lf 10738630676) (lf 136905372803303) (lf 136905372803303)) (node (lf 3309923) (lf 127557308317776) (lf 3309923) (lf 3309923)))) (node (node (node (lf 40134926082057) (lf 918841539252813888) (lf 40134926082057) (lf 40134926082057)) (node (lf 12416606373) (lf 123157516910646) (lf 12416606373) (lf 12416606373)) (node (lf 1080978823360118984) (lf 15839518828) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 132506789224625) (lf 1062977066146562152) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1243039678253408260) (lf 9371783742546483036184) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 173727132655674) (lf 8265069192104676802624) (lf 173727132655674) (lf 173727132655674)) (node (lf 9150593986187708924056) (lf 8781587002582412951560) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 17114816747) (lf 8560226090190170095654) (lf 17114816747) (lf 17114816747))) (node (node (lf 10805797005) (lf 9150422816960100646942) (lf 10805797005) (lf 10805797005)) (node (lf 112713432342661) (lf 123159530176596) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892547) (lf 1071933684510588940) (lf 1892547) (lf 1892547)) (node (lf 3178809) (lf 107764488110136) (lf 3178809) (lf 3178809))) (node (node (lf 31339370061833) (lf 927851479636181032) (lf 31339370061833) (lf 31339370061833)) (node (lf 100344827939109294114897932) (lf 1044957720103157796) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1941739) (lf 936830091722719252) (lf 1941739) (lf 1941739)) (lf 3195253)))) (node (node (node (node (lf 1597587) (lf 3539327) (lf 1597587) (lf 1597587)) (node (lf 1564849) (lf 1117015860944044072) (lf 1564849) (lf 1564849)) (node (lf 61028331806735) (lf 1062965522348212272) (lf 61028331806735) (lf 61028331806735)) (node (lf 69826572574799) (lf 11007164452) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 5167489035) (lf 16644595832) (lf 5167489035) (lf 5167489035)) (node (lf 93696104703966975552176150) (lf 8855337977568157040698) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 974937) (lf 81372987424776) (lf 974937) (lf 974937)) (node (lf 16443662549) (lf 7010591500505180471332) (lf 16443662549) (lf 16443662549))) (node (node (lf 10671562903) (lf 9371864807339775852568) (lf 10671562903) (lf 10671562903)) (node (lf 17114341567) (lf 8855355999663247949896) (lf 17114341567) (lf 17114341567)) (node (lf 2056403) (lf 792721504743063564) (lf 2056403) (lf 2056403)) (node (lf 3195139) (lf 936845484885508144) (lf 3195139) (lf 3195139))) (node (node (lf 105014166282383) (lf 112160789856286) (lf 105014166282383) (lf 105014166282383)) (node (lf 1646665) (lf 1004392886252634124) (lf 1646665) (lf 1646665)) (node (lf 15906676933) (lf 87970460172302) (lf 15906676933) (lf 15906676933)) (node (lf 3424585) (lf 1062963868517138492) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13221601413) (lf 107214597963816) (lf 13221601413) (lf 13221601413)) (node (lf 16040386703) (lf 9150422830154240180278) (lf 16040386703) (lf 16040386703)) (node (lf 53331750412365) (lf 14161477688) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040943823) (lf 1098975076840013872) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892837519) (lf 918817891967893528) (lf 13892837519) (lf 13892837519)) (node (lf 66524279136297) (lf 8265096210403906191418) (lf 66524279136297) (lf 66524279136297)) (node (lf 1827015) (lf 6789149491433807593480) (lf 1827015) (lf 1827015)) (node (lf 17114783987) (lf 8707908128071660404772) (lf 17114783987) (lf 17114783987))) (node (node (lf 10330573028832560971784) (lf 9372026936926361485336) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 35738356228145) (lf 9372026963314640552008) (lf 35738356228145) (lf 35738356228145)) (node (lf 794719) (lf 90169349013516) (lf 794719) (lf 794719)) (node (lf 3375385) (lf 8707800048277673082928) (lf 3375385) (lf 3375385))) (node (node (lf 319523) (lf 864791188308672552) (lf 319523) (lf 319523)) (node (lf 128106595131529) (lf 1004399483456716814) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911015) (lf 9002839848374808018958) (lf 16040911015) (lf 16040911015)) (node (lf 3391835) (lf 9003056047545201262654) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11208351879) (lf 13087719478) (lf 11208351879) (lf 11208351879)) (node (lf 1466419) (lf 112162400469046) (lf 1466419) (lf 1466419)) (node (lf 7584096337) (lf 1062972120357503038) (lf 7584096337) (lf 7584096337)) (node (lf 13577312605488510795824) (lf 936853186835775550) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1225023082331209736) (lf 9150404799263056248856) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 136902151184537) (lf 7822320312737077985344) (lf 136902151184537) (lf 136902151184537)) (node (lf 5973286937) (lf 855758700152324104) (lf 5973286937) (lf 5973286937)) (node (lf 136904835801273) (lf 101166210285606) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 2080595979) (lf 6863008537417445982238) (lf 2080595979) (lf 2080595979)) (node (lf 565315) (lf 8265096221399022469198) (lf 565315) (lf 565315)) (node (lf 8302034753247350751392) (lf 97865930522636) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3211559) (lf 936849882932019256) (lf 3211559) (lf 3211559))) (node (node (lf 31339370061863) (lf 12482723880) (lf 31339370061863) (lf 31339370061863)) (node (lf 13758980235) (lf 122609506451536) (lf 13758980235) (lf 13758980235)) (node (lf 132506789388489) (lf 8560036929110215540756) (lf 132506789388489) (lf 132506789388489)) (node (lf 3178861) (lf 9003083079038570184784) (lf 3178861) (lf 3178861)))) (node (node (node (lf 83572078723204) (lf 13087801408) (lf 83572078723204) (lf 83572078723204)) (node (lf 16443138213) (lf 9372026953419035902006) (lf 16443138213) (lf 16443138213)) (node (lf 696403) (lf 5460866824533992112136) (lf 696403) (lf 696403)) (node (lf 1085498367919390896) (lf 16375873652) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14295408787) (lf 8265006119719660945432) (lf 14295408787) (lf 14295408787)) (node (lf 69823350956091) (lf 9371873836529263165504) (lf 69823350956091) (lf 69823350956091)) (node (lf 761883) (lf 129751499767816) (lf 761883) (lf 761883)) (node (lf 1144052310303654074) (lf 8707908129171172032550) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 14832377997) (lf 7527136360068471586846) (lf 14832377997) (lf 14832377997)) (node (lf 8412670172896167502018) (lf 139652204838996) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1089999768121016514) (lf 8707718963693170966540) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3375425) (lf 9003056044246666379320) (lf 3375425) (lf 3375425))) (node (node (lf 89464347826477860678582280) (lf 13422362664) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 130305886871693) (lf 14966620196) (lf 130305886871693) (lf 130305886871693)) (node (lf 2056427) (lf 8560145015501272629268) (lf 2056427) (lf 2056427)) (lf 3375481)))) (node (node (node (node (lf 2483101701) (lf 918841536568459288) (lf 2483101701) (lf 2483101701)) (node (lf 11879637135) (lf 16107044904) (lf 11879637135) (lf 11879637135)) (node (lf 100949364644900102929432590) (lf 1098994319367241776) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13503521126143666995278) (lf 936839992696242214) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 112159649513604) (lf 711652306692849688) (lf 112159649513604) (lf 112159649513604)) (node (lf 135802102669479) (lf 7600977394952135344186) (lf 135802102669479) (lf 135802102669479)) (node (lf 974919) (lf 855771899257929736) (lf 974919) (lf 974919)) (node (lf 16443547861) (lf 101166076067876) (lf 16443547861) (lf 16443547861))) (node (node (lf 12282159251) (lf 9371873814539030609944) (lf 12282159251) (lf 12282159251)) (node (lf 140200551866551) (lf 8855365006862502707272) (lf 140200551866551) (lf 140200551866551)) (node (lf 2056347) (lf 936836692819181580) (lf 2056347) (lf 2056347)) (node (lf 3326211) (lf 1098975073886765104) (lf 3326211) (lf 3326211))) (node (node (lf 8191210140627843072142) (lf 116558836432926) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 44535120437257) (lf 950357387305697292) (lf 44535120437257) (lf 44535120437257)) (node (lf 15369543845) (lf 738668408241160206) (lf 15369543845) (lf 15369543845)) (node (lf 3490125) (lf 1099005860212703292) (lf 3490125) (lf 3490125)))) (node (node (node (lf 7231862348606289805445) (lf 131954482479144) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 4362477609) (lf 7527136373262611120182) (lf 4362477609) (lf 4362477609)) (node (lf 5436465225) (lf 116012436029500) (lf 5436465225) (lf 5436465225)) (node (lf 9372026984762366017742) (lf 855785095008075832) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 5435940877) (lf 1080947480969150488) (lf 5435940877) (lf 5435940877)) (node (lf 66524816023577) (lf 8855446063959214129210) (lf 66524816023577) (lf 66524816023577)) (node (lf 1630359) (lf 91268592222216) (lf 1630359) (lf 1630359)) (node (lf 16577781943) (lf 130852890460196) (lf 16577781943) (lf 16577781943))) (node (node (lf 101715094446217) (lf 819741997224230942) (lf 101715094446217) (lf 101715094446217)) (node (lf 1441187619047702576) (lf 8265069198701746569292) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1843423) (lf 91268860657676) (lf 1843423) (lf 1843423)) (node (lf 3490073) (lf 8781695110963702595632) (lf 3490073) (lf 3490073))) (node (node (lf 15369281669) (lf 954863182198259752) (lf 15369281669) (lf 15369281669)) (node (lf 8560262142083443769540) (lf 14966439950) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1908841) (lf 9529950222) (lf 1908841) (lf 1908841)) (node (lf 3440993) (lf 114362363281476) (lf 3440993) (lf 3440993)))) (node (node (node (lf 7305658333200028598407) (lf 954870335869190202) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12550856883) (lf 113261912113206) (lf 12550856883) (lf 12550856883)) (node (lf 123709085573321) (lf 14966980688) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192107217) (lf 936856485370658884) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12013723795) (lf 7379535382582227583000) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124558541550665754) (lf 9371846814931498893376) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711885013) (lf 1098953083654209544) (lf 16711885013) (lf 16711885013)) (node (lf 9187586568371679461560) (lf 1098969576328626214) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1269899) (lf 8264961087021922041886) (lf 1269899) (lf 1269899)) (node (lf 1663171) (lf 9371954909019137376334) (lf 1663171) (lf 1663171)) (node (lf 876645) (lf 8560117989505461846028) (lf 876645) (lf 876645)) (node (lf 3162419) (lf 1098979471933276216) (lf 3162419) (lf 3162419))) (node (node (lf 57728185999399) (lf 927847081589604392) (lf 57728185999399) (lf 57728185999399)) (node (lf 1679437) (lf 1004393987374891044) (lf 1679437) (lf 1679437)) (node (lf 1080992019110461640) (lf 8707655917696434176020) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3211631) (lf 129757942218856) (lf 3211631) (lf 3211631)))) (node (node (node (lf 109961364447366) (lf 1080973874818842696) (lf 109961364447366) (lf 109961364447366)) (node (lf 16443187349) (lf 7379562422871689527354) (lf 16443187349) (lf 16443187349)) (node (lf 1728659) (lf 6567671468958578475016) (lf 1728659) (lf 1728659)) (node (lf 16846332147) (lf 7674593222366639472676) (lf 16846332147) (lf 16846332147))) (node (node (lf 117108257235077) (lf 7600959361861928157208) (lf 117108257235077) (lf 117108257235077)) (node (lf 34638576148511) (lf 9371900858127027437632) (lf 34638576148511) (lf 34638576148511)) (node (lf 1007691) (lf 6051171644292049518604) (lf 1007691) (lf 1007691)) (node (lf 14093884496544902398014) (lf 8707664940288851722288) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 120957017735316) (lf 9150449838557864919070) (lf 120957017735316) (lf 120957017735316)) (node (lf 8412670172895966150788) (lf 136354475212896) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258181) (lf 8707800028486463782924) (lf 7047258181) (lf 7047258181)) (node (lf 3506497) (lf 130854232637496) (lf 3506497) (lf 3506497))) (node (node (lf 15704998026) (lf 1117004865827602472) (lf 15704998026) (lf 15704998026)) (node (lf 130306155323533) (lf 1062965521677123622) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584194667) (lf 127553281785876) (lf 7584194667) (lf 7584194667)) (lf 3473785))))))
set_option maxRecDepth 524288 in
private def p31695 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46c163912ca2af1a9c17b90b8a2ab062c8a9d0950681454612f82c7050d453e81187f8a0a711e4829514d8056027a3b4c80d0ed1431629990c4a297433c3fb47b1901a1ec425251498d6e1aec2bb5147a1ae0d023fac4790fe9451628190c2a28711e407e84e1091d450634386caa27f14fc23584e30aa91e063c18780a27b204c3d4c7eb0f5144ee0358134a2730b440a3513785a20d527fec545064a3ff2897c53f034e44ba135c5f304d544d6183834ca1bf056c86f4549899e11442a4513388fa1482135c31b05d609ac86051318b66177a897c123064e3fca896c0fb029544ae35a86dca25314b42348554a24f1284098512580d604c2891c54506163ff2878c7770efe20343e287430f8643c40c55121a17604343e3818b0e9b1e0c3a6511f84be1ad418d82a48ed71ff43b5511d8266446e3df91198ffa1cea88bc6b30d5e15da88ac52f2205444e07b8018a12f425c0c551118eee1dfc40687c50e861f0c0c584f70a9903e617d80f92195424e849880aa21f15148874ff98a8a045c1908ff8a21f0c847fe510d8c5e10a218cc54306323fca870d0e10e85442e37786ed0aed442623e86ed0d0943562c685de8e971d2c86a833ea20f150c37883250e25441623c8531091d440e23c848ea2030dac24550ff8b1a182a87ece3f067238aa87dc479091543e63e287c2a1ef401c09950f5821a42d2040c543065a18c4388407f80fe001404050a58baa4292371c5ad0b1a1b8a879c6150cb143c624c854ca1df16fc15686e0a1db18d431c8576a1d71a5434d8576a1d318c438550e784be0baa872c6230c5215da871c4ed029542be29d90aea1c320343dd50df8a8a0c44091819aa15f15343dd880d0e86202c85750dd89da428a86dc31b05d542c62668477216143660c190630505435e3e190d58f8a1dfa869c4e90bb61b82859c53f09ca42ca868c7bb219f203440550cd8d6a048c12f82c90549432e29d86ad05f61bfa864c7bb1fe9431e07d817ea18b03f40bf50c38a761ab418286fea18307f42bb50bf863a048c7fe50bd83920aaa859c1af216542ee269854ca1731bfc07cc80b101a1ddc19e40f181f203c400c50b787120f1a85ac53d05ea05640c550b38a5e15623d6c3ad0f5a1e564048794a163121c09987ad10121ce2857c18b09461bfa856c3230e1942ae37886b10a860c3438650a9822e052a853c5ad0e15429635885430b9e15dc37786230e15428e08d814aa143097c152509f8152035284ec4790d3217c42bb509b8f8a1d2a84cc7c30f8a200284bc33d212b1d0c849c80d0eed424608d86bd0549423e26e853309194236298836b091916ee15f84d9026916e62dd85b90985422e37886bd0e1901762dd805ca11320040dec7c50e7d06d60da81bca10f02240ff5085811e1482841c4c10299154e25584ad0aa51e363dc878c8e9f1d543a7508187ee101c290507f87ea148283ec0890e690e361c6801886cf0d5c2408366a0f7137426150798b1e177a371c65d0bbd017602e81cc8db71b6c25686e282d705ac0b480188e2b1c54001507782d20baa83ac1b7051e096a38bc717000541ce2cc860aa0e317dc29047ef8fde201c3e944018bd618421bfc35b080a0dfa1b4c3570b0e12041b443f388020fcc290475f900a1d7a3a0c1350e431c843a0506f8d1e03b43f9c71d0fe5016602c84c2a0db0d6c1bf506b80ba130a834c35706d21a3c3f8c78b0fc21fc23aac8050ea917b62f585ed0a411d8e06c82588e331c643b1506782c20baa832c59d20c700d40e0506186b600f42cf837aa0bf1664306505d86b600f42cf837c8e6b17bc0ff471d8e3a1cd282dc5ef0c1518362f7860ca0b316640e050578eae1d864038760882712bc154440d8826142c2065055a04e060a829c4dd0feb14cc24747898fea1e22828c03d0b3e0702827c5f9012207fa309c0350305183e30785650c254136393904b901a1d0a821c4a50e8e1ff43d94b13a0862c4c58b8439163d2c4e22784451625412615e82b3057e22ba823c2b705822322822cf9b06663eca821c455089610fc5a0503fa07e3f8a7bfcfe10d8e3dfa820c0450b4e070a81fcfe70c863fa281ec15f2077024429050398d02163c35050378d4e1b344c6c3410ff61ff43bd45538a7e154c385851b085117962f28945131a17144c549a98fd61e622f2c5e512a2170c4a745e58b8e17244d445e38bca158c2f1503583b6073c65750338a7e13942ac50318a7e116c1e9842aa05f056c0cc502d8a824062815cc0f181a130a2f9c6f50de615da1e4cfff034205960b2801887870f2425583c28be317cc2f88520a05313ac0a6502782ba057c00c50258f7a408e40487aca0430f341f5501f87b610c224ec4a3093a1bfa80ec54107120f4c22c842aa03714fc22f9019871210ba80bc3890a7e117c21550158de21c3a809c53f08ca14b42aa501187a61022807c5430d7a1bc41198712a01b32d466081df1991402e29e84d9021a0afc0c79009826a401e3a1880d0e6d4016276814ea00714f40ac86eb031a400637f874b0f8a20520a8c5f90a41051e0a884af028d3ffe08e816303413ff60b3819a9ff7136415c86ca9ff3068c7f94ff785f23fc27fac537098e14942a64ff382b6066a7f8c11303153fbe293844d07d53fb629b845709a615427f5c5270a6e1134045c4d30a91021e043808b0a41) (ReplayFast.packedGroup 6 0x152c8128486a3f3047407151f78926418414551f58d9a0e6c3d851ada35a1b22398c7150e6147862fa81fea3bf04d488c91a6a35b127c1d251a78f7e15428bbc1892223412c886c7bb0aa143c612f82a0a13b16441bb506987120efa823c2b523bd41060168031091940d6092900f80a6130a801c37321f520362ca85970db212f41df48098a561552403c11f0031201615a91768d271a4c84e47fd8a72478239fc4ed0e7d1fee29b91108fd714dc87847e58b0e41a21e4c54507911f860ac91ac8fb313248d347d58636403a3e7c30320051f36230910c8f970af482347c983b240d23b1c1b90ec51f160f09040831b14f40c645518a6e154212dc1b904b509760dc825c84b306e412c41c3836e070a0e2c1b703890d961ab8364883714e420d448788ee121a241c4770905153e29b854e8dff14ec37f41918a7a06420c4c53d0311063e29e818e8e0314ec38046fd8a761bf2382c53b0e09108629c8420883f14e420f44198a72106220ec53908391c963e287248e5b1f143964791900e1e4238bc8070e2d1e1e40387868ea3201c3a847b9900e1f62041c7eb01051cae3f5872a8ebb1fac3ae44a58ffa12923cec7fd0ff5141640485048eeb20243ce4771901a1dc238fc7750e3d1ede3ba87e48f6b1dd43ea478f8eea1e3a1c3c7b9070d1cce3f087328f6720143d94715900a1c522b0c7cd0ac11ece3e485608f271f3c2b047918f961582282c7b70a0912963d984a48e4b1ed425243878f220e1a38fc793070d020e392808280071c7c00151f38d4e45ce375815922e5152629b8548a3e3044c0c5c53d031547be269854b8a6e152a880c4dd0a6244028f6c15b0346045c0cd47038a761c0a7fdc6ab1ff53fde29e8ff6a14f150c85351b189da46c28aec1ad22b90c660d28318a1bb0b3c86e508f88f2423a1b4c02706d140be2a2902ea02b150c80a501f8a82407a1bbc35b06ed0df61ad837c8d0b11f434240e388fe038a2adc53f0ab5156629f85588aaf14fc2ab45558a7e1552249c4790925123623c848c892311e424843dd86be0f721bcc35b06f10dee1ad837a88571504215455d8a7e15721cac35d072910b62a0842c88531504214442f8a8210ba218c54108611c4e2a187128e17150c385470f8a861c3a0cfc545033d3fce2a28ff2833315140cc419b8a8a066a0cec54503391c362a1870c8e23150c388511f89c6447a8b8c31d22e1437e0d290dea2131adc884501389c6404a7ffc5451ffd47ae1b7840aa34f112c8d351e989d2176c36f51e78dde1bb431490a521d61b6a8f2c09301ad478e0918327034315140d0448f89be14cc23c8107091d47860c485010835123e34e848ea3bf043c045c4d30a6e04d488d808aa3bb134c3a08ff4a3b70f4c20747418e821f1a8ecc5db0db1475e0158076a14f1aec85343a98b920ea28eac5410712130a8e9c1e11cf9474603083610781472e2408c1ea25316fc1df511f8a7e14b423285568f3f1f143cf50bb8a7e44a23cac38320420e9c3ca879ca15b164c2ef47c38d621cea3ccc2d50236447a39fc6b105aa1b74370869521491cee2a186f12159122e29b90bb0f861efc3e287fd10021cec8d043a988f201bc26c82c12396128c24f81350e7a1cfc3f587c50f3220041d486cf06c21a1c24551cf8fd6127c3cc83aaa3431364160806f0b9246822a6c5370a99473615b86ab0d95472e23c84d9058217248e486cd09421ffc40087eb0f8a1e6439f83a9025e0d84072848ca3931364160806f0b92471e09a90890d994716296845b0811470e1639160a38314f4086818aa127424c1a051bf81ca440a8dec4990e8546ee3bb833e8f2f1ff43cb51a1a34204d28abc53b0dd6455a8dcc6cd0fee202e406853b10161bfa874c54321d146de2ed8670a36b1bac29d83010d5a1bfa857d0af2367126424b9000a3631ad416786e0a35f0b5436d51ad89a21bac18190aea3570adc8d4c6ab0d99469e2e4806d06c60eb28d2c0d303de034280cc545016e4062242c4770909468e18d8f66a2ab14f48aa47438a7a0d043bb877b101a1ff43a187fb0316468625186cca33f0af41a0519d86c63f028cdc3830755466637085b10985465e35886dca2f70a148c78286a2cf0bf435382bd0a7a043426c917b22cd1c6e00187b90e35460e18f9182a24314f48905195821a04ca8c9c06902693fc629e83051fe1422e2a1908aa32307d4659518f80720702886c3892219463625f8148a31726a439e478388aa3cd2397c7830e5d1e8e88c8728826f20343d1412f826e12640975189a2321dea880c4792201423623c908ca30f172426a806d070610fc1d547e98fd61fa28c2c4af09821b728c1c25f2121460672e83351ca545fe3bb8340a01b3b240fa900ca2fb01841e3517b901a1ddc3fb873706821b340f98134a2f311848165177821e0a5c0f08134a12f14f484b5091858e424284ac2f5021a0cf484a90b4a2eb18f480d51738606400629d9000a2cb13648b250b98a7642e2889c103003104260849112a2e315140918167034145be129834ea2db0f4c290516b812603428b4c09d0305459e3a1880b0316140c37f50d9a1b20a1c2ce8282a2cb04cc84486caa2c7097c151c21505430a8426082a2a00340040c5516181fa046c270814aa2bf143428782eaa17f151485f508b863e422a8aec4e722b1456e0b0817ea2b3)) (q (ReplayFast.packedGroup 6 0x10e0b08182803b00748e0818f09fa055c0aa8043094a03b41ac873081070f4404153358a6646fe3ce9119237d423626e9101211a1a1c0729334837306dc0dc8296a6ff14cc8ad537d8e921ea43a3853d26f9462e26c85c300d604d48c583aca6fb02a41c184a509f2106a9bdc4d902654de60b08180a37f13648df8ffa883313fc20c537786c20eb28dfd1bf02654cd6355933487933ffc9bb81a1079214741c8842aa6ef12fc090842b07b70f6c00c5375885e10b425f851d03414dce26e908ca6e300cc01b848ca0e3056c0c0418583fe413c8384165823a067c0ce812102c905ee0bd850f03091e4e230862f0cf1011e27c83cd079e1ec43c98047070d4dbe269854ca6db06d42e687b50ea54dae0ad93698a6a05fa9b3c51b08114d960b3819ca5db12bc25f83c4a3e34bb48f851f9846606820b1c16323f1047608e8ff2a6c7056c0bf4427884e11c29b0c3cd083945963439164a6bf146c387520d824248329aec30906a54d6e0159264a66714b4999535989b201ac910535780c20f0284ed09d1f714c5e98b8190a6ab18549a9c3170e214d4618b8352a1ef044c87b91f0a4f30e0c93c534f8d561a9c53e534d958a0bfc4d3492189a224829a5c10d21ee470293cc06b24f14d2627a854c9243132c26c89208b5f16c42d784c2a68f2db449284d109b213544814b6d898e13342648902924b24942698b6ca68b1dd41f653438d5a4c9e993854aa683043c099533f94ce267c1828b76a67b2e2418289aea6770d8c2425099a132152a99cc4630ab54cde27b84f520014cd60879164a66711a42ad4e5589c615626cac3631ca933f667e8c8f018e3652998c4570a9d4cbe17c81130ff60cf2996c16125b104161b88105211d4cae12f915ea6530b3435a90d2a64f202c3dd5325a1c24bc2991d1190f7e3fd2990c4e90bb60efa8f3c6b10e1a479c388512b859a44aa98fc08d00311ece05b843086230c44162917104be08ac15047858f661e1298ec5ef20e54c6e23186330cf14c6635e9304a62f496420f53158c621c3a989c50b0aa9464e1609192a6233fd4987d2430f754c3622e842ca6170d7c290530985061bcc983c59d0d414c163188710a6070c34980c63120294bfe166825325914bf616692f6a5f70b4c1a752f985a64bde12992f586120d3a979c69b0db54bc6292854aa5df18bc21452eda1c23fd2975c3170c7a1c42974c5ad22154b9e03585c321114b960fd81c700314b5e96b801885470b1415152e3a2161c2a8a5cff505fe05643dd904b23e13fc67fd914b0fee140c8258ff0a5c31db43b5909b25bf20448a250af82b20c0c37590ae8e3f1a9c36540038e3e000a96ec0690582022a151c30704be0a8c1a752db800e4b5a96cc6f105d54b5603492d5058220040de8134a5af14d404d9054a5ab0b042e286cea50f02a4943841ca5a703440c4809302a6060a968c50107d94b3e05480d0a59b02a40c452cb8a6a148293ec15924f94b26187834ea08f01a482352c79e6612046f052c5872a130a8ffc11323fd487e054921e8e4b1c94400528fa51e0622961c391016a40c2960c74d10054afe3ce86caa57b1bc438952bba4f6060a8d6c389085144162989105091a1a1c1b091aca5731e743cb91ac9c830d8c72052b78d5e1a120a4c4ad0982052295ac03706f14ace260814aa563027400c52af81520632908c525098e111c1b19210a55b0df42cb840ea5570684954c0ab01620062953c0a1254b11741e99214a54714d4813817e8ffb0e0c3fe501188ba4042950c31f0e254a7e35886e0a53b1ac4385529b895612fc0a65299814203048798430a52f0f4c218459f8b3e41b294ace651c3e07547085293850640e414552918f521f02947c4a108354a3617f815923e14a2e30b9289883e107425092878a020622942c38908e14a0e25e843083370cac0cd47ad86c614a43d68484a50302a43e7527f8c2a1bf293ec303238149ee01b837aa4f30434054813124ef44649195275810a027a939c52f030148962309224a4e311ac29784e30aad49be0ad8123064e066a936c383015248cc3cb83aaa4d71e5c1d35127875a0eac2409126a4d309fc0bf52678a3610428ffc15923fd49960268078a4c704343fec0a90ff94986196925f8de21c3292ec70d0e160bc430a818f24b7107492cc7a90e91495e26e81072119495625186caa4a70f14928c4bd0dc1493e018802b081949361ea8576a4971ae41318684a49313fc37e512986c244a2923c5030dfd4916043809ea487412c8679145a28a3fc2404c4db101149061ec8625085148fe35386fca47b0ba4290514ba186452c7fd5089a44242248d4523b82ce068291cc02d00f148de2b686a0a46b0f4c31e842ca40f047c90352238136488a919c7470f4e1ff2918d22121123fea90cc3052432430a917d1490e1548b6015809f001a01e2915c5fb0cad48a637592278d4e1bfa8dfc687237d46a615c91a8a44b0e24215522387ae102a910c10f057204d290fc383083548763c887d2a4371654305480787aa1482092c125100d486640a909b031d485e2728554a42b18cc2165025a04a120a909d0d10a99484624290230f7a152a907c1070d41483608e8018a417134c2a85209895e40ba903c26101c548162cd837aa29f453c241520387a610a2900c4e50ab947fe37582ff200147f6280841aa3f7) (ReplayFast.packedGroup 6 0x86c4ae499992c2266410a825305e22e344d089ad13620d2c10c8bb29363086460249ad8a82150c9f38ab493430bc45c685430a8a25544d6896714d60b4c16889b1115a171426880692111258617885430a8a502410a89611342259c535834b286526861788215043250244d08bb394d62ab24b0c2f1042a086410d940904a6258418289a1155b15045df8c0118724f240ee81d103be4ffa4b0c5410a8a25764b08aad12b925862a28aad18e22582556c9a114d730e41488c0093430d2c5ee499984a60bc42a0853f0a8a2ab4a04821b043208545d98a6b134231c44cc4a6b8a8214fc1828a6b14b2185c0548bbc976715042a1853f0a8a269c5af8a7101522ed41488bb906962eca556c2f10a8614fc2a28aad269a50045384aad85e214fc2a28aad12da0c044af9401842a2e32556c25305e2150429f8303060a2afc5568a330c2e02a45c68221043e2ef286cc30504a60bc4113821f171a4f946388a3498cb018406b4c5b8a82150c2a2898301522bda616c0a915052e9613a82ea97272f745d28b930662316c61682e121b1316e5c98217281d2f2e5e68bd304022f2a3e2c1b70f892e4ea149423174a50041988507095250d4a0f825527fa50dca159439285e09cc8818c0117ee2e4c63281b7003e316c3e2874f8e9e06d2a1cc5130a2250c2a1bc5130a2209bca185435974a508ca19c5130a22141c0bf82712863085c175542f8cd650b65fb8c6f041e3142a15cc0117ee074c5c95429842a508a620c5130a2208a41754c13982608046204c25984a2fdc1008c50a847091461253ff97ee2e4ca0b8c64974b0cc42a1853f0a8a2e9419793ff058e06cc5ee53ffa8464ffa623cc47181208145f450d98a26141c9fe90d8a84f05cc1455423842e2e965d2940e98d708541544c318b3a07025d2cc31280231aca118ba4a84b00d482c5423841e2faca09c08903fe00d42b281c098d72f741988be5058e504a618c3310a7e151461d8be5281e0b1c0d98bd2985b30b46184c5b8af2162c2c4858518b631ac01b837ea84343ac36f4c578b26418a5d2d07d18ad2e7633e825c972f50845ce8ba504022e5aa10d42117c6081c5f4542184060834604541f8a7e15149f8541da7fa0532a0dd41702995036a068c24a83305648e054178b265052a09c53f0a8a06caa00d4012825505601781c09863302c6188339187550061989400a81f503c62c54138a26141c0c054118cde0952a07cc39066631429f0d40b27c1503661c81f118c9072e2b781cb0031500e2d981cca7ff4ffc6284c0581522eca5f2c5430a8a500c5f293f717f74fcc4c14be5a806150c2a28959149628a61818a2897bf2f7c6028be303a22fe25efcbe517be078c5fd4be583ae073c5f2540b8b664f6602881cca38f04348e34b8d897212ec9ec4b8b97162fe45c781d317c52e2e5c681cf03b22e2a5c6cb8d03ca2f7aa04c5130a22439a8ffc6ad23fd4f869f0823aa80f1d3c9f54c2d985a30241998c0498e3185c63854038a8a500ca02c2fd05f60bdc4ab54038a861514a018a3b05ea259aa01c5430a8a0bcc17c8972a803144c28393fd03054ffe61c833918494ff629f854527f703ec0d953f98a4a42ba4a0c5430a8a25042a1854527f2250c18189eaa7f3150c2a282f505ee25529fbc305060225a29fac04527bd4fce17f8a8c986715042a28c32a7e305040d94c2d866a0cdc61653ef8c964fb62d185cca7d701249ef53e980a200629f3c5410a8615149f3899d060225729f3c5410a860c0c17f8a60a7cb15042a18ab5060a28ba4a0c9c912824f8e17e89d8a7c316b42a085430bd2197431f53df8b52070a9eec04927b7169c0e153d9858a0aa29ebc44308ae281a9eac27b03054f4e2898507030530ce0428c32a7a3018496753cf8dc21b742e790eaa5e3131c97853cd888615429e5d0e1031d4f2605489bca78f070c9e2c5cd27871ed43ad4c33809a02e25f7cbef186630140f38be4a783139c2ac53bf89da1b825f7cbef182a07ac5f14bef83c607c45f753bd83ce07b466053bb850a122414153b98b3218429dbc1ab02f54ed60548443222206329d9c0b722e118ae315838f08510dce29883d308ba181c1b98408a7630e0430a8430876f0edc2c8803106f94b3e21c92cea75f16342ca86d8a75b133c2a852b9892a12842a590e103153c6e26a85c325713a1e6a18e8704223c6a83ac67d20e94eae0188591076e0dea9cdc0fd091932be9cd8e9b1d020774657539ba73607440f48cbaa73733440e98ed2996b32d40f381db03e6329a65ad39b03da075465a53a9a7524eac790539ba73632a29d5ce91041a354a9d4d3a91d52080c6b953a98402081c69b53a785164e9606e826c9e2704f403b4e899d123c4c75582091d413c4e10082051f0d3a267448f27041e3c4a9d1c02f20b147ee26391faa7431cbc3e35325898e4c929cfc45b0aa94e767518d6904063c5a84cd0990d994e6e0f08e78a73314ac26d8558a72f113422b8910a72b059c10c819ca0e30694838539389a215329c8c41d271f13cc2a5538d895a02029c5c70f0e221aec8855389862a3fca059c5270a9502b605980ad00314e1e050810b03314bb603092eca70b134c229806b0aa2446c910521da43a17329c1c03909254e0601c803d09194cde29990faa61f0bc430a90148e63044c35584d1060a4cdc1e8d30f0a99))) (q (q (ReplayFast.packedGroup 6 0x412c9468ac9061a06ac07d82d125660d3410d92bca8832dec7f587bf223250fe0869109143d48c62709230a87b024ca04c24101ad501608680e5025a4b4a8dec9a10dfd448688d936ea16f486449e5037848e0d023c8c10d22e51d7695a940906f11aa617c82f514751a96a02912112e517f6271845f216d162617e880b093240da0fcc15905ea46f4a1941f793ae113c08684d900d2171496a9109238e1cdc39e849f0d521a9482581370eba1fa493181f703f2196c32c81b70b1217f431088670f221f7aa1bc3cd0152062492c841aa85f412c867942ea1fb0be408682bf21fa3fec3fb880320961e04a1b543b85fa425c28190b8a873043415f876d0ed206f484d87770b7650de0c780c10681430e087813321ee1cdc28190cf218550d61769094a867056417a915490171a9c17e834122aa1ddc281880aa68b0d048aa877909ee14049a2542f85fa50ae9138503238150a617b909318b1401e17a810d2832401c2dd542381a61c9ca0fd04b219e06342819226a83b0c6c8784c158a5e136c60a501789b20afc366479f8c02405c80d83cb0c2a0fb43cf8656a38f13648e3540f82b20bd417686ba8fdb113c04c860107de196c3cfc79f0fd9503635586a714955026081817aa8030d7423d84c28caf180432b514f8996453a9ffcf430cd23d229fecbcb09c248149184c6b842e31aa9fbc265022934366a884811a194f9e2b2856b0bc1045608a80e2a56712b4959518d8232017a7dcc50d0a3e05f278acce71f7207b47564ddb9e2a3c7c2408dda9bdb37b47c184811f113e06255918c9bd73e046f584811edd448617a9120a7cb0f1c1e0859120d94f86026802b00f54f4e0ae826d0aea409a9e4c4770a521412264c4490b8613229dec63323594e7e30b8703227a4d828a7d14f0d9d4e6e14582830d0209b29a6c0af203d4c964138018a64320cc00c52af82c2431a918c0fd0fe9488e29981612443041c0bf509da13a3eba90cd08b11b147ee271845f0aad47160fd809ea32f14bc8cb51a98956155a8cbc4db020e440a19dc24505da0cea8c9c529267544b609080db0031448e2e285c31169448617982f712cd442626c9192a1fb1364918508989b242223d6c1132431132626487ac901b163440650e185f64fda789c02d1e2543660f593bca15314948fd507b8bde4ee2492c921124941a626c91a8a0571364910438786b20e1a244c59b09113f2e296939e98e314d49114c5b89ca465a0cdc12303351f362a187cc8353045c0d44a6b89b629aa4f5c1ad13d5316637582f7244d311e13391089883185c20c87008d771d2c0c643db885e10b41c883da8a93152422887c10fd2196a0d4c1a922451ade35d86b7221643943874c3b88f241ea61cc1a3215130ce14582830d021a8260ec35b0a663056083848c982743f419983351c4d302e7ad8d5907d23d52604c8870c02224a602c0fb21b92f2e2998bca98030d6c1af91c497f3136c29590fa97e70d6c5e54bef8dee14825f6c0fb02f52fae7e48f350c8e3f2a5f4c00b0ad207025dec51f02fd1f2665a8bbd0f923a040f28cba97c70c0c5efc6ff17bb128c0c54bdb80d2022a171c2e30a412e362a1847b06ba1af45c64bd386064aba5e6c4f308392f2e270939a977f13ac1e04bbd996a332474681d31d912ee61ad835d26412ede0ac8b8a976b137c5d9c53309192e5e26f848c971f13b423d835d0d6a2e3608d84c297174c940c5486f90de0d8c4384afb857e4dea556c46120d129ae295848c891312241be49eb8a5e4f024d6d0e10319268627a8503224126661be840892bb0c2483e461391ba3092283c005001a027a25dcc47097608041078c1889772f8c1048bf2829f053c1208b9313d1053e46e8b930c2615042a18c0917c6083c60c814f045208bc1188bf9176e30742d4804909762e3c5c5801f13d6277c0e18617082e1d5c4f2897b0ea219a40da8581182912ee46e8b93029e08bc5db85410a8a12ec4a180a913bd12ee46e8613029e08a45ef941f1795053e46e8b930c26266453589a10a22144c1758b9717c630241078c190a8a26b455693fd0976053c61993e1176e2fbc62d8943060a26da25dcbc3172612dc25c84bb0a0e12a413982d5220630844ae848120560dfe01b859706fd2ab646e8613135a144c2838aad04e205fa556c4bb095244b2535c8dd0c262e5c5568c0917c6083c5358c18955b23743098b97155a2fa41048a6b17e52ab646e8613172e08046238a6ba0fa0c6ca0449b188962b620a7c4bb095250740a749ad8a7e15140d98bca9343150c2a2832f17ca26665f58c3b0402302a4bdcc1317d9258631686270aed250620b8a408c2723744a0826f04f6184c0e085650ad216644b0941f179a2f4c1048bda92c312ec28980e312c202249e949618a26144425b84bb003207fc1758c41045e017a309c507128209ec289861292bb150c29f854515fe2be44bd8a430e622bea4a0cb9311ba25744a081c092bb164ca0689e8928300d401c93d291bb085c62c8b930a862574588821512ba23742a28b93130123764ae82f1172612e429f84bb0a0e12a4181896128120aa41558a87055a2504163826f04e209cc46e9103021a2a148ee8061285525861828541148208640548bbe92bb0bc44b08999042a2e344ae8303060a4f944d8834b21b22ab24aec2f1042a2e3412985410a8a) (ReplayFast.packedGroup 6 0x50269468ac28f270c1486144f9803a0b2c3c984f911b20b2c00e879309f25024162830701ea040c12f82a125cb2094972540989f24c642939458a5bb210497244f989a203947f587bf2232465427c94428f2724bc165801d0f2603d40818a6f058a097c18382a111224b923c9c793263229ba189c2c514dd007600e89a5062600741659409125e4c0c15c84d902261aac5c1830525c24b7c14c879d223241a496e8134a893457c8ad5409925e4dfc56152df8e8e4b7a9bfc2ff0572136408986ab251a1d1c3ce91190ed641a409a829925bb078450c43d98c5e0f62917c3171f1548461c88430a40f0d1c7294313803a0c4c4d251f78a661482189c01d062624ba8fac6a70f21473654a85c913a1453e2258383286d20162e4852906c6453a189c01d14de0b141ef945d06261e4e561810d23e62e0a245c2c114310c4e18986bd0916086c388412b816a006200ec12b05961e4c00e88ab1fd61efc88c902b270a01a44a2401d900a00742688527089a152c3dd9211240d28562998492900b00742688527260611342a587bb20964a34476401d803a3fac3df879d1ff641a43dd904b251a149c26883d1100a4e1454e48058d0e0ae408984d10f7e446409a86ab0a6e201423b84a507362cf2402c1610b7e0f7c50a853323ee124c9bf818324f60d2c2cb867b0ce618cc236401d9fd61efc3ce84d10d560ae48348113223204d43dd904b251a1da429b801d08ee51ac252830d265a0e6c12b880513ed00767f587bf0f3a3fec34382b90226134488c8135232a1aac3dd87690372412c29383d10a6e007450a82f10fea12b4982479382560b2c8e691f511550f663e687930a360f642eb922ea5a30c3480a51f5821e149c22692dd12a547368fa9211239a1a1c8298bb78226249c476844d05fe2eda903d04b07a2481a908c4d10a4e4c0c1e8893ca39b47d48e65207a51a23ba8e6c4d10a4e153426887bb0f7e412c3ce91cd251a22c28fac4d10a4e3fac1e887bf22321eec825928d0226515c0899303289d285626882b90f7e44648ca902b0d56044c3dd87690372412c9468537003a0bc450a930128bd28563df9119142946f659e927d153543960358b2aa04b01ac5284929860646f235bc38b0b790f3e35b9304825704ac455812b079d122e189834e879f1134a048fea82570b2c09583cf091613e61878253058a0d3a209c4ad0825122e293848b0df2512c35384d10a4e11342a587bf0f3a1ef43ba87bb219e14cc1ef816126fe060c04984f924f6124c34386c91252232c2e489c692531a9c2688527089a152c3df879d0d0e510c36548378112027a27cc3df0d3e47dc249834b06c2165c2c883eb0ce613fc93f448b94fa1344293844d0a961efc88c853307be2364268810d2212122c8fb869f106e0c5c35b89ce89170ab409a806b13710f3e09584dd20a6423c60e869f0d2e0d8427c848b12520f7ca2e8527215e23b435384d10d0e149c2a687bf0f3a1b241cb8099079d24a6494893c9527057490349298a4e13442a687e38f7e4464a28448b8626122a27cc12b211e0d8482986970d3e1a1c26e8c1d0a661344293854d0f7e1e7449486f90d4e1b24a25852709a215343de8775072e05840c1809309f211347f7902107964ef446744f981261a9c26883cf8a4e15343dd90cf021a1ef43ba904b0a6e11347f790210a0213fc27c83cf03121bf43d880a70b460e1c3f1861e925324a453e49cf862e4c12494c3170917439435b87108257122c4cf92d1091624a4455852709a215343df879d0f761a9c23b8537131e4844812812b025a47d2494c96526322644a3188ac89174b44a24892928b6149c85788e51526122c4e7545b8a4e0f7ca2e945a92531344293854d0f7e4464a2d93191251516e52688d1091626faa24d46928ca1be4968944928b6149c857946ba8c62a6aa34d2d107be517446c946314a1519e1b18a50a8cb4b44a249319127a2cf4a31c06b20494b469689448a37b1a9c91391bd0dd623b2a30c3032451517e88489ce925324a40868a15a2122852968c44d25a15176162830728a94b4698c92d11156149c268854d28131f1c397809912a601a4a0452d1a5a2516e29383df061e0b14a2a945991da1f8449e52d184a6149c268854d0f7a1dd43dd904b058a51641a78f9b1e760bc4103820925a24702a2cc10d0a4e13442a687bb219e412c162846105460d3c17889a12832063c91380a91569515e88489d6a8ab058412f915f0506060ca22c0892889514e8848a0aa8a30434a27d109144d4c661899318a2830ab48a0544d84a60d4aa24c52709a215343df91192891512e51c89650fc229f2a24c8d912ca0434a23d109138d510e16089c6a77b11849de5127861a0d3a165c2cb28862c2c07d83df0346045c8179139276e00ac93a502589a2149c223854b0f7e44643cb902506c6449c1d386c70942022aa21c2cb28862c2aa22c035013d510ea218b7aa25b056c8968ff2a887437c53a89350a4e11348238a1ea25b0674042912c90a3214400c42cb85962c2a942c3c5250a0f0a89cc1ab01f644e2812c44706c640942a554418c7a4586389851b207710b4218838908e9397e2a186f120750d3688184dd23ed0b2e5bd89ab288224d41a681ab059645845b88b7b07be45642758b350eba111c1b184751cbd0d362938a7509a2153439887bb170e)) (q (ReplayFast.packedGroup 6 0x5848e3852f09920fba3cac72701a513263d780e50f2a0b044f08add00d613223d7c16107be060c95a8795058227844ed82ad0d8646741b192931bf6505c0968cea8f2b043456b83a915b90fbe1f782c113b607dc0b0852f07be471c1f782c10f5e03940c18093025a278429484d906c6112c3ca8af5245a2c2c2318cf08f5f043426c8add13c214a499d87af0e4244921f7c1f707be05848e3810d09b20fbc0728add26f61ce4811919287df0f7c0b091c7021a1364297818301264ad456e8b0b15fa0d8c225806b0a5204d43ca87390e7a2bd43ba872b08c60fbc06b82091f19471e08392c0a327464c57e4ad795ae471c57f52c18a5e4b02931c38324c5471e2e1806b0d4e471a960c183222b136c9b89114a3a3091c405518b857e0434409c2451015203e353943a8ff3185c9b087ab0f521d3440981890a0648fa3cfc5970b1a0efa0dec4d90d961fe44009023037a120c8e881348753113c1d445fd8a52203a1d4c363231507de29783a9057e17f437c92e10f3e2b2412881f6a0430afc08694a48fdb0d8c55d479f821a44fc2a98a9b0fda4b04559479b84a22cd22fec3a9057e043426c92e115a21a9c17e880b28561e7c3fb87370f361a1c36685bb26f6465c2df8061157614a424080c700d603348108a9b0bfa2acaa52c6ab05f2528ea4694a18ef60d02a37c6bd06521c4a960c06b01520e0c93b85baa29f1af419493048fdb112c21c8a908f3f0afc26c86a705fa51ba1d4c10d0a5e2a2c0ac91f316220ea457e85290fda2b7489f8b0b0f3e2bd41e680a903121d143ba83ed889e026430083ec8f3f2a2c08691f316220ea4297815915fa1fb456e913f161614a43cf504d8142185480d479f889e0264124879f0142062482680d28fdb14a4086852f229e0d8c57a85531616170c3f643a9821a47cc58881590a5e465c26d86872582292435e83a9227e526c5858af5089e0f3405481890e921ea420e8615292d0ea626d8add075227a2a4fc0a101a5473e8e391cf0e79154e31784632672154c2aa549d8492035aa4dc52f2933117c2aa549786521c427f8cff1125d525635582b30d95524e1598113212d523615f879d22321dac8348ffb15f616ec14a82990cfa0364a49548585fa0be4538529985ea4a62970c2bf28693fc6a3e82bf021a5214a488a6f0d56523416d8ff106464cb412b90c3a8720a527f8ca6f0d560afc08684d917063fc4a15947325c2430c3fb87370cfa036414c90690b76524e12e90570f89524617c8a6ea91f041c3fa5485a8fa523416d948529155236a3e82bf290d522e561908b170547ee28691faa9130a2c2ca8c32a90f50d45615485a2ce2862a40c51d030551f61898b048feb1a7c3fa471b8e361d62a3dc3930b7950ae82590cf28554f269e48a8705fa2b129e4c2f506062c1a94cc2f914652ef62868bbca3f7147c0c151b98b7207325f7c5750ae60d7c5f750538ad215bc2ee431386260f7c16880fb0356051ca2c93b68ebb01b445d4313a0a60c4c8dc875d0a5e06bc49385291caa2424407c5c306c61fb612487ec875b0d8c22485c3099614f40ac86eb244e203c4088813102a4f243cb87e921360f2c1d283ad0702128494c8190a3731d7429781af1caa1904361807f0bc652042e28e708b3f00f42cf519d8b8646723aec75d237214bc0d7893524e2156c48488c300fe19bc2e4806d19e946e6086875d047a14bc0d791b916e2287c03491090e7a26a439587d9166a138c8fd855716c610cc84f51b9835e49c403f91b929011d763ae852f035e24d449392712672156c484891d08660f34054838308361e9c3cb87d9118546e60348ca48ebb46e4086935128f61d7450f910922320b1496f8a748ebb06bc938807f29024d74353810d07be520c3ae947d22e62a6aa41c10d22e62aeaa40c9f728ff01ac6525351835e4d42a3ec36300de33aaa3dc1af170e289c938806900fe32928dcc1af06a90c4e189892e89171a9c375830323710c4e2458331030e007450c85c500d2422418954798c02196aa3bc391003151d60198836a8e74b841828294a8df1b2c3fb904b219e491c8e0545d8776178a245c331030e0074497864107be183c2459468a74f4e9c1425053a8de1a1c8cb9052a57715942b386f6a0a74aec1988187003a51bc34383df125e1364083945d20a629bc9738b30a6ff00dc0c152bba6fe51ca593c5330926414c59392baa8e70f7ca378687069b14cc083834ca8df51cca37511589b644549028a6aa8e70f7c08381af09b614fc299847902f605fc9b8851f24890dee1da904106f551c60b88520a8df0cc40c3801d125e136408692d514313fc64978b831fe229ba9bfc2c5125e2b0c9bf8a6ea8db51b418182ff14e151b6562830514654b067fd92c1251951a63008f7a937f51a416082b9137d51ae0898294a2c719043075135860e458c89a546991760adc46854658cfe1bdaa31c0a90835517e0268076a8b72a4c35e81250032071c1545459805620daa28c2011d79510e35e8710976f150c82780890a421bbc0ff4b278b2a165c249479384a60d5227cc4cb09aa2c9a00ec01d01ca0b2c27c879328862edc981944b8e6224f25dbc01d09f21e4c0729443020e2edaa21c1131fd60ae488d937a8f2724bc165801d09f2039426c82b928864c0c3c98b82a88713e400e80e50572044c9bd87372096) (q (ReplayFast.packedGroup 6 0x1214a3e83231382430e17c8f230ed2430a791c1130d560a5412b932c985f1e9ca3e824b185e4a641a08777209650245374c2f8f4e51f4a48848506461bc40b0947d04960d043bb876905d6095c61792bd0d4651ac5374c2f87be45f4318863d043630ba3fac7f522911e9ea3e90b10f4d30be2388f228f4f2864a3e9193090a07dc12584eb02362b0c17a87a701520b1c35e8329185e47545ae509da13a1264a1944cb943251f48c984cb04962b0c84ec2f52139464e242918303ed45f621c844f0c6218f45ad5175858e03f460a45fd89aa17f28b9cbcb27fa14cc07e937ea2a30c6ca2a4dad9aa6333405d8dac890b2e0ca3e90b1090a51f450c824b28522b0a84ed43309462632826c6a7101612644c64485a8fa42745c1904d090a29ba894c24b1431449634390fd81f6454284ed47d213a42c615e8a18a13b2e0ca3e81f705fa0b1c8d144c981520f34264504d857a3fc615989c09cbf01d40e04a3d81f628f45e54c5384be41449dd4c158a6613849fe89a9a08205323ffc7ff179626a49bb431f8d7a0c7c95e4a3d8a86046c35e82c718760ebc81443778b2e0dda409c32f1cb90c4e08d82c7029907de18981f71fe117f6122898c8b7713fc1f643e187c2196a242c11310250e9626a852906c6120c36383a487971a9c94043ad8d4e433ca0f904d0e0507de0de85bb079624d412883ad03ee249c29485fd123a0f34054844f013212141f645fd947a0acc46c85fd1212117c31e946f0a3646b251ec251089e28f447686f10c7a51bc46c80990c02314a51ec25103f21e9c2e180a122ea24220fbc3ad0b7606f41e5893504a207dc48e80a9147a0acc90c940f11d928f648e80a908f224d4128852f0a7e0f7c3d388ed02c21bc472f85208f4f056417a9153031907de26d83ad037a0f2c49a844f0b7607dc1599219232e3054476949b05ea0d84343893504a2242478d877b05da0cfa0fbc4db293616ec0de83cb126a09441ef89090b8607e40fb88ec875b16ec0de83cb126a0944227852f07be24f435382fd2162247451e87a7056623641d684e329310eb649386a7216224741ef8909075a170c1b188ed063642723d3c2fd2852202c3d388ed02263ecc18d88d8947b202422f8a3ca163113c054939e947b30541b091970d0e24240fb8f1b11da204462c47a785fa0d042c4880b0eee170c2508137219e2424620845f12390f2e2dd81bd07960af446143cb8b7606f429783df079624f42a9913f123a24241e6843907521e943d387ab0eea1e743a68a3d124e14a41b1809907d528f648484d5232e07dc34388ed147a1b2a1e5c5bb037a0bf485883cb123a02a487e43cb85fa18cc1e58909224a406a1e5c92705fa118c294844b06c60f2c892c0a121fb507c861c7770f4309141a043cb8c660bf421683cb013209141f583410f021e82858c1bd0b7614bc1ef9197020e1a1c85888ed02c207dc08291c5030542c63538c5922e6204424c92be8993063c92c84c8931b26343654e5f9cbe42262fc83dc98a70be40899344987f17cc2904c1f81760e9a589c79d24a92b5e06083a69487091419f4a3d894642d239cc0a901a516ee0de88fa899310e420d43a988960f3490f41f782c2471a0dec52f09920ea489f81f7037a0f7c2dd82510646183c30087388b7706f429784c9075244fc1cb81f705b6422c2dd8a74875313240de82bf03ee058416d810d07be471c8458a3d04a2408453383a914a128f60fb84c9211606f440186f102c214bc29f83df064628f4996871304ae1a8c53a82bf021a0be48614a3d8de217d431e81fb043611bc58983dd0a4230446298335187d200e19193008ff3312460f820918d11ebe271838908be0f022ddc5bb21f913263fc81bd057e07dc08687af23a214bc27186410ab20b6c1ef82512042200c3438a7d0c1e026430084c902e6362a401c4d9021a4b5451347af837a0afc0868813037a07dc3fc87af100516ee15f810d09b214f435582f9291a4084a1c874705320a547fb818f009219f427e81550152030412e85bb21121d9439b85a7070e1ec2401c2bf021a138c0b082db0a5e0f7c3618099048a4084401868714fa097c26480e501ea040c57d873d22321cac3bd834105e22e1c175846b03f6146c1c693bd27ca4f445b544c982c2060c12f84c9006a0a22401c161021a14bc5c38b7714fa11ac29490b104be0c6c17586f301ca097c0b08183099200ac01b803507860a242eb86a0871b0d741c647f9837a0afc0868813167a112c03585bb0e7a1cac04c824501ad0fbe03589f8837b07dc1f781bd0a5e44fc58583df0646183c30082490e733d2410d90148e4b138c2aa448581a61cbc3d041bd837a0fbc0868b1109c614bc2aa845f15ea113c05487f8837b06f416089e8837b0fbc0fb8a3d15fa11dc271810d09b214f40de940d16222c2c524846b25be1e7488c8a43094906f6271852f15fa14a41ef8b11037a11ac58541bd8d4e11dc08684d90a7a06f4343872501ca4dec39b87390e421ec481188030702121489486cc8e4b097c0b08183288a0a220dec47709b206f436583810e49290e1c086cd026a16fc8be4a3d87de07dc3d7c1610a5e041c0c1810509930f7c41b43ef83ee05841ef91c70992422c1f787af0572290c2fe8a3c8f5f0fbc0fb84c921160f7c0b091c715ba04341d484d925ce290a264c3df03ee) (ReplayFast.packedGroup 6 0x43e45378169a692489a0a4c9c70e622862088c16927ed01be08882bd057e230c8ae8111057a0afc46191c31426011c17e8a191cba14943f0806e8223052402382fd0d4e0d04a14880b0bfa16243bb877f09320434088857d219e507c87c92270e0613d437486e70a9a09641638e4684b3168c30a80a1051a24bc46188ed1042208c2e285c904be158449a89090e3211ac80d82591c76105c48e414982920cec15e82bf22ba230a19dc14922ba0524023833b23e61264086865b0916230c93885c912110cee0a48047067613648b3942f13ae1cdc90f9194867708fc4614149808e0bf472e833b057a286427c91c3142614943f081488677011c17e8e5d1c8e0b1c14e8e2309f2459c0ed833b125e134424544f994324734461433ba2ce46a20a4c23f00df0c6c4eb4047808e27ac0a4806f05ea412419d41f9a55a102a0a4c04722ba4ddc037804702924574970893c829301bc17a814900de13e40fc9433021a1af419493050e8513e635e8329260a196a037c04709f20acc0379049250228e23d3c2f9022645523a1c9350b8a230a32dc247047e287a27cc04700de196c53e8ad1250213e449e465b8cb64a042738547147214bc0fb8557154e10cc232845b15364134559465b8e86196c1918e3f243209c4996465b8a8e0bc417c88d9100648640fb84d914ea039452b932d048e465488f827104ea1cf45288e3d1c1211543f485c3041e196a3a1ca3911da13e6122902080df011c2a3828d00de2274568825f0a5e457490c81f702c242dc07a810316aa0604086911f01362cf40928019038e0c6c51382ab0d464722037d08b22ba01bc19888ed037a2a9c88f8a9b0d7a1b0c19493051592170c8c9406fa1160bc435e833111da06f49828aa7223e2b2454d85c311da1b0c4eb85e300de01fc6514047808e2e0c27c8a6f05660be4089874302b20bb484b4743958629bc17c82b303ee2d24973892f28721ffa27cc0472162011c5c1908b15860bd4a43892f02930b1c980404789a21e9c0238a7d269e204c15982f902261fec1a081491fea488c5bb414982260be415987bb0f7e1da43ce82990d9a076c5134047808e05241cdc2bd09f1052617682f502b2134419e8a950fd61a1c2928742808f011c0a482ad056628e407d90568293011c1cd814909a228e408987fb26c20d021cdc2f91472052639d80fb25ce0524a2c817a808f412402382f506770e6c825877706750fae34787ef0b990e6e17a81591fee506446c4047808e412419886c307360c8c16c8e3e8737134451c88ed0d56044ca4687470f7e430c8e04047a092134429e82f910aa214c42b88d914721cec911810d095a12f43518a6723ba11dc2928ff503fa01843dd87bd0f7e45243d887750f3a44642bc90170d9646542df85a507361a2424080e514a2456c0bd83c70a6a024c2198a57008e0faa3d3c7a7058e28a47238e41857a289a6cac453074d0b7e19492c121221b9412b82de945303ec51482bd1c820bd485184eb23860ca49608a1313ee3ee495f92b51b2a2802720d18313ad28a6163933b058e460c8e180fb22b213ac9808a9b15761af45148fb9257e2a9c95a8e408f4f1344991825f211624f415f922316ee3fd451387bf0f8e44643c0919501ca456c8af823f0f4d4c8e991893d25c22b42991d32f268a4ddc07284d12646056417a934b26d14c8e4768abb264646529a2d34526ef0af415f88c2a68b4cbc9a282f502b250d49b4c9270a4a1fac19d5345a65e1af455d8ff50f8e1e049a29361847e275a9a2c341177a28a2997c107265d4cee17a9300a65f14cc0bf851f25814c061948e3ea5cf14d49575057a5661cea12ec25d20ae070a96ac45301ad4b0635e83290e194886299922090270cc40c386a91025283e0868a0ea57f147c9b452998de2427219fc251067d428e16390a2a50314bc957526b82b22f4a92ac0a1031948b6194945a807f0dd4820803ea43f039490cc52f22b50f7604383dc807f4e0401f474b8e96062a2a9c5530c5e118c285850d085212f438551d1a1da4af28e6c4d105fa1a9c086942f13421eec8619000a38f0dac5e551a9863623b28d1c4b10a414676191932ca32f0afc84a51938bc639628bec52d08b646a4901517588b6155a892c45327591db693587be852b1aac08982948e871d0c19e8a670ff648c408688d8852b0a543b690f92136449254ac33d0ef62a543fd4801a92a1fdc400904b21f244967fb90c389ee153284ec63128dd413605484d50d560be4089937d031d3fc609b92869e4718f4a374c2f85f20c8c72e4b138c7a11ba55bc10d03112a5624c8b1294530bc43864a0f8d560be4a46480584960d023d3c2f106811d0e26882b3265d12160898383099107de0fb89eb09091b3e1828a288bfb0bf482644f98566271a265c52f035a4aba242d47d216217f4a3e917d099607dc3d3848528fa2cc4343923109f21be4a458a1902b20bd412585c90e8517f6265947d03ee17f4159912514dd17f6242947d0d9e17f23ffc3231e451b3e19190c28bfb464c53744cb8f4e51f426586ab05660be42fe8b30899729bc26590b128f9132e8c981f702361e9c1ef86cf099645d450746cf8f4e51f40fb824b213a2a548e6844b09aa201403686cf0ffe2ada3d3cc2f28fa0af43d38ff0985f1e9ca3e8c2f22fb29bc122811328662b0a617cc2f0f4e))))) (q (q (q (ReplayFast.packedGroup 6 0x9a40528477021a3fb43df911922121f043dd84570a7a428c9478a01138e039c00181570146025c04140a5917e04342a381ab00c609a47f687bf223244243e087e908ae134405282b90d8e295c1249478814b1a1c8ca80e50516417ca348a0080c70f84031810d117e29d49c282b9166a42345b891dd00d2287a031c16108ae3fb43df87c70f3a1cbc0318ffb21163fac07290a9020e299a031d08b0d0e04347f687bf223244240b086f1061a4cb42a18911142604347f687bf223244243e3872f0f3a1eec3b484570a6a095c268853d08ee45849c286ab057241a481581b90f62465414b85c100c601941ac80e501ce070c0c187570eb2024c38b8387049202940695161821a3fb43df9025a232511a7f5c5350306024c12480d301ae02840549025203a297a551c5332179244629a816108f242f4083907f092522fe84583e08937049415443e1835613442a3853d117e45dc55181591fd64e5c2a887bb0f7a1f1c3e0904b0e5e1fa49468911062e245446c85270c7a51bc35e86e522c202840c4849b0a0a230c12785c507c2034a488c331030e00744884feb954605648bb88bf0356151c0868feb251a50640c482f104d23fb43df9119021a44244e380a1265d195e12486569fd7412c3dd8feb1fda2d32997c6bd28812a4e07a8a92954706ac55188eca2471efc88c94569547151c0d588bf22460cc40c38aa280071efc88c879d0f761da426893850d5641a415c902b0f6217040dc806300ca0d640015177917e06ac19884d10a8e061c9978159267600745a08911088602a40869176a67705640d584d108ae15443dd87bf2096446499d891d2502245299dc159021a44240c480a914154cbe1988547030e4cbc551c01d15454cbe26884570aa21ef43ba8ab3154e4c8e1e6852707d948ae1e98459261e103c30a922aa603128420f4905a80a04c245fc8bf03562414980512389a2115c2a887bf2232448a980c4d108ae15443df911911da448e0869456920b0c5c26888bf08ae15443dd904b02b2241408681890142448c1e992ef8c7a460e21884bd0e21448e26884570aa21eec8258159120a04340c480a923061efa482c9050c7a4c3c1e9815909a2115c2a887bf0f2e1eec82581ab25de062405084310702448a977c45709a21284891d12312124c8c46152ad820e124a482c4d108ae15443dd904b251a06ac46c815909a2115c2a887bb209606ac482818901522472482c1ab123a0c5c35e84a109a2115c2a887bb026e02a420f86150e2122fe45f844308a62d8c31e930f166922fe0d584d10aa21efc88c88bf11d204340d5930111d122fe26885510f76412c97787bf22321e5c31e930f02b20f4c0d5943f0c7a24149568189014210c41c088bea55b128445fd2ad117d4c8e03683aaa61f0f4c22c91aca5df13442a887bf223206ac97788e9021a4c0688489d2a5df13442a8893502b21efc88c87bb2096043488481890152281a96fc06b01a9106e3a4904b0f521eec9c7841aa57f15043159132a55b01b42e483aa8913146c20784670a3e146c24481828e171c2c386861505e246ac0c684f70a02152c948d29108394a0622185270a961eec8258137250130fe1b98c3ea54311741e9862b0a820e2492091330c0e0db480851338aee17cc899528f8152412c09b818f261e4a1a940c3cd249702a494743d98c5e0f643e6834926bd48560509214a40b14d4902521f8a6a10cc221845316d62cf41e9920586d64dcc0b9840aa1ef110c87b51a9a2ce12f48d450f789a22acc48e845302b22c8c9b98a5f05fe0ae407290f6a3571d2482587a90f764e42881c44308a6297c8618a509717105488182b917162aec2928bdb13ad2e2e0ac928d05fe2e2c3a391192212284a8d4c62f26a5464e559928d0e8e460e88c9452a20723b417f9102a2cf0f4c22e92eea23f12f425984ad0a6a150c0b7852107aa0fd48a485d7077d440e4768927123a05642218b8aa1870f4c3e650bd820e010a243c5350906121c1b080e5216f520420550b18ba20f0a4ddc2c1057226ea851c2ad058a13443ce9119232a230c7dc88d8a12f24545a28a01021a0b048ee42698662061c00e8b4c81c709a407150918a3651ba676cced1d62074c777417d8a3a05f282bc38f0985413616380fb028d406e0fd80189f7317148d54ae5863642f2165c2cb15c938fe36793f314952a5600f858503690cee19d8e46945301841d54a0f85660afc46948fd8d7a4a82244c4110076122242ac2ed067d1ede228855086770cec71c475b8f6e1d6a429c2f527c5208e2469205220520860fb89fa9027329470b81d31c450446079811082d313440b447ff82260be40c741698eee1dfc86790f902d11fbe3a881b48d530bf435447ed85ea0bf454e47e183ee23f23d5c1d927e90cde19983371c511d0e050901c8e33304c72446e98a1a1c32373c7ab0e9a062232dc5970c1517f615c81f7147d16269b9827f22011586388863d15e913e62b5860a891703ec9db43ad8a3a06021cdc5770d2e492a19dc3391ca50966086811311b101be54d87ed154d011e037839b04b201bc023833b138e47fc4eb9281008e01bc4e392df23fe283c461433b84b201bc02382fd04960d0440585890eee044c2e4941f14a20eb40548a5e84b301bc0238149057a011c037814905fa08fc1a0880b0eee1dfc24c8113219e) (ReplayFast.packedGroup 6 0xc14c8ff515ba4dcc57e4299803a1e2c163811b00061eec3e387c1219e1cbc3f4857d0732518414c80fb0a6a2b7422b8249205248ac030909f15e90a66163811b01f62a4c04d809d07d61dac2759029171a0a623b5c86d24590e662be87c10fd21f1c397878b003a000c1cc82c7023603ec29a804314fe115c81489c900c2093c06a922b185915f63dd90cf003a000c2be94610ed50fae1f58adf00ea40a23b5cb0b229e2c422bec01d0f1603ec29a8003073213c60218a8a87330b1c08d80fb1526026c04e8add10ee0e621f5cadf10f20e66814829980e60062139c3d308590076139801d02ab055412ec2b309a2044c17c87fb206d0556268880105660be414a867d02261fec1a086ab0a7a05542a68ff50aa213dc2788ff70e8e1e743b584a50d9a0a641cc857d0b4a076c1f5415585660be41a086ab02261eec3df904b0ed21e749468ff7031e0a643668155009208fc2d3825c803b09cc00e800309a22c2c7888fb988ae1542788cb0b09a21efc3ce8fb913d11e2e0018547030e06ca399c7330f15120e292848298cb11fc23e826c94b70f4c8d1843084e7000c00e81870a8e06cc524827314ea134422b85510f8e1e0451c8a4385ea21524c6c72f18ca0532139c14f01f614d402181611492290c1398687246229f43788f110a420f4c1f883f514b63efc6fe848114cd09ce07d853500862924521814f02c229f4378827318e614841e983f114b63f6a139ca49029e134413990a9048a0d044c684a30ff542a637881610a6a3c4429083d307e242a47cd8a5b88ae110c52d50a986720c8c378870f04363caa788c4b30e7509ce37882f1265a1c3c139821b048a3c441998f2094870bf40b48a7504a2467c4e348d985da290a39cc4430e71007600184d1003a1a8c25186ab269e292488185510f76412c85a873b147100760c38547000606cc07d84d111b200748848a3921ee056417a87cf031a29f48259103221900765248a8b003a4a349b9904b15ba1eec1f048d9830e151c00181b301f614d42688043029e2364854910982260acc17c87fb0f4142a604981610a6a215c12290a914ce3fd43e3872f21ee034c221845314be4a8452850f7814202a49528a5ea153215c04981610a6a4dcc61f834d14a2297c3788453015229f417e942291b305840c38547000606cc29a84d10a7a292443b81130e622c44378834d15fa11dc7fa87bb0f620e048b3873b15ea12cc1c1852115ba0fc488f434d8a6a11e483f8bca84d301840a6401d94922bf48a58a8a8007151c0c383310356000c320801d069a09a448a43e188a61542134c34d04d206ac46c83e111da4fe449343e18df21344083937307c2242440a8453212f43e42a848d9835609a41a688d9060e06ac1628a9304be0a845c5810325c9236639888d8869b09a40d58003069a04348f985470662061c320801d154e151c19881870c82007485485470662061c00e8a0100d2425a854d0a9060e0b140839454a1531cc452b434d8a6a09a4001834d02c242a487b9108a227117461f835d240543de086873109a2151c42b8c3f14be110c87b8550a2130434398854714ce3fd487bc7bf223244240a450a984d20d34846810d04d20d3418382c504be0a8454981fb038e2e2c08192dd003201a416091dd111d428e0fd9112a11b0b140838b8aa0bf0f4c986434d821a1a9c8f9834d021a041c9b98a9b2392275a1a6c10d0d4e47cca4191231fe909a61a6854703560cc40c380030c82007448a834d035609a449e4c3f88f215041e9845d0c5630fa618c54122d92e2e12f853500860a0c143809d186109a6001930304d206ac00191a91716041c9b984d111b223b448e825921ee2424355937d25192e2e13481ab000646a446c891d04b2110c5c55025a54e06227f5c3d3277924a62a083d308ba18ac80886070c0a44ca2e0c44301524b4a1a6c003069a151c0d58331030e190400e8b55069a043426883d90f7e4464a2743d99fea154490f8b76869b09a42a381ab0662061c0018641003a04342688631062e094c968834f055a1f8c1a68aa723521344a2b8ab32232110c8d3434d89a20d340ac888714ae2c6c17f83d9276a2d0a1a6d1a9021a13441a685510886464c881434d821a1eec3df904b22324a34a234269a632000e001834d035624d2001c1ab069a000c08686a70a8e09a450f8069058247248ee8b350b822dc2001c34d00062e1a45fc3d308b248123f1c45300d6477a3acc0a9251500fe04e803e8b834dcc88080e522c90d362e0834d000606ac151944b11b1170622b84d10aa21efc88c85c1021a000c2a3910902921f8a2e0c2a3069904ae057812a869b0d3400181ab09a2115c2a887bb219e0f8649e892911d90d36001834c870f3d847bd820f1d3d0d6629a851d02de10421a6cfed0f7e44643dd810d2212412c086945724fa289a0dcc1c90475025e980809682af17341b280a58f0e1f4a04bc443250d000e1f081ab000624d426884570aa21eec09b904b0356025c46c84d10aa21efc3ce81ab1f72230a04bc1ab0de223f430a863d123a018e0549288800706ac2a3806304d222fc0018fed0f7e1e747fd810d2049020e38786150cad000e34388bf021a151c0d583e100c609a47f687bf2232442418686f10006020c156870d138e284c256933481070d345094003917e151c0d583e100c6)) (q (ReplayFast.packedGroup 6 0x4ed408d82c7102a14940508b4321f22d143198551182a10cc816408782b213442a383e10f761f0482590cf0fd24a340a482cb010e093452492810d7a0ca42b0424d947e115c35e832913ba1c442e2824f21e5052626883e10f76412c94687bf0f2e05640a48ae914924a0484e837515ea27a428d8afd0f9a1f6456e414989a20f843dd90cf010f51845884083830e151c00181b3003a13440438083052a1144293854d0f821fa40a486bd0652422c4eb8711159217141268615089a19620a4c1491592097451c414989a2149c2a687c10fd21bc4191870f265a185412b814914ea113432b4451954e2d34845825d14ad0a5626882950a4e15343e3878109fe290c5688ac905fa094422844ff89fe1cc412e8b8689ff11349a784d10a4e15343de877514fa29d417e85bb264d0a565538a4306f5020e2a384d107c20b2c3e087e9052a2ba43b58a8b0de20c8c04142958f16290c5454087830e151c00181b3003a314c043829502360b1c84e908b0a1a146c28f837515762a9c4eb8ff50f7e1f1c3cb872f0fb22a6c81487cd030601845598093259d0dd6163811b147a305214ac08709a20a548848a38852b18c4268873b064612b426084bd0d464cb41ba82570292299c52b844d048a02647fa87bf0f8e1e7439780d701a61ce403080a114be053421782ad08c21b344e385c914a1052626882b305f20a52043c4d1010e05245218aa715a22aec293844d0d4e0bf49938ff50a0613fc3dd87bd0f7e4a0495c941f0eea1e5c55980a10c6645e4553844d00de2a6c60f8fee82930dec26885270a9a1f1c3c0824507d629f42a382fd233e05221f5c2b305f20d021bdca570e622d52043cb930a6648c42708bcb17e61a7c400811b058e053460a837b075e01cc9d58c3b0d7e14cc27082c7023605348208a9324621a7c23c83eb0c4e415400c86710bd6021a400c4d124621a1c4008a3909a248c434388010a66138423c8b93217a4dc452b8a7d269e149c22682fd264e1b949224c5398a6000c4018a8a98a7000c5458003003a061c2a381b30f16290e16391508f172c443988a4887c315342938ae886eb14cc0219371106d0a667fa8aba831711ec985401d86ea062c14c801d00061e2c1f082c705ea0ca412a8f8b1ece28a619c8f2a935b043415f943286eb062c14c801d0006151c0c381b306ea3fd43dd877107c2056417a885385da0b7a228c341057a275a1f0c003003a062c0c3854703660b1c07d908b0a6a21a4960851f0306026c04e922c86eb0dd484584d108a22aec0ac93b516b20f4c31787cd20be2cac05089ad07c1114617a8aba86eb046c35e82c701f62a4c2a1853508f213845e58bf3029a0dd481a92d6869b09140694269a8c2115c84b8814831709a43c58299003a0d340c587f70f8e1e0436183d9170e290c568418b85fa13443538c2d0f76412c86792270a06062c25087030c2a507c0508c590f7e1e5c36180fb058e0f6462988530d922b241e9843108a228a494d4c53a19e316442985c3159130b67fa855108ae2dc2429c2fd219e507c62c80a10d92407454d434d84d2007414c878b069a13443fb87bb20961b0c1ec8ad102b20bd40c693b501424a945b547f79fea2dda1ecc2c701f60f6487e825f26111ede9838282869b13441a683e105fa1a9c3dd90cf283e489c62c870301421b9430a905f0d920f660b0825f21b50d3626886a705fa0d342a68ff50aa213dc27a8b2b08861bfc5ac881507a630b4912434d85fa134435387bb0f7e433ca0f879d244e316438180a10a06185482f834d07b21a1c87e86c981522aca1ecc4670c2a1b0c36586c9055a16fc3388607023603eca448e5f20510d369da8b2284d300743c5829904d22f2c1b092310d0e471c07e84e109a20d341ec87f70f6e2e1a3fbc4e101fa471c918868717960d841a687bf170e114478d443b858e314c5e543d989c203f48e392310d0e2f2c1b08b3d069b13441a68551074f114c22b8b34869b134435382fd02361eec3df904b219e1e743cb92270d96140c15682bd0316053425080611b2a27da134c78b0532007426887f707b20a643c591c724622f2c1ad801d0fee2cf42cd8535074e09a41a68b6b07a61174315840f0c0a0fae34b8576869b1efc07e853509a210ec1f585c90306054c42993b484d30e9c3df879705321e2c8e3923117960d6c00e87f7167a0dd4268816f01360fec1348b6b0a820d3454986970dee51dc92043a78f163c4400e426997960d8407e84e1023610ec1c183a7058e09a2788c0fd058e2e2a3fbcbcb06c248c434380fd09c2046c26882fd0fee0f8426886a70f761efc82590cf0f3a1e5c91386cb0a060ab40c5814d094201846ca47f789a21a9c9188687238e3c443fb86cb057a27da788c2fd0d4e14d4867941f18b21c0c0548a9b0c2a2c8c0b09112985b426c92a4aed917e247256fc44315a927265e5836b15b91dae22b8b0a89e3110c576439986b2060a14cc4d105320f8414c801d0f16000c3dd90cf09e251841cc85c3072e0b1c3618b110d7a190408d832913d2178c1548711049e08847a1439989a2000c3dd90cf09e2518414c8b110f7e1e5c2298b0b13d21724036918707560e6457a44f18f1603ec29a800309e200743c582c70006026c04e8a9310ee2a2c00c857d838e50721f5c7970f3a138488243998702459a14cc78b01f6) (ReplayFast.packedGroup 6 0x22745c484ff06c22daa20dc38308350d865c484ed17161ad4167836087b330545f980e90356058429a801d112e2d9c61f83d916c1305607481ab003a2f745f9c0e903561e645c54bdd961a110c17e8a3f94ca2f6c39c87bb238e4eb459c44ff82c214d41e9845d09fe28fa21dc43b07b128fe95f85d50c0e1db6319867086c3046c221836116ee149451f8a6486c32f2c07e91c706c2053459e8061099e0e0c3b693ac97b7110c2284b8b82c214d42478b6196c22c445bb8a7d0a4a3fd408982f90f7629948258b6b254e063a5b0c8d516c21eec7fa888f16b24a848928b2a96c3412c8679243149243dc17e8ad7831a063c281849c91ab061c53b87bb1fea299c99f88d494ef490c524844305fa1142539d12516451eb605484430f5a4eb45284a4381f6290a532c4430a9e11443dd4a43859e14d487e804304be1a6c04e81c1050528fe17890a0947b181c33d4a298c2a094c33c4a21a23a1542191c3232579270e318929c8e07412c86787010e06140c5ee493785fa1ddc3bf87fb219e43e49a4849c9247082c6954911803a24cc22b893b0cae1eec82581370eb2246c45f89071182178c03f806d120b171c67a48d58152110c3d6845109ea23463dd854e90ab44747f648538ba61b82427ce9f06963a42426c35f06b61042400c45716c11fd668380c71b511f3e5c4863b14f11f3603589f48deb0abc1a0469f8e06127c62040e981d2061c2a383310365120e39b911920961efc37a437b86c2120a183c3d3242103a607481870a8e06cc00e8307215624e2183c4d3021a061c2a381b3061a422c0b086f1215614d400e93150d3e30b43df9119060e060c07291950f9a0dec15a8a22860f00740c38547036642ac39c8093060d1ce62928b74860f061c2a381b309a630b43e3872f0f7e4464086908b02c242ac00e87cd06f6134c086845704921ce4183904701a601ac50480a1203a27d21bdc7c70e5e1efc88c84d3138a115c1bd47cd94e628743b8c0690ee11a7e0b086f1061a07f499682670a6a150c0c581070106244434f91d08f1743e484d86f5a6de13dc8e0463b89a6043418286ad07a2268427b90008ac31ab480043c78bb60f0a1bdc069060f14d409880e50c76060a074c1870a8e06cc151830680cf019c0748130860f0c1c00e837b1fea0f1c32b848f0ac2115c491465787c2115c49943c789a63fb4616848f17090dee18387bb2096433c1e3837b08ae1bd449b437b878e007429a81870a8e06cc183837b091e0b4c3e087e90f8e1cbc3df87970f76433c09b904b127a14d48a288d511a21d6426388cf07a622bc1278637119601b42e380d50cb20eac05093b08c6f093c80e930f08b248ac05082271e12024c8d243c7830e151c0d9801d0a6a0c1c1bd87bf22321eec867904b02c2043426986570c6e115c22986f514ee28841e38771856a04d237ac457228a29d231bc65709a6043400e8535030e151c0d9830706f6123c3e3872f0f7e44643dd90cf20961bd48a286370fc601ac15a813114420394021863b8126527231bc10d0f7e44640b08535078e04d431282b50142283480e89f8878f01840348a0d108627e42a083d309d24c3c1c484590c7618dc1e385d922651bd6269801d0dea01a44e346f5821a1f1c39787bf223214d4098862501ca029c0518043287a14d409a8131058603943b780430126035c124884f109a299407480e70e29195e29a83070f76110c2f58a2708a204dc82583050eb2270a312c10d0f8e1cbc3df91190f76412c482813486f71eec184837b12721f1c39787bf223204342698069026a04c415682b501ca0d3c5398043047a115c8f245eb8152110c3dd904b021a16ec27b818886f7433c82589c5228a2892183c30706f516ee269810d0f8e1cbc3df91190f76412c034890517b50c1e0c3854703660c1c0b0825f05d61bcc16282a11526094c0e381fb25f62e2c8468103003215a4350917a86f7061c2a381b3003a0dea2b0cff50aa2134c49344ff8dea189416f4451826e412c054818f031a12848fe43a5821a063a1bdc53502c2094c18483a525f60dec1ba83e0874b18cc1d282de87c315442698938874b146c22e92030c560d742f986070812164433a437b86121eec12992fb14f2433c825914517110dd62218b6685bf15041e9845d2346480a0dcc31b037209aa165c2011d690a56081818284d33dbc1d08f7884bb0bd43e3824d8f0223620a4c24507d50076001801d0a8e061c9fd4087895e0aaa041c4ad183a1fd200ec1870a8e000c0d9801d09a2020c0ac808705ea052412e824d0a4e15343dd904b0ee242d40858269058e1af419482df0e220aa47b38221145109a626885270a9a1eec825928d02b20bd43f5885514e9097617a815904ba149c85787eb170e0944720834084bb13445aa82691699052604382f502b213440a48631049a149c2a687bb20961dc494690b502161284251885309a2149c2a687bb2096063405087bf0f2e1e743de90230fd611349408a5f22f2294412e8a67074a0d8c56b834084bb48c48a08c14849b0bd40ac824d14ae0dd45008b45057a092c29287eb0681093608982b32866092c5004149810e0bd40ac84d10292149c2a690af0f761efc825879725024a3485a818d16d629f408580a10c660b1c8bc8b3d182a2ddc3ec8a26829305642688b5506f61a9ca3090af0f9e))) (q (q (ReplayFast.packedGroup 6 0x1b9c05788e511d2131c2928ff508ae0f443dd87c70f82231c82581370e5e1fa4166875911c618dc45840af8dce061c2a381b3012e14d431d836f0866115c37d8863146a2ae41e9901d261e0b3435a8ff50c2a1eec38182f1015e08dc1548125013a47aa1b7c63b09a604340c385470366025c2a887bb2096433c3b9901d261e028430a81890a061bf435187bb2096043480e80a1031e0bc40c484f708b20e2498784d309d214d431285bb00c20f041ad836f136a0b34057823709351dce04b84d30aa21eec09b904b0a6a1dcc3ac8ab28ee72abc2f589d28dcf025c45f937301ca1bec37388ec8df7115c2218aae8dcf134c08685510f761efc8258137223204c403489d30eb22732177c09715a2025c17788ec87c3237c1c0c06d11610bbe00e8535012e061c2a381b306f61fdc37389110f76490c51c810d07c21ff41e984d30f821fa43df91190f2e433c1988a9b00d61f8c09886250142028c0538ac910ca219c55d806701ce0c3c38a876f0ee60b0c177824f0b8e01fc1d5865919ae1bec1c0849f24fe10c2468c06913951ff63fb854708e6263454847f788ae114c54b43e1826e412c3ac87fd152d0dee1b981870a8e06cc1bd87bb07c2234448293291fea299c8ff87f691a30dec3dd91251fea0dcc2b0c48f16550f861bd87bb1fea0dcc0c385470366025c1f0890526522af4472863b14610f868928a9a86f70dcc0c385470366412c1bd839b02b21584086902507c1158694692ff11b50f869468159021a50640c482f10152298412982cd069d0dee4888373012e0f847f5837b1fea239455584d327990dee23381870a8e06cc1bd88ef030e151c2b081b286f7176c09b904b021a0dec9218ab5088628a4943437b89a61efc88c87bd20460dec15682cd026a01a44da437b89d2176c86986db097a1ad434383bf06f628c21f0c097030e151c0d9837307c223bc92192ff118d0f8604b81870a8e06cc1b983e108ba2344229898d80d6195e03f8cf08c6b12ac92843e18a6a18d432b8561248618d437383e125fe28ba488c48f06e5241626f84670bb60dac9b983c3077e014c78948d1953a490c46848fd859a4b22468d2ff14551b9e892855109a6237a32bc137209623bc54e9263156918d622184531521158692188c711c60b345ed82f122dd0f86086813720961ff42f589ca87370564867904b0dd62f8a1b9c01d06e6158439c839b0f764dbc32b439b803a158404b837307c22d9c825839b203a02843738acc8737007439c839b215e2e222b0c01d012e0dcc1f08b67117e15843dd8657224a3fb45994561803a025c1b983e116ce22fc825839b122249f45c4439ba0960e6c563863500fe178c48289d487c3110c1f087bb209623445664373812e14d400e88fd07a611741b993bd0e72151c9a3854d0f76412c1cd8453131a23ac31a92150c490e6e59d890724fa2a621b9c01d012e23f445f8561030e151c0d9839b06e5263690a86e782b206340c483030dcd0e6e2a084790a6a147c5f7845d058a2a4c08381830136027400c83912482519437b8683050d0dce1b9847907a611743158535186205bc205840f06b618141cd45618ac2263482587bb224a2ce24c6d28d11ae49f453d48fd812e14d400e8b6708860f843dd904b11a223ac2f589d491a302a40ac8bd303121b9e086893a8c6b2a6403588ea8ac323ac51b863b159d133e089856087b30be417e8a6886c302a42218a650aa213dc2798495031a4964a3142df893218d2074c4f70a9d025e16f80e9012e0d8400e81ab11a1025e074836105be00740d584cf07b2422c46a86150d6213b429a81610a861bc40c588fd048e115c04b93310aa23fd427b84f309321dac31ac0a90dce107204bc4570c2a1ac43dd87c70f8204dc3c087e90cb216fc04b8a5f05f20d0431c8635055a508204bc0a9179a025a47eca7516c6044c17c80a90886025c0c784f324b5235635883228ed729cc8e38b5889ff123c5b843d981d200740d5836105be133c0b0853507b22bd431e86f1186211e457e85250d6223f4524811309fd0f663b586b10de202a446a8615012e0f64279929091ab1ac495e82f107b22f6c3dd44ff8de2150c95e82f1186212c452d9203014210cc27f48d1899e1ac43a1c63d06451c2e07d804289ff4f2c2a740978152110c532854f05e21eec389904b026e185404b44cf8de2150c0b0853521162e145868a7908ae234408982f90f76412c5ed818f16ce028431e8a5a85bf0d8407481ab003a1f0c29a81610de20b7c5b38b0d088628fc17c909d14f110ee38682f10152110c3858499092a4974280931685bf18bc16f436181d206ac00e83610876133c5888b8704a213fc5218a7c89ff044c17c848f16ee131c3fd8341055e289a267cb89087713fc21d88d50f32123c53b84ed0a6a044407d82d50086024c04d809d131a490c39387bb1fea30b45b884cf08ae0944595874301a5263653a8857048a299c22b80191fea04644c687c694ef2d649888a5e91ab13b429a8b0b15ea1dac1ec87bb0f8e1f04921872f0fd2292408d86b5059e46c436e858f06360aa44f481c90c6e177a1eccff507b2471c57e443b970a115c46887bb248610ec53c48d19fea4eb45ba91c716711eb692188d089ff2f743cc8a7711aa1eec8e383d905fa299427a87ac87b31dac9d68adc86c303a40d5801d07b2) (ReplayFast.packedGroup 6 0x128e293844d0a9d107e22992de883b107c20e849f2491128633c8677084316342f0419188421bfc4088815094a426c27e81908843140c27d904303210b7e3dd90cf18b21efc353810f05f65232074c44309e61eec07482de831b063c0c684a1094614042818421227a1c1224cc52f035e15621c2c1a71fe5006e00d857b07d20dd61d0836486c3185c71a430785ea05642689007238226b482580cd221908de3db8286820b056417a818c81470bf41ba40678146019c0d58ff50709028e03a810509321ac4051836102360b3c11b84ed171a0b3c08d86b107a614d431e832928de0c1c15486ed0dde03ec0e4814d0aee01ec015803108221a6c2c686de86c31eec8258361251a028c0d58a48860f02d418344998f760d8405181ab07362c421b0c361014508de80e930f046e08e41544105814606ac3dd904b00ea025c00e8a89251a291c082825d8d7a18f4a4b4105812e0074544839b161d028e3dd904b00ea020c00e8547030e06cc0338105251a028c46b86bd25d504160338547030e06cc03a8083012e007447580a38d624baa03ac10500ea110c0518ff50ed5028e03a80a3020a110c22984570932097404b807508862aca24cc1ab012e2a0c56a8af1238e176c27890c909da412c9468a41059e4a7c2a440758b7601d42e082f50aa2126485a904b0eee23622e0c5bb04ba01d603a810503562bd22ddc097156601d62dd807505ea0eaa03ac105012e01d497891251536471c55d45bb820a06ac03a92f1070b44944e48afc80eb028c03a86b101ee1eea1b0c1ab012e2a2a03ac1050356025c03a8361070a4bc42dd8b6b02b21bac8d985508b772aac8e3912515210e1604b8105035601d41b087bb0f8e1e041c288d90a930e6c57b4385812e01d45594375a19e412c56b436186c20c0c17a8af686c32a0c17e8ab480eb04140d580a300ea4bc41ba836106060bd42478afe86eb01d497881050356028c04b8361091e2af417e8a8480eb04140d587bb2096114403a926b05ea2c4203ac7bb08a20bc43e3872f0f7e1e5c82580a90146041427681ab012e14d41ba811b0d6a0b3c15282a923621b742df8279029a09dc03080510c2617040688b8f0932024c8cd905500ea0e12279c1372096018a1c2c7ed14fd0dd635486cf1519041605180830a8e061c0d9806706ea110c229845711fe041448c43758106028c48e80670d6203dc3dd80830a6a0d8497886b105e21c3438886ed124e20941c290ec85bf153c2a884f305bd03de054904b026e114417887110c2a4a22051c01d06ea00745b383ab01ee028c0d5801d05ea2c3220dc443075711443dd83608147020c00e8938810704a40338547030e06cc04186b125d6028a1c2c69909be400a041c12901050dee888941886e705849e9436f8d521a92177c4e91019093e15c91be831310fc9be40a380ce020c0c385470366134c29a824f0146412c3dd82ef031213a43588543062e1c4438686390a36147c376836f0866115c44490ed06da4ebc204436fa5e22d64446869322010626358818885df028c82587bb049e019c04186b1030e151c0d984d303120dbc978848f16b10626054844326aa46aa051c24f00ce020c35881870a8e06cc086809705de028c0ac928d2832062417880a90e221c3437684e90d62223452f90ed059a176437040a38d62028a177c24f00ce020c358810d012e028c0ac818901520bbc1b7c45708a62c7a177c54708e6263459142c38cb6102a051c6fb01462aca127c1870a8e06cc03380a70105041635882d321a5029e35889ce814704340548189031e13dc17891ef0e221eec30a8ff08107134c0868067030e151c0d980f702b2020c05188bf203a46a4050818920961eec61640a3810603dc00e80a3014e04142218800820b412c3dd91ef24ae1ce2053c01d00ce03dc051904b0f761d1c88c808309a604340c385470366119c053854b0886222c18b93150c62094c98286ef0cee181c8a440a789a6029c39c40a382b204340c480a916cd020e07b84d3021a019c0c385470366007405191a9049e04143a3904b22321eec8f78739167201ac09880e5062e18f438787110dde020a082c3d302b20434a0c818905e2028497740a382b204342a380a303120b0c054810481472d9c26980a316710b0e0ac928d031202a48a78a5c849f115c2298b32820b11cc5908801131903de04b80af803a2b32053c36b020a4dcc26e8c7101ca03dc1c693570261028e22980a90835019e1bd80af00ce028c49e837306f602bc03380a302b2043424780a71fda1eec8258189014202a480e8b6a814f2dcc7fa87bb2096062405080a9203a2d92051d0af0dd60c0c1cd85250f760d840518aed124d028e3c58fed102a1c0430a930f16c5019e057837b05de24f400e81870a8e06cc1b9837b015e0bbc1b7848f0b76056408684d30aa21eec8258189014e028c054928d0f821fa43df91190f2e0cc404b85eb026a04c459e889b11322ddc033852501ce1c5438b876f0fbe0b0c12785c7075619642a483850bfe18822f5c06b237916ee1778b8686df115c2298b3685df0e6c3dd912512120e6c3dd91251fda2cd2057c37b06e6025c29a82ef015e23bc5658fed08ae0dbc55e85250bd62ad480e80a10b7517ae22b80a90a4a16ee2dd89d886df025c29a88bf156a17ac4ec40af830e151c0d980970a6a)) (q (ReplayFast.packedGroup 6 0x436e26e8c1c97f329ac1408bf8a1a3136c60e50cda71a2752864c159021a50da85ec067106542e641290a980d62212850c00b002e00540089320a13f0894386509d89ca275284dc46b1771426627290baa12f05648f8508d86b60d7c29a8408a0df1ac4040418b8a7e14bc0b0818aa0d71ad4a00490585da241282fc4e1091912462708490a0871ad42a281232801152e2f5854aa08314b42aa4f09821a3c2281ac5ed21fd40a627286d8a04b14d40c0501d817a36fa808c50b086131e605e8c78a01309f436c50078dd6489c8689392a0070b4c1aa4315895e0c541c24aaf821e2aba4dac9b50ef52abe03584d705622abc09a469f84a20bec34f917ea0030ae408786ab05f650a4a514419870610f430b8419247d3fde0e88f0a9fe314841f892449fdf14cc61cc0fd246213840d1815b24d230e2248c10109213f6e2738498953b0bec92182b122fd0e6e1cd91ba831b11140c6469fa19e04dc30b84450d3d063617e818c883b045c54e418d8c2e1074054818c8d1314bc81944fd8d161a2490e44a5858a44d20c4c189094a13f49664f6789ae49e278dc38315193c4e19594429e2302a421f8383021a49dc40641b18a5a06c2784c4d700d649b2768c6ab0ffe044c0c444f1a0d613c2702ce2103d63812753c6b30b9e1b82747ce8f1e123b440e78e989d1f3a3c74581d71cfd3a3e0e881e31d8d3a1e9d2826d051600240e04e858b1e38d21bac02106e928f62eb8a3c9cbf004400b81272801390676981e71d8538d635887f125d21c321bcc6b113a64efa01dc03b06f137ee087880c9b2b043c3b84c3f8a6230fa693c25326b931662c786a10ada178231cc15b20e218e4019817e98a711348234c41a236219a61dc58d0cba182a616c59124f50a7e261829f2371307e01b907f248903ae2c180ea982b138487d4c1383c2169c1d080210b061c143e2860127890d9e013836681df0da4013848101dd04ee027813b00ed2e760ea85a700924f1a3c7c5a700922a5a391c0d9173901c63c7872300e12fce2408e628b7716ec3e94be38b4e2a5a5eec27b02f52f6e335860e97a719b430747338ae21842077c73301dd2f361cb807891d3120401388e88fcb120401387e48deb092c37a4b8d821a136415f85c308aa01ac8e7880c936b1aaca4647a9a0a21242127c10f049d1d260d689b4883b1d3440b87490f5202a430b841c9717138c22f931323592dde274925296e7125c09a4b61807a4e0a5acd20d09852c7e27686b113a61b6257fc1a3022e02dc8174af785ce48f2578d189025d2bb69af918295af092c06a4acb89da0b540a64ac78d3a450a55ec06b25a92ae608b8a9d044647b24c6c1a31319202e08682bf10152abe88c94a08e5b1cb43bf43758afe0dd2555caab1cfe07846764aab837607b46764a9d834640ba54bc1c32786172a546c2fd021a1322542c01d03ed2a0e4e9867094b7150429a8a5a8e270cb405b87130a36147c21884bf034129fe82785ef210a07fa0cdc15b0335279612282410492279253bcd170176326a08cc119201d29ce1ee852089f3158c27c43958762014c1ca4a6987fe183a533c4d710cd299618e90cc94c33d8475481d11dc1297603484cd20125062521c00904d929067d586c71f41198e33189d2947f14b48ba4a35861606941a84a2f862a5132514c1ab06a11c560818714808f06b402349d988c6485a488c6eb1221275629781a70ab1274e85286ed2539273604b92e693930cb48f649b589ce15724c6c11701f60b548714937803a011a3f5c777126e1fac8678497248d24f618e91ec924f048c1c2492386420baa400c3271001246618a91ec8267043c15c813292230ac407c49058d4e0afc85c490188ba4044920862b11ff181c2bb47198d36163436d43378e32304c19b8e3c91df0c240ff47f18d621c421b3c58706cd1d76872875d12010df62c8837c8d230b9c840436789020d9c3f886908d1b12041b387f10d1923a633e80d920dd239602e81cd00b6130a471c20f1c65236ea0381b491b32b6421f8aee918f0034003807a917f38e46ce80bd1a4522c6006800700ed226e2408ec0913300940148dfa877b517c02691ed017105160a283bd00fd222e00381c09113147c0d0486785624d02432c5910bc1203626b913a871b13ac1c6801900e60f02400c123016e1e560ad81a089e702a42798794836306c49e047f3864e47b2347c6ad28e503ae06c84810cfa03ac3f9868e8fcb19f43f247fd83a6079476647f78f6e4a1423a47e999c20e847ca47c1802a002c04f47b789d2139423a477380521e1c30083648edf192c3288fe48ed7134484c4759889a026425185eba742034a27dc4fb0bd51d1e192816724be405426091f88e731ce47a186491e751ce6326864b1f9d1c5e95982a48e2b05cc89647058afe1f14381c3650f0e1d5a37dc14100ed16ee2c587ee8a9316ec2a446ef8bee07fa373c54502b6062a365c6a921a23162354c4d10aa11a9609b90cf08391a4e26c82bf0d9518e60ad907124ea066231bc4e50c4b14bc2aa462189da1b722ffce851d36076c73d45eb9c0e38240f88e128b83056c0ce45bb8b76170410082031ad917062dd8d4d041a3a1a2ddc20f042208146a145498a9216ec69382131d0d16ee10489228a933a3c69982071d4d13ee27d81e703c6390a27dce3103d6389a278c5b92589) (q (ReplayFast.packedGroup 6 0x207e2938c52903b005496d481b8d6240a240cc5e91875203604890888ee3300400144898a1a1222347c1130d1d1dae26991948e7b1afc57247138a564452367c2fd0d9d1b9e12887a7068213dc3bf90f9266107260e482a88d3f14d4299906c8d1b3a6c0f08e7a807f14c401f45ffa58e3d32265c4cb0bfe3a2c0ed8eb08bff07540e78f3489973bbc76381e71cfd13162c3868c894b1294262900d03e207bc65d44c5894a32dc76181f31da5129625284c503b2076c66844c5894a33040f08f0a894b075c0ef81dd1991078e0f184a50bfe075c0ef8e8c83c7131472081e303d63b22262ce7b1cf207c474044a5839e07547fb418d99aa074c74f418b896a148206acffd0982441a03ec63d0e25011e196863d016e2bb2001c047031a061c06a888d002a004403e80b91122000c0548d9c80fb438c265818d01aa151c0fb818d030e035436190e303161bc42ba856f035e14bc25286c10a7e397c27184c522b60394446807d103e21ec349c43f24f101f636181af266601f2023c8770d2622440c680d5008e438c0c586f1031a035444e918b10491a4e43b818d126e0352188c4e309310636872818d10d10b7e23d8bee831b0634448883305be12bc4ea41a99fd206a47e242df9066069c8878832831b20cc0c6891901aa439416f83111036217486f93851089153e355810f0f610c460d28310891b43ec140848c86230c2c9b290bf05be004400580790a8e0354361888d0ade15a41888253043e1784420887f08e6110c0e08cec8623002c00880790d8615bc2b481cd0bc221040e087c885bf0b7c343835b21fa223422190e30622209418580d509a20d6c2a887bf0f3a44642a7884b20d240ac0d28ff30b7e4bb22a7c3110a4a215c823884085bf436c412888f01aa437c7fa87bf0f3a3fec42b418da1ca20cc434887705be063406a888d113a1a9c1ad8bcb09a2110c2a887bf0f3a2094299835b0d261a1c95642df81aa22342a78877111e1494353800b0ad2004419091ed104a110c15f82df0ed645c403b8841038208ac10c8cb48a9f063444e431d863a439a16fc4d10a9a215c16f882486c30b1ca0e41a98902380a0c6d053031a1304930418d864a221c0b381a1014221dc122875881ef097c162823681ab03540d4883281ab035407b8361031a1b9c43c436186c214bc0c68361112e13942aa84330d3e223406a80a9002206a400a80b906c2225c1ad854f2132426c436886f1b851a7e06a889706c206a4446835b002a004453580e513d6207405c80a90a9e426c7b3886c8a9f1be444685730ade21d431f86171b95063644b90b306c103de06a889706c24394859885a81ab0d8444b90e5111a153c0c6869f10d603548a7886281ab14fc5c7881b0d6a02a4222825101ee1c9c06a806910711a7e0c686e71139063644b83610a9e22340c688930a7e2e3c84d9099104a221c78d8884831b0634446454f912e0d84872888d0016005c00a80110a9e211434f88510dce063442c46e78f86225a34fc69f1006216234fd0991092426c4238383151a27ac40c454fa1ca21a444b87c306c2225c446889d0a9e132c1b0454f904a0ac41d58f111126426c44241a98352224484e889687570ac434f4361912206a61b0889721ca223400a8011035202e42a783ab0c2a223407488328757110c419886911aa227439e86e710ee0bf41d546e784a61b9a39ec44305e20eaa37ec7c70e5e03422a7c54708e2004400a80b9111a20fc2b485730c12110c6048dc48353225c1b0854f110e438c0d488250a4e299442b8c531081153e43b889706c21bf4871888d0886227444385270a9e1f1c3c08a6510ae0bec37a88408dfb440c87146e7847615bc00892fd03990d8687183610dce025c35688328dcf1ab4446883f0022005435680b91b391ab67fc90e286c3209444b835b0dce0d840838b9686c30d84871888d0dfa2994446838321c60d8429c912520a6134c39e88570f7e44643dd810f101a1ab4158847710e11ab608782b10f621ab443c473d85a628d237ec4d3088621f497887bf22322994423810f0ee220ea373c89721c60d842748bb920861cf4269888d088614d482986e7034a1b942a887bb219e1bf453a8895219621d237ec8570dfa227239ec361177214d437390e30ad215cc3058e531ce6082417293951c710d86008801501722234005836100f21cf441580a92152323a415d47f10551cf6005801100f2438c829888d0886151c04b81b3105601ac97c8835111a15cc2b7863f08e620c430b8cee86c3438c1b0873d20a642f239ec5731772004400a80b9111a002c2b488330152182c6cd8d97041e07046c943618ae6438c829856f177218fc274853502c2004400a84d30a8e22340058017066206cc0bf902501ca024c1b0873d10ce04c4085810d264a2e4c835473d88861cf439580d1107f02a48504361866213a41ad835d00c201a41e083c52822210c41f824706c11bf630b86ad0df92ee62338bb8972f14c45cb51038d624982829c6f10a860d7c23d816125952b5e0348ad694bb043452e487f90fe170c2e4883e90ff21fc2e2883a80fb06bc297835b001600447318e5520a639c403e8ca507422212517c1a5145d0c5618a89d4a2030bb41a150fd89ba4cda87bc2b305e61e8284bc2f3212d43ce0918794a1cb0b6c871c573002a07fa50ac1071429) (ReplayFast.packedGroup 6 0xb047b090d706020b144af40a7a20e029c17f4e5580fe33840f788bd121f01ac4f9490380da240a17fd105220e395488d890f21da4c6417f8ec314d90bfe0fb82fea237253412982411e4138fe1978e3f1f1544564c1832f12b243847c5511391e607dc47c50ed954207dc560490fa1da243a888ca8516962a848fa890ea21f3e2c1878a6c85ff0bfc52a510988e22cfc2228f9a962b11d458a84551f350bfe17f82b921ad41ae035906aa20f441c2824aeb80fe031c670450584aa279479043cd879a1412554c60f1f4d2a065408aeb05ea2aa2540c2fd06062a02883d0fd220b06bc72950fd8c1e3e9c5bd8601169143ee0d98e52a1db07dc49647a58af62f8a3a2c565210d1bde2fb86f68a0b14f428287450f4a492a873c3d5209e23bc76450e58406382a7fdce511ff6382a399cd591d2a08447ad454fa6b20e0c2a7873683b3076474146bf8ace1cca0e4c6bf0391436e585860115d1435e7b090c9a40e3e2a85fc305099d42f6035806913b53c265628ffd136b043c15f89b506791d6e35582b30d9918762d481c30eb6187272fc5c9165903ae01380ea83f3001c0fc47e78c2e397a32cc2b31c8110f61f48fa6883310f42e1841883f30f5c0fc44198c2e19643f38137219e10626c1c10f13692316035806d11890e060358380898b009c26243db9a8e0f6a480c6b51b05235e19888d68f670d743d946858de61a1240ec00d103900fe270803e8c7318a4311862f000615da2ddc1a50c7114ee1e98900832314ec0c84025804a16ea541cd47150506f609481bc8a9f13642a74cfd887243225cec581173931e621f8f0894ef33f453b80c118f142a620b885a992702f46494aab84ca058a35ecaab19e101f635e807c9b833cac05e8dc099f3185c67c50578a821afc82b47b38ad215d43d950a392720ac453c509d84a20e6a84dc35d06be39fa849c24b073505462f981510aed3716961816b1b89410e0348c9c8dcf0ac417c86e69df7410c77d5079865e0dbc7c5403f81fe00fa83bc2f914f9311e623906d9d0a0c8a6b5c2fb1ad50cfe3c0833ea0d701fc67043ef80d20fba834c069057604d243fc16710fd414e317929c900f1acc88b85f3100d412635a82c90dbd411e2158002a0870ac415d89c0a07717b430550298c663fa24b1c2fb05fa258a1cdc2fd0735403688b93ce9ffb0bec17b8a328f6725841af87b300053fee1088d1a955b176c2748aac9fef0ac415788c486db1034207836d24993fa622d92029f8b1b7483c86e09f7f14b422d91da833f460471c4165865a067c08e800302c9067e196807d016e13040cf4f679ece441a444c7110e1e13044444f67864a130491d4f0b87e20ff42904efb91a60abc45e4e858c7a000c876474ba2164a72396c2f902261d2a310c54323622e3c1948e850c411ae617d8aae86870aec03483430e5a033a152c6b905490ea61d4925924d53bbe2258cf09da740ec2384ec98a3614741754ec385fe48ba720c4d11c81188616786b50c413ac6286851b08153a6e0638e2691ff181447f4e818b26167436f4e7f8862000a730c3d30c7a4a0c1914a3d88ce28f272fc4410d4939560d58e529c833ee486b903699cf03246734e058a5e069c2ad4dcb8346394a6c1c11b059e31aa592c31b05922a4c59290a328a935ae86582b1212522ee45d88b49a6318045004cb7996e35ac75282131a6135ae10782111ad532de6c18eb7041a3e722dcc1d5196d13c627885b90d81253e0fb894e9b8b14b46184dc3835e4cca6cdd1d31959365e0ea8ece9b27338475481ed1f41351e1ae835f0852000a6a0cd471b2635041048d609b27084c1038f0c9a8f3c0c6ac820b1eb53436132907699df18b42e8867899db02244774ce9821a47724b0c633000625820b2d2a902c933461208c9a99831ad48c282a88bc316bc2f04cbb8dde148265ac12d113d323e11e80cd01821fd2629ce6f1cc20e747334c3b8ac648da600cc011c0a386a600cc011c8607447094c0183aa077c7044bef80d625122f5c4570bd63fb21b9c283273605fc00783729773115c22689fc8e1b1ac43864b978a5e156a45dc8b706c622ea5c9c2d100fd2c9612f81c705411a16133868495db0bec9a146fd8dfa4bc246bc9b720920aec15788d695cb13a435891d8952f048c19392aa90630c9441849b7936e22cc82488c0936f2a5c4db82b913cd2a5e1589049138929ae59280a9132128362988c309293137c2614925888239b2490c9251242131c266892c9233169c2c08a96911b223465c48e989a2131c5ba4895801201ea446c88d1db90b0e161860e911b07b473e487f86424aaa43ec5ef0c2121ee4de8a0d060a252243ccc6118d21b1c61a487184163112437c1db27b91bee01786fa90db02942e6486b872e01fa382c3a10e0921a628c85090305218e0e9885a90bb14d4207485b8b524fac42cc75b0c3d215e2298457162d214623c91f690973bec7f181e119f5028e05187ba909314d40fc4847889e115c58a4709897a1c242144845908a35f47df83e71f8521164228fd507ca362a422c3e307d23602421c79d2232468241fc44b19d120ee56e836315f9096e3ab876104b50b8e17282e2907334346a348338a5e3952418c16725b120ae05087948fd70bf43f5470580421c123b9c58b0ee51f8e26b87e28267136409945878b0e23a2349c4d70d25)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c841a183271e410d0e0b0852f13d601fc6708343238a00cc01b817f0e263e540d788bb048a42f21a1c1e503de07cc1a1433d900627ac297913f00fe33840b08c4d18a208f4129833d0cda19ac2f688091f3618dc7028fa106ee0e8c7ca83a92772364a1d4c8bb13ea25144fc880b13b50cf64f5852f227e01fc67081611f4e0cf41d483cb842a3b821d4c1d303c207741a1cea91f423d8462b93d4867b338432082150432086c7708dbf1f52179c9f5885b0eae105c3a88f9b0cde3e846098f9520a22a54754432793d60c9a196d1050a090c9e5758d7286073e546708ee118263e82180c2051e410b3624288a4832b065404082cd127a45c486f833d043220ba166d0fd032a02041908a2f23da0cf41908f8b10062e0c17d8a6e832b02040ca90fc809716ac02581c2832b05846288803059a43ec193819506363e2c18082cf09da46c45c78ea70baa09aa0cac1951e420b3419390fb060613b416a8f611d4e0cb489489e2865b075c0f78ee127b23382181c24506050b3640181951e420c246938f8b064e0a8c0d5832d059a176c7d083431b7e0f2c18288d3075227021e5c93114360ea603481e719c23aa4017945e868702a40628f9b08c22d7c1828a58865b133c18288a8864f0654790824112990656401825321f6269410b8f8b032a2404180c30305fa22a217fc62f11a90656a428b07060a291207cc32d0c622222053c4810eb902060538195014e03e404082ff064e3e2c8f68a2f0246056c0d0833d060202841a18f210496286c17b89d0868708f41d482f715420d0c4e843a99696286c1a1c09906850c0647382f712610bfe04080a701f20f2c1d48f21048a0ea47908a2f160e2a1c522830107de3e2c17f8dbe87df030472981a5160e2a1c52288f7236a204488c902b1606123c57c84cd1b2a278a1e5cdcb014d0ea612983cb04463e2c8f683a906790f2e1298dbf083a0cf41d4872d1df63e2c7b0821d1dc20f2c166c2cd00fe3384034890e87971b0c32083970bb63e845ce8ea920a209f413d826f067f3e547d58df51e9e19f4262433d95c6278c47b8069013233846b983199162453217fc1971ca5020607c914f014e03e4040906f1392130418c872d20de23dc5228b030572153a166c07f117a240c670424d8fd23e82112cf95087a35ca07cc0a701f206560d38e5281f30b34053824d008e06545808abf16fa0bdc7c58327157e2df43758b0114ea0bfc07c4195832a3e6c19e880104490cf619f8b14844b011c12681951f360cf41d48f8b203208941288f20867f1124423433d889e2b8a0cac047049a313423a8801160a0cf43db8e5307523e2c0ca91d515861a8c5c186eb0dfe0cfc40b43a99ffa0fbc562433d849a011c58280b7083a200419e83a907950fbe1798a7087972b04536891117010ea619e8a0f07523c2451943a9a2ae2e0a19ec8e7125a24c4507915685ff0acc1588b79131a24aa166c4711f360b345a3843916b50b362388f9b089e4422126c1a51ca5063e0e98ee0814f441c053824d0a5e27ac89f818f059a0bfc19e863708c601fc67083a900d601a41f789ed13de127c4e543a980fe33841e588c500da0e0445c83a9116d0f2e48588df212622d219ec24d031e0b3417f852f227e27ac1e585fd067a41ac59d8b1915322c8424fc791093e2a3219ec4631f361aec2258a81067a2a9235dd13f15321fb419ec159067917f608681f7057e203c5aa43cb8a5e44fc4f5883d02b20bd419e84850796246c48983a912750f2e0fb8b5507962432242c7e1120d0cf689f84630c663e6c2aa84ab085e028435d80cd019633849ad8d7285ff14bc89f89eb00fe23f467088f100da22ca166c52f227e27ac03f8ce104b30964452806d113d063e8a7818e84b301a45f7418f831e41e471f9114831f0934297913f13d6154c3188003059a13943f882f105fe12144e9929f055a0cf43bb904b04b242d4364818e890b0bfc31887f105e2154c47e88f111e6232424288f485ff18c43f882f109ca154c17f80030c6222ac4e9929f055a0cf43bd9119131e37ec4b242ff91fa228a166c24d0aa614bc89f89eb05fe0b342fe883d119a2a6451b8ab105623c42466c1f7145a0be44da483d91d607dc47045fd8bfa465c85190948bfb24e417a815903ee524c46642cda22620f42fe8a8915ce2b6c1668af291fb01fc85e8ce0907b20f40fb8ad31e222b8241ecadb1e222bca17fcc4f189627ac297913f0aa60bfc396c8d70a9f0b647b042ff914625fc4ac89790a9e25d2126c24d05fe1cb49e48f8b160a085c417c2451e411cb639690fb0d624c1410b8f21049620f439f472da1f621cc39f42ffa1f625f44c9872d05fe46c42ed894d1312092c2258f210cde3e6a396c82f0e7d0936396824d21da0c0c454839b049620864108a1691532d2c0fb8b80849b1cb44be89a7134625b417b9229049a205a396c9a521da05648a78303099e091439644cf94aa07dc536430395c607dc58142ffa0f238fc4be42cd870633f2053c0a7220e0bfc16682531ca606ac47e8f21216651b486b90c91caa434c2ed86a31f4207c44e888bd0f22286a166d0b312da269c1299003035622a41668f61069e0c3c4af82b512990b3616690c90602257a17fd105014e0bfc87681591ca606ac8888b8106061bac267910e85ff029c4b689a71346394c0d588a9129a) (ReplayFast.packedGroup 6 0x2162d4885927e902060bb816f0a4100962f986ee804708446b9401b804a086c00d83df1f52020401193a319c206d47d080851dc207840dc8d730e0a3e541fc83a88373168c67083df07fe10147cd8f950fd219242bf886d06e90216012808100464e8c67094251ae602ec10f4023804a0cf475481b51f42021477081d50b0202047d4801b27d61d5c3c381b91ae6008c46d41b98b020f7c1ff84051f363e54014843c836f162c01481d3008a0e7c38193de836b0094040866b0bde43fa052ca0708ae2812040cfa9004a006c0408fa70bce0f7c0529417282a08548288fa10af216747708f950b4608647d581b706ae36fc02481b503be3d8413d826f037237d20dac6430bce4f7c1b28756814b3e9c2f38ea90b0a08446b98219042a36fc77080a51f42190c0ea81b5044e3e52052cea9042235cc10a8ee10b5208646df85850bce0f7c16b8a61014a3e6c3228369882e187c3ef83658f72180a16bc5850bce089c7ca81b507f619147cd42278052236a040cfa905ae33847d385e7004a006c1ef82151dc20d947d0857b0c86078404081b51ae6089c1da4365804a315c24242d799c23aa404282d71dc106d61fd8219036a3e6a16bcfa903a63e9c00f8585044e236c6df422784320092040cce101023e520dccf4f06d219f43c240a58cde0eeca2e941105ae01fa042c215004b009404293a3014900062d385cd0fa21f4c3aa8787038600041b240a5814a089c7cd80851e42006c75481b91f4219549d4822d046610147708dbf1f2a0c9e1ce8b9c8373021440c80a5844e3e6c04280250036351c9d18fa91e420f7c6268c511d524ea42028f950052162c0dc8fa103ce0e741b280a527dd06e620383f720fa0b8c2f78089005610142c681b9047601340b5908122661bcc2d890ff0a760ef20dcc58d00a2502c115802b20fa05ac0dc4227804a089c9d18084844f021400d83ff275102167908fa7010a0c9c7cd8f21044e08cc0628dbe844f089c193867b1f363c847d38fa10ca2127c0128fa91a8e179c04483771dc2076c8548dbf009a0ee411786fb06a627921dccf61005e013411780191f160a445498a7486ef351c0178051003207042b18a9303990c9e7d382271e42127c012801b010a3e9c7d0857b1e42194401783df189a31441fe83fb1f2a0c9c044822d046617d47708dbf046207fc0ed886f0f1e05843ab8ff10f0e1bcc174837704fa09ec7d583691be90dde7c58ee11e9e0a4c7b082a1148229d42ce8960864f3e9c7d08f210ca219cc1938ee103b6287a193c02f1e42014403b89e5035644da113c49f282e00967908ce1004a089c00d83ff018e35ca012cf211f4e0094042c20b1ae500967d3802519c23c841138ce100360fec0428fa9046603046df40859f2a160c670801b07be315c7d081f301031fa41ba80a5064d0096670801b093e4ea479083ff044d006e040801b004a5164a128084836b42a46df40859d520ee47d085811b2606d47cd8ce1010a31346288377078600dc2cb869f080249121bbc3a30a8e0cb41bb88470cc23e547d485a30b9a1f4c3c3844d06e90ee65ed8084836b2f4c042c1b5006a3c8404f8085076336fc0608ce0836b338479081b5044f03347cd41b599c23c8475481e5003e151c1d88fa10b02089c1cb81b50b0207943a987b501824fbc6df84271f51089e754858119c23c840f284750cbe3ea41bb87e927de1f443aa80c1044e36fa1d8c58d0cd21832012c01b28b2009214fc13b00f60ec41dc829e893f3e9c79082051d510cb62268856804b006ca22802486032a4c00c40259f4e006c0408ea9004a0c02113c7ab04563b82012cea919c200940e983ca804b3e9c754821b1f5216146708547044e0e5c1968f9b106e00cc01b8df51f2a127c7d08025064d127e41b80371f2a0e5c10d8fa90cde11c420a85e7043208546df8ee110c64fac3b98756865b08640618dbe844f3e9c2c28547065a3e6c41b8475006600dc6fa8f95004a089a196c32d1f2a0d0e01b8836865b0d0c7d383e313d90c9e32193ec844f190433786671f423ea41d093ec8037006c7ca82270b2e127ca0a84cc844f3e9c00d8f951ae64144196401b9ae6133400d84c51e41006e266849f00364e8c7d3401b899a127c00d8d73064e089c7cd83bb07723e84a0a859d291e08547d58b451dc212046fa827b1ec21b6c0ef8a4113fd133626693a8884f197c21344cd9ae60cb47d382191b7e02fc5e98f9a893f35cc24f8f2127521316105907b1f4d127e67084859ae608641dac0bb1b7d087e10f8dbe80370ed483d801a88931c2c39a443d873a0d9200dc01b27510fbe2d690ac876b35cc00d8f2104163e9a00dcd73076a006c3368f9b044f02fc19e401b876a006c6b980810a8e3e9c1138f9b0cce11b4196802f00fe01ec029804d0862142c28e8181027a060a1f3c141027e05ea113c4331f4e0f9c33880bf044e36fa1f3c211282e3aa21dac0810a8e11d47cd8aa91ae602041f38856803735cc1da801b1f4e338433683a88037190467080c91f3619bc3338fa91f4233841f785e70af60fa400d878d0fba180a1dacce11ae60ed404043ef9f2a08448308ea8876b151c23a83a981923e6a1bbc59724f50d0e1d1839f1f4230b47ca433d843236fa196c2111d510c9e1f383e91f360ed47ca41958da22392040c1950a5e0204196913f067a)) (q (ReplayFast.packedGroup 6 0x18cc6a349bb87fe41024dac11101f614d440e92b10e1526a634d8e81051526966208ff482cb00cc0b2411d823a239c2e049a38516505c8244993892a42ba352c44309a61a9488640d5834e0c9406a464b847a192c326414383be050a47bcef703a633ca39cc6430c8a3f3a32ac7391e963f8432a8fd88ca7194c79a8f3d0c8a3cfa329c6530c9e19247a2465391ee3cda326cbeb0c9a194c7ee464b8c9619547e8443591fa10d24c4c977003a2b9a4c2cc8d1a6e07b46c24983930633fc1098da09307083c1068d0892ff25fc107820d1a4125fe68a82131c2925f626884410fce44324bccf2f1bba12047a048e392f2080447149799c0e082470a497584263d222f5c2490bd525b668b8d1b0402345207fc4e101fd257e7ea82131f351236828848c92b3086c10c909a81ff03fc4d445ed8a6230521d6c50b075913d627a90be865b0cb42f64657825201a432b45ed8bda2cb42258b468937071c24d488d889a114c4c240c79b5a223406080c71a15253676b8cbf03d23a0a4a4c01d12c924ee98792648f9f1f3c4d7493198e631742408bc691530a2c06e828490a71acc274885290b74f8411d47fd83a232ca3a0ceb91ef207a467a473783be3862264c8a9134d1256293852516891146086843908a2132439b8495026907ce26980690e823fb20f2c9a503ee2d220ecc85b03ca32640f98e12839f073c49887fd03b121b6436893a927333ec6758481192d073e4988cb3039e32fa498cccd0ffa3a420c4c0a9031124b64d28b4903ee2dfa410c82112991dae890876a83cb216c0f381e5194524ae738834b1e851f3e3e789389237040427087a98d3a0a2c3d48286923326ec4ff47a984ea1ea248bc8950299244e1058f16922317a431f4895801e2252487cab321862a6a0dcc5690371243612992fa9207171415b8f78920317542d048fd88a62b7a47bc6431e710a9623c8a0c84c7098c15248a5889a229247ac443141523ce6c28d630d8e363242bca411ec1035642b80d491e310e41a644cf87ae439a1e4c035099d0d761ae83c881e70b1c07947cb85761f2a403c4b3100d0dce8ad837286db21341b648eb8d664662473c0b700064aa2470c7350a911fae17e87ea919b484c8da4717a09e1bdc29045b7926e2b3a130c983003a2c3a079c11b01e6098438b42398b6e19e2111c223047219d23f5c7770fd6412c86784f709ea2f7a464cddf1e6212047a348bb8d6241b434a8c46915b1204716432b865647b2452c5270132152a3f0c32b21e5075e0f881d71c410ed604483b4853f0a7c85e87e08d8b1b1456e48a39df2074c67b46c58d8a23ea393cc5d18da0fa45d8434d815211443938099069922366498c8c8a7b14bc89f44d59b9e2fcc73b41898706135429e81130d560624919488989aa02a476846cf9e2243bc63c436f86de1b3a43acfb319ce35e2362cb0d15ea260429cc383087e14e426c810d01523c4463c92330d8a06221ded3e90779203e407893890df18f4848842890db22b40fb89168f9704a43e582b5148d216e64d8e3103da381a42cce2b1a3a031c64f4847993a3a6c68c46cf8d9e2fec525430593020c1452446cf8d9e211a42bc23326c921260508e60908f43844ac483d8576410a417c44508a1206617d82fd12c9205e8978a74902326ac0fb8b4c901f24540fb88aa9013326c71683a11c611fb68978a38819703140658c748fd3032468047e180da23c23efc7cb136d1f7688988a2870b14bc0d38385095e155a3e9c52f034e48242ab47cd9676112c5a947b995b6112c57347b780d201b448347ab8f9a23023c8c8c513f110de2b184368f1b0a5442444478e32445c8694435886a2b8a21bc56b0c2110d621a8447086e2b523c3c4ab097a4eba3c2c07f23ae13a43b9c053077d1d4e29a90b686bb0d741af90468ea3086484d821727151cb602489188847108c406420397ce301c1018ba28b5f16bc0bd47139a1e359c2408d7086cb0d946618d4301923c5a384c4290e120e3c971443595b210d45774707889a27722d7c18302b606ca0f7c1ef1e323c0c0fa8cc288eb0e5c23a4145809e403a09dc145027616ba381c06d15b91beea0a94170daf167436d46d18d62427c94e45f18a1a499a0d0c117034116d62f885b50e0e18fa364c4111da51aee8af9378876b086c10b92d1076906e62ba835f1d0a06e22f6c455108d14ee29d85ed1eb20744752461f93da01ac45b460d8c1a3e3c1d18cd88c1b0e741cf8cda8bfb112c22689f28bdb14ec0ef81d51d2916ae2d5888c842336ec68282111b3d172e1088d648b5716ac0ea81e1195916ae7528cdb03a63b722a7c479129114ee76e8e7d03d63b3a282cf971d4608446b4443d87422e720a1c5a70b9504e60a1813909850d9621e8364899f315c0e082d325e5133680486e0898b15145ac449fa41a40ba242d20d03410f760bb83dd010110f606680c71ad1109e9cc81730e251006174868304d90ef609282a687773fa42558fca817300d401e841080b302e41808058877340541dac6ef0e1d0ea6122887486ef06bc0bd43659906032c678435793d60c4403f433d8bce42a2180c0550171065e0cb81b285af312461e848117890a7e85e88b2838f071c18041ef853e336c0f78f58853f07cc0f88cce832b16cc36b8194844f08147ce421f80a200ac14f41b986ba39fa0dac2e31975) (ReplayFast.packedGroup 6 0x323c3fa80bb1a91194e0ff864d82ce1212325c6530c96194432647b39b7e3e6c05f8d728f5341640e0878b8b2619d234cc66b0db5055e2bf839d0b46055a2e1c15b0b864092167c35b059e005a185c535034a41c418585c289bf137c5bd915d1269137e5b88533126a2b1c8e18c39170a00744d543a989be1ea2167c3210e290a965bd82a5062a26aa152cb7b035e14bc8598187054a155c25584e3059e2e144088b350a722d8c8be823320610b3e5bd82a50e9224d2152cb7b054a07dc167893503622d32167cb7b054a07dc1678b4d08ca2cd2167cb7b054a14e408682cf08b62d9435391c9140d0b3e08681f7030e2d3c35391c90f150a968598b848233239c24f40ff89da0b3c08d814d21ba1ac42a184790a6648c407f83a902321a6403a87b320ae1f641524a0da4360a2a4fec245220127968458a7487370bb41cd49d99db2335c7c18f8518263e1a03cc16102ba01e248cc03302e2420492248b7923222da4e9c25f050925fe1248a1c926722f44e082b9142d0ad615b82b51265232668b82091a411ede3db87aa907325fc41c8207041235ec6c484811a2120e64648213107126d6140859d136927461098fb0936b50540a349a19162027a070c0e105ce4e6a4bfcddb0e26082c6f98f9109023e924acc17928e1253e7cb8ea3040a3c5a471c8e31ca2382c1028e28929b17d42bb4003800626d224dc003093504ae001812a815b000c05643bd80060ef2223c003088d1c260018708838f000c0e3492980064e2a012c0030049131600184c4893f000c24f4485800612123a5c0030e9523fe001900c82a3000c0a8489d8006430244bc0031b89201e00188069127000c47f489180062c92447c003222d221e0018a96910b000c955487f800621fa1e7c003079d21de0018e3486f3000c1bc487380064832430c003163d198e001866290bf000c80d438d80060e32426c0031251210e00192a09083000c899483580064afa416c003187d1c560018714824b000c092416b800605aa413c00323cd209600192a28e7f000c39f4823800643aa078c00301e10426001810884d7000c1354815800642923fec00322911f66001910a8f83000c82a47b38006409a2f9c0030be515de00185768033000c00c478b929e27f21b1cf3d06c63c320f4c20f03d2334c0e88cbc83d307a40e98ed48b8f171c0f58d968b8f39f40ef8e948aa31e2c2e385c5165d14162a885048f2f3f2477881df1ee11e2e72f8b788aa3154410782131a5d1d063a0878b03d607b466a478ba3223a7a3b8c5910269089e3b88ea5044e3c623b8c7710402083c79e47719d6e082474647019e7a3c641098d4a884310dc2104609841e084c69445e9843615222eec4b3097242022e1c09b013a15ca2bacc0d23962f022b9c003241a3fca254c4a909721b720c6c94d031a07743fe45418a8211c41af8c5e8adf000c27c860b0bd21d2a2b4c0231d5234dc1098ebc804715a40118fa68ad3083c1068d8a8aa33acc1068d7e8a9f25fc7fd44839c9a084c68f43af94ea180452b43a989be2ed441183af0a9d0d7e1d4835f0872110c5a343a9888a113c22b8b3e86bf2d6c2268b4082c7058c4734165834e005c0b2835b8a5e069c9b142df8132113406b41498ff6052209ac50d26cd0056001931e80234e9c8bd8a430381002e269810d05f20ac424181348007002c00190d11121002e0018c1d09ba22148928003183a1374442835b1796209400587bf10862102005c011112d000e00a800306be15a4005857305be00542b985690c161dc216fc6090f820b7a00ac01511210d8e3638f46802b00544478011112e000c4e9888713ca4bc43df879706c6118444287d910810d8e4e88002802b004444b80030ae615bc2b4860b11260d8c1248015211a11642ee88850b8625647a143638ae615a430580930132209c44340158ae615a4305800b002a027c6048d8a86bf118c4e8419785da4272051c09317d901e6162826c802f056c0d392728023004444883a91052000a008c0a30a8e005c00580110752154403c883506be15d42b4889d110a18e4a3f909b032e1fc2051c017001600441d4855100f2000c051845d110a42e42298cf08147123c44380a307520d8c3d9882c86c720d42a38017001600441d4855100f20d7c1ad870100d60d8c65087b303651c061d488850aa3000c1ad8aac814720d41af887709a60bf43c589a1102a1c0430a8d47213610cc05080a30aa120d600b8824905314bc4ec42df83820b7a413c53510990ea61af800b0ad207041d485730ad2182c4ac86ad9e923c8423dc20f1d210d7e4ac90e306124bea00bc01706b6000c1af85730ad211ec29a884d08161174305447b802e15cc2b4861117d20b7e4ac8548837313b484193be802f0b543e080170a6a000c2a08b8f001603ec5f48372802f000c3e085350a8211ec2b4816f002e351c84686332075005e0018541171e0d6c5e586ad0f8213b450681ab05aa11ec1af80810dca05bc0b98535012610cc22e80171436209c16f81b90142428443b83a91052503c4304829875220a4a07885e9053131c292854a904f06ac1ad8bcb233a20a444889cd104e20b441a84c70a4a2bb2414c87300ce20a21d4c2490751286e16a84ed04ee46bc8c2941a802f005c9cd8a0f85d20a0a506c1ad147d2796448844d110d274e001845d13a3))) (q (q (ReplayFast.packedGroup 6 0x30c6ae46098c1235841068e9c8eff085c1a8473d842a171a108c5ef11dd004e4c182108013004c004809e828f00ac01981468e133c844ba8d528dff0bec1a087770efe433c87c934921951b3e1228abc8d47394c739820f1c2d18be358852f09ca485c33186e0892f0ac48a340ff82fe51d40c040fd81fa03fa214d0530a3618bc54184290f0e125a2ebc6c71f090f561ea85768b672bc41a04503821a0bf41a091550eee1dec28190cf22322dcc37f41578c92055a0c4c43f0311157e13e89b489af1a0c41f44a185aa246a24fc6810aed0f3621c83cc892f1c24494440f8972201a1b2c5990b2619c21a6ca9903ee2a3a0c8c34d05fa06444f5836503f2151c48a880f105223c448e434d832227ac1b288aa83230d940c8895306ca14bc89f8191131e0d944f5852f227e064412c807f05763354125840f003e125c21f86b919e219bc67a85c912ca0b244d7419185fa007c24b80a9074a412c3bb8191057620120c8c2fd003e125c297913f06ca27ac0fc8547093e139490b819108660d344f6449f81520bf42af900b13ea3c6c4ff449786ca266c5058383821a0bf415d823f068245543bb877b0a06433c88c86ff092e41a20c8c4d7021a1b3c1c180a90d46064224dc66d0ad111a685883c30bae2102207c24b00d233321c2c35b002e00cc07a88e706b6005c01981a70112127a1b2c35b002e00cc0d3852f03f215642579275205d09ae3ef88d7136e1f2c47c423584461024303907d04d6097c39e422386ca413a0fcc4690e9207e210ec05f003107e623490990a5a370c85d84e300fe07e426d905d18e2103c2559029095e12b414a809d284a315c09a821d260a0e1424d8223046a343442f805f046619c211ac7e906de2762111c46903f214b414a809d042a08b43d4421d89b6138c82e84690a5a0a54a12813520c6159c62b809d18e212bc25582230fa6128402f8235043a1ea2250c4db095a370c84c8835003208dc549826521d20cba207c4af09561eac16c826f052a0274a128c570032071c02f8223010d07e685d84db09c612bc2568dc30a5a426423481f902c207ec20782d90fde0c6c76482ab0f1a02740e3440f88d242640fc81fb217612ac271807f095e103c2d9810301ea20d402f822d042a072c25045b389b642642349489252619ec29cc21b0ce1103e23490991b8642ec271807f09b60864207829f03a652249d48173172d103e85d8469213208bc10c823309b60cdc33c929302e64ea20fcd0bb09c6136c296846903f202742079087209e15944cc440f83f2026c39a41f9a176138c26d852d08d207e439a904f081d08e62d98238819b03344ed440b9186254c29c8a0a852b4144206840b20b2147414a486589024cfa41fc2e90ded1a3e3c882590d1e26e44578f1113791fa636282ed12e22b344768ab30a722a6a3ecc7d917c22fc41048be68fb31f64100820f182d1f666228205180d1c0e56e8ae9107627a4381883e8d0b208c34240cb80da3bba062c7d919e203140658c90807b00f479b47d98fb21fa241ac10301ea00623d5ca9305b1007e00f84630c6628ba2e3ccaf0b8e1eac0f481e103ea39ea3f7c25f05b11eae0f48caf1956077c653436584be3b220e9c3650f56074c65447ab840a08246564365999632c41008cdc807b083c745401f8c66118c04680b5045e08ac10c803d10ca1d24297801f0f5644fc21083651d1e4f9c16c81ff002a097c0b08ec90512163c41a44218a5e06bc99c43658c66086401e852f0f5602d449d913f003e118c67880b7045e0234297846310ca4f9c0ff81610842480c1b2884c8843118c3a4861f08c61d2443285530a8e09643c884211d120bf40fb89e68f57086498d455f84b2187c0fb87aa803f086400f931a882b021412280cd08962802066c9f9128a27d440588b4810b276c22589dc803f00f410c80b50c6624ec521801f0402081451980cd19b9007e521863312da28cc31980b5043200f449d8415010a007c66581d3841e330a042cf1d041e3d1200fc1d3003e19049fa80850eae157c3f74a43843200f47488633016a086401e893b14863aa249dc52f08c61d24046893b11c205840c18b8b247124ee015893b28b1290e1048a33019a32c2519c5ef0b1a0eec308496d807a0864115863312da39f473c82071a4a0eeca2c80cd194d25b676682011dc1225e44b896d040e439244bc96d1c5208347034865a13219dc33c85ef10871634308483985aa23fa00ac0f5020600523d7cf9b0c5735cc0648ce086cb0e3c432403d88c60864319808d007a1cd433b403d88c618cc10c878b016a02340fe8843112e18440fe84630c6608643c5822f007a142c8af862b04ce15da01ec6330432118c33a9417011a02d4421889703fa1e2c1178a330a363b2413b803d1a1a005201ec039007a2d8441c87af168a0d9404c8a3f08962caa51fcd7f04123522519c46302c220d23c5c5990f15225e901852d1f7e0f4c258838f0b32102c012803d112d210e01a944502d614b4416884320ba2132517c42f085a12ac9894087895a021a065cc8f019525362d6894c943b097c16382829437393468f820d1c211fd65a2844d08722d5a062c0c5017e31f23ecc0c30fb11fa63fa80cd0fd1281e2268b44936311344d84811889a113c5bd47fd8ffa0c8a2e0c219042e17021bdc4d306f50de631883788fb3) (ReplayFast.packedGroup 6 0x14b42ac84ad062e1c4410d835286470c5c0d78350854f42cc19182a704a90c8e29782d706461a5434d8e8486470ca41e0854901121ac419186ef25390f0627282d70d620f0413e86e087830b5c2ce88770daa13942aa8329054e1a7434a83c10aee429c2d685b110a6146c82e822f086211bc62b841087030e041f043c18ad625343a5432989ca1ac49d782a70add080e35f8203040e08345f042d793d613341e082d710360a9c28685170a3e1bc41f78c5b0a1a40cc1a382f10de2119416b82a7065223b45458ac9153628e41288aae88cb1194266c70d04624a72232c50d0a3e145c40d82a70a8640d41e082db0a1a145c28f84651036316c13d8c5723f50fbe3f886e307de11965db85488783316c15386d10a1a40cc1a5825487030e0446843bd921201b446142d7903617642e9887704621d2a153c2a70c6e1ac4317866321d2206c376869b04fe18e41e782d723f50ebe4a280a913dd0b5e10b907d0ce50a9e35888d50c52188c4118685102a206a147c421002d07162fa8672813f11e416b905d038a00d41479065118e01fc04f812901f60f7c62e8bc701de31ca147c1c5006a0854044821904390716147847905ae41740e284790a2a1424208872716890a3e2948599077907160e2942510d214a40e2c1c504ea071413b847905ae417449841c5854e30a428484650a3231140c1821517fe0f0461a8281075e0a3c10d821918ce2eec2d48049038a1d5c3b09075042e0b7462a42a7842a12cc25a83c1054e1454284847905ae41742328411099a1b7c3e5828f0ff2084c61e83e914ad1fe623c82d720ba2e9ca338a568f972e841098c2a8dbf309c1098b9e899b2ff41098b9888cb119401a82150112421c10c8565282a08721e0c3c1006a07041378565210e119628c851728610f0628c850927a90b5e82882d6875f2ebc1098c68872f1464284818086cf03ec13542d7872e09d4140827b0962129c23283c527460f04253839704f60a0413a846509661b7c16b8367075e084c61e8c491856310c1f486c7042a27fc0ef8bfc875f0e5c13d828104ea0f042328215075d11962c9917a875f0e5c13d8c3504ea30a45ff828f096612d41538281094e1b7c43c8c610f9627121b3c39705020f041b3827504f60b5c25984b5175e2e7c5d08ba7175a08541538b99051e0ebc52b91e907c629e45d486c70cde2eaa1e0c367072e14a41e08ba3175a08245cd43c1878221c460343c1840e084c60b43bda0c621a21cbc86906cf511416bc5190a120ef40c18c5707820ffc01a83bd08ca119c1cb85190a2e11e423f84b1096612d428484a7078a1334044817f003201cc83185650b3a421c3fc887f036623bc175826f04be1b7c460836705ae301c6158c43137e07c450848c18966129c36f8c17186a21e463081f112fd0d9e23c82090aea2f046068c03137e0d9a266c51909661424253906504aa1334460834b02fd230623c8c3718c631cc49886c716e90ef628a85090a52104462b83bc8eff31b4626820918450ef625383c108ce09ec28a85090a5210440b9809b04ea03ec140877f007211fc25884b3078a1b7c1de8355117309ac723477f8efe09521e0c4b1094e0f04a0b83be8107230450b808312a101e6307825300f11afe35f82028c772304512882112a218ec4e24079a0f601e49d448afa82a320a42bcbf517ee148235fcb9b04022e522aec85711e6083474f8ec10d8e3ae221bcf17041a3a2a1eecf251e521b1c78240798aba51d483e81610bde25744579425086e1afc3078611260616342ca88b900f20a2400d850709ae0f7433c82c50c26073411d842311ae14821eec4d7003618cc61283dd11af2fd41008c22917325740bb835280f305fc03c8288916b00ac0d589a0915f183c97b907c907f027441f48a7928e229c1608994907f026c00c483397b22f241078bd08c933aac6bb820d1f0d01c6327864908a100861d08375004201c22ebcf890bae3d4a407cf651f6a077c77248079cb6084c68e432d88660d7c816832c87232ee45bd844f13f502d61c880b5085520162cc87928fbf40949bc815f0e691e4e3c981c08fa703eca4447cb986a077c5ff47a98f5239123d5c1ff0aca15c400847a99c7a084c68c4793807200d40bd478d9c22399c1078e4c843b12d4258847f0439017e25584af00bd1cce7048e45041e38f2374cf571ee2083c74c4147828e20da304c02903d6055a2aec2530c1d14a62cc918e883322e420c88b483a706bc0e943cd8aba156c25686e8862b20cc5898b9683a714a410d81d3062a2e5c419846f093212ac294852f269a027c019817f0a3a086421843158a520c541e6852b0696153a2e4c7110e1e12b428685588a571824399452983a614a218ac1d3062a14a60d7860f11c5136e69981d11a7911466c38fa3041a3aea210c71506b50f360e9860e862b0ab40d7877e83a706bc3c981af062a10847ed8b9706ae0f34129840b048201b42e48cc3199219a466581d30426315c63e43cd84a606bc9cc83571fb649c41e689f10eba33421e6c1af1a4e06bc1a982f1093212b47ed8421062a0ab493881f908a2273c1e6445192d6237c54789cb152201a422843cd835e108418a927103f2136c23b89ed13f225144f785290dd605641e644db835e0d4c1788fdb062a0ab4938890914ba263a246c4db0a5612323c3cd031902)) (q (ReplayFast.packedGroup 6 0x6cc0b6821704321212110c38106fe0884338438181f6237403f84e904ca09fc57286d909661abc44789610ce2119c18c854f02ea05b40fe871684cb01fc132852b08ce0c62018c06d00620dfc75a8cb30432030c6d14221844219941e0437f8cde10c21b9c66f0cda1cf20c5c52b03165162018c06f00da00c416a8e9e80630dcc03f85db00da123c129838100620dfa1c0c07f08ce0c6424d437f8f0a16bc282853510f90dce03f85db09d2123c2198031077e12f41c586d90d2a25842bb85ef0ce100c603f85db04a600c434f85af06fe14e21b3c21704321e5219fc215068901b6247806f0d864144831941503821e4c01c81a100da045c13782d504fa09341e3827919061c4c3ae4279a0a209e4053424d8cde093419f427984f2032466c427981920f9466f8c95035b12045a240a799e23e346f780a71f31045e6ac8151199e06e40648f5680db06848fd9051091e094c036813d04de0b540d9811702b6248c1768099154d04f68fd89c304a608f40a881b90e0602645a48b55168a295c26386fe80db0684828813d05aa054403641a1a0a214d40c182950cda0d62036cc81047a06e46ae806d01862cc43ac8b1a827b47ec8288253036616bc0ad8535022e0bb409e8151190201a41de413d84de09f449188ed14722b0c034881f18ee321c64587e518fd045e5748b051492207c47d410184a6278c2218453079a277c7f589da81c3190410d8219042a3d746d88ecf009242a45f185e71eb219ac7ad40df9a7635bc19e8d6c80df0ab408080e1035a0ab403782ad01be03842728101007e15a4004817311fe07f49cd40e1855a040446e825301c206cc037815b20de085c10c8fff0f2a12bc25a8367209e4e6c0ba87170a421a54341917a81c3085c1568101007e094c08b9415027a0dcc14181470e7e038410c81a104f20dba08bc4a1055a040406f803f04a60e04828906303821cfc0a880390436086494d8acb022e09e40dc836f085e3e2c1b7839913a235d21ccc4350fea0bb4561897114724c445684381855a00fc2b48373855a040406f800902e64e6c13cc1fd0a2901be06f810120c650540e0803920a20544129803f042e08541e782790372123c10c821b03664dd43ca84af00de0d9e0fe88fe80df094c237821700de18ac822406f86660bb41c0806f19c509e64f5852f070a010c90b836f0cde276413c829f190a084c672427983220bb47fb8a3a84cb19c436d869512c106e612986670cde11b431a81b9036616bc05b901082a3176c5bb41018f2604020a6c8071c91040601f81010a9d051e32481470426083c69641478b963a82080c0df28ea037c004939b05160a0c34092230d4248644b0803f04a608540a381fd0aee223c2e785bd071630041c7846d0f1a09e421a40df807e053406f810120c614d404e815102de05c41b94151807e053406f81010136027429a90630d2a23740a8906f0b8205cc439826508fe2aac38b427984f2270422189bc84f30ac4461426590fe4e6a0a8c1010136027429a818b20c61a540fc88dd04a606cc1b9883301ea086c10b821500320f3c38b8151081e127a0c5c10120c61a5446e853501f6027404d828306e61cfc0b7818b209e1bdc63285208317258429a8265113a000c20781cb093d040646e8101031609b629a80fb050603840c1418b8432085c0fc8253091214d42d782790a9e05b40d982eb0f2a413c0c5410183f2094c82894150502103433781b90a6a16ba06fc14d007e094c13580df0ad2414414083990abd037e13588dd20c6037c1b38c33050611e4298905f0202058460f410184f23194619939b0a62417c0ae907e81bf143433f86a1020213849b9905f27760ba413680df122d05368bd814d08fa418c14588a90436085404480330f5600640fe8267111e15dc24fc5cf28f511f60a683f3007e1034828856887e719bc36d414d807e094c0a6826a873314d41cc414d829a15a40e08005000e000c3d5414da0c603ec145403f84a6198410b82150bde15bc13588dd029a12ac25f84bd09621c441f9861108fa00fc2b68c3b22f6004424f84d70d210fce12982150bde15bc1f9826a829b094c10a85ef0ade09ac0a683f38b2a165c2cc84910fa5053612982150bde15bc46e826b0cc219ac3a8861108fa15b42de84ad098212cc01f8c3b22f6004424f84d705ce177201fc10126e600fc298814d0382417c44a828301c210041f9449f88fa15b42f786110cc21d4412982150ade2374135866d22f6004426b82e707e617b42d8447d8bde184446e889308fa127c8bd82670d0614d453f449f8bde1844449847d11ba127c33f86970b92509420389190505172612982150bde15bc308826b0cda16c629a82950fa515be330866b0d321c642b5c635111e16f441145599b02030c685451589da20e2284c2fb05f2267422189a6899b3d4c7b2820f1d2d12360d9873288df10d4232c07f053e33c2218c21507df3ae474181e119650f8647e88d8879b1c1c4f143c184361f221dcc1df03ea329a1a2cd9b03da075465c426184c22c1a194c83502e6017c2ac43238112085c1dc431586460ca49a88345069617241e0866706290dde13d837687830c8c9a8834b068a0f321dac9eb06221eda194d351076a404c296832906460f042a4848d20ba104413784ce87830c8c1a2834b04361722194c1af00f2) (q (ReplayFast.packedGroup 6 0x37fc7e08fdf01d63d4209dca1712a227149888a108047008c10b83ce822f2604586801d160902be1768bed158600c605789708047045c0e0803920a20884219813b0062008c129823d13d62ae45f68bcb03420936126826509922e2400e89b284cb099449688e9092a1eb437f8953057a26ba132c92d17da09864a48a78849b09844968a49092a1eb44c042218442414408bc117027615a2110c13b022e08848c785688443045c09d8569004600c408b813b0432088410d8671282a09f494d8bcb177e3162110c1290ad250544228221049a344c6be80ef1b1909361098fc31c0203bc7f3419585da2acc2218ac282a307f43fe413b822e418c10d8323042a086410b80310046094c32089eb157206541b7816103fa054433781e9006e20dc34f92a507ea09347d38c4d1f363ea47548dbf1dc231442f38417108242a44318a6102763382126c36f049a083c75f8eb51d06368c42b841705d23a4c1498a5e849b0dbc6378fe51b923f5442084170ba20f842848a5e83d307a4a2c80c38442093467b8dc901863f52126c20f1d6a368c0618cb284433e6c6df80c319c107a65e581610c820f7c09a82eb207207a47d38f9b1f5236fc77085e7018642a46708a6102824b9a0f4c64103d2083c75f8eaf1d6a3a0c6d185e70b0616a41b441e982523f0c7f380ef01f638020a8c11720c6086c10a82190c8219c40e581bb28b20f7c0a841bb837206ec1078cf71b923be47ef843d1f85072e1fd834283770c0c7d341b99d723abc7418cb318263af20cacead1f16083c7dd415180622f2c07d88dd1572418c10d8323042a086410b81290046094c0a8857103fa1a841b78fbd1bf203bc7d7415187e20ff407d89eb210e4b9c0b08003108230cc9f881b8822f00c40a8811710fa181420383f711ba026c04e907d02224b9c0b08141032a086400c884103730e4c8c64195839621020c7cdd111363aba0c5ceb51f9e3f642c0889904320854a2c8dc71dea1af446d4151806203ec2f786110a6a2074224411790fa00fc01881170cda14d414a826c822f19ac0a8403184a6008c13582d9022e00c40368151a0c619b43208219042a17bc30884051ede3dd46dc8ed71ef20c9c74f411780da19b410c8f751ac602fc6dc406d8062086410a806d0a564144a0a80a7822e029c7678f591816333c3828f54822f35846da80bb19a5029e1098c811a72357c6098d5a80df3d847bd82131ac500c6335866f043200c4036d063070d00c629594150f0e3dec1098f60804701bc46e803100da008c05381510316045c129821b043208540ca866b0cda17bc447818f08ca0f841398610831f13a40c74195842a086c106820f0376094c0ca867102da01fc2338319196e075469e41958bb60a7c03f8cf6831706ec7b0821b042a06540c5867103d2176c03f418b8cd617bc2b5869882a301bc16a80310376094c10b851506f207f42f784cd15720dba053c0a7004701b4018806f004604f63618641043208540a8866b027a36fc7d0872d1dc1054610d82170fe2085410c818b0c8205447cd8fa71f5236fc19e8ee0831706ec36186410cda199c337849b0646085c10c821502a23e9c6df8fa11dc216143c74151841e289c7dd82fb138d008e0a8818b0cde19b401881bb11ba01bc0ca811702da01fc233831900450656337866d04ca0dca0c5c66f0cda00c40dd806f05aa46bc0c5837282a300c4037815105aa3d8410782d50a2a17bc7bd415180da00c40a8820f032a06e410a88a28373094c335820d0376085c10c82150bde261404488130366194c04e8610832b01fc27485db0a72198410a85ef111e063e36c86b7104505b6107821511ee07b40ea8cbc82a300c446e806f1ec2045e626811700fe176c7d081d50795045e0dd8d9319c206540c7406d822e094c4f484e503f200c40dd806f00da0544295862528b20dca0a8c66d0c4901b6018816d05aa13940dd806d02a2086c10a81b900fe11ac8db41b9868a32dc337863682a307e41298625063219bc235829f067e336a036c4e504a6083c29e829f00fe189410a866f197a0754679403180de094c01881f900da054429e81b920a2418ca0a8bf913d60a7c57480991076321a0dcc253037214f40fc8221049a084c13882d510fa14aa138c29f00fe21f4658424d84a634a416a853d053e01fc63d422189ca07e4312850713d619bc8eb8430837313940fc822115d223ec04c8069049a06e42358624849b418c457422185aa3d820dcc29f00fe32b20b6c66d0c6d05460188117854e07e40c88b5514fa20a41c28b6b13660be4478406d80620a9c12989e90322289a018c06d0cde00c47548f9b20c65054315403180da00c4337806f022e3ad409e810080db00c4037806d014e04f6247823d05da284c50c89c713ae131c3e186ff144d045e0e08039282a418c828806f04a6123c3c981a1014e0bb408b8151027a06e450085fd1ab9045e8fd826f05aa06cc0ad892313ad029e12989e880db3aa424786c320a2418ca0a81c10f2600e40d0811704de0b5413e824d0786029c13c860d0e2627c2018c16d006203ec036866b0bde223c218807f09d2111c13f86d882db01bc0368e9f006209c413f810300de01b411085db091e0df42e7866f02da14d409a8409256e0f520b6c06d006203ec07a810304a605b400c80890ad105b600685070a9e) (ReplayFast.packedGroup 6 0x41f410b866d28b2475c2038405009e058411a40bf817e004a0cac013020202fe05f802082db27cc22689ec8203048c1b340cb83f2151c06587dd00d2250c4ee81bd13cd032e0fc854703222d54436806912aa06f45124087810e19bc33681f9002614bc89f8427256a032c4f5850723ae094c10a81b901c20a7c0c8879102da16aa070cce1041e33da043c0cb0042004c0fc89eb0a5e14fc12992170ab6155425384ad095e085c10a8089003e2034635808701021fbc37740cb802602fe3188322802702fc297821700264c14256849b0aa9004e05f89eb0a5e004c24d9216802702fc00f82190a5e0e140fc8253002606445aa8099019610e45b4899d037a247a065c101227e29ac03f88c51919004e05f801f043214bc1c281f904a6032c89f846500fe0a7c336801301c202640ca8d728203004c3368d06819702fc00f852f03f2094c89f80ca81c32b840548976819710cc03f808501c2032c21f8ae081c32b4c21c8ad481bf280c22589f8817f08642b4866d0cd6085406f80e1020204f405f8dbf041a368a0d4c98915c503860708f9a832b32241078c7a81f3094c010906f05b1037e10c80df02b603e48f1802081bf15a410c866d0cc2094c06f81a90366394c50d8217032a200c35d825f004106a62b4866101f647ec10b870f0042046c163828b04c607242ca85ef0aed037e216850b0a3a037c1d6413d9b0a34dc0ea8d3e81c33ad41068d80807f0b6413580a6807700bc03f807708d6138c3b9402180420d9c01f803b0042038425a85450046158c25784c111ca048412986410ad2475c044821910e600dc01981bb0baa163c16c828a81c3130425f84af007e00ec01182530cd619b42cb879f275e01fc16c826b0e82335413489f680770864011859d04a6008401d8593042e1e5425784c10db100fe55c80208077166455c82d904d601bc0ad8035042e086404484848043008c129823d042e00ec01f85990b3a04f407082712462008407d81a1035210cc0df41a9849a0382010c253007604f40708023007e16742b282170b3209c491881290b26027c82885790ace190401a817702de05cc46e90870222086c10a81fb288a19c400c83df109a09940208401046e050401081a91f8603bc7004021909633ec7e380211fc506a61ef822103522dbc03a899e835306a449c85e70c061f5c3ed87550f121f141ba8eec829b05345f642719ce6394c72e821306de348c0a6d2e7288904f6011803f0b3a00ec10b856504a604f40d9814d07e609ec137817b2892421a0a6c2530046159410b803f0b3200ec09e81b320a209c40a6817b06de09d435d4271a10e09c48ad8535288909c60b08179174a04d407f41e983d209e47d682711dd107a60f48fcc84f30f7c0778df71bae09c6148826c83d33edc19983e083cb3bcc0778dd483a304ec7758ee31b4a0ccc57a84171dcd063e6f982711ba5062e7af8f5501de378a0a3cf9f1f1e04a407d80ef1be104f6011803f0b2616748d7413b83be2f8a09cd1fb20cd037e9fd8182807f00fc2b4803f0076085c01182530cd619b42ca85970432085406f80e109222fb407d87d30f66050443a8139041a063c1f789e907b2252a09cc5591919038616c81b31171037e1298023007619ac33682150b2a1c648d782ef055a06cc03f80e0807f00fc33680230b2e19ac30385630a0e0734a2c83c30b2a00ec12980df0e3246bc15681b301c3094c4098e17194a04f414f40df8432094c01d8023007e165c3038595142a19b433582170cc2141ca2c83c3011220d4145818b05b2037c07087b90f9a04ec4b18f1481c3038400e81e481c322340f240df9f0210bc26a87f4807f008c2b385650ac6190401f858f0b36208c360853900f6086410a908701be06ea066c305162100fe0118565210e085410c821b007e085c12980cd0b22072c29c40cd8b4219bc2ea81e905b100fe01d80230aca094c01f828b0066421c41b81730a6a237495780cd091a240413540cd82c20a1426b8833183d00fe01f80230b36163c2b385650ac6190410c8215210e033436081bb00f6037ea2c846707fa11741ca807f11ba04e4957407b989a2fd41078c6c807f008c2c785388077008c2b2856304a614fc0fc803b00f609e401f87490a0e0c640e6852f242e09ac06f86e90686007c4068837210e00cc0b0828b08d2163c2e3841481bf1654a138b96807f09e403d803b042e008c2bc82530c82086c10c8215003e037c33587190b2a00fc2ae80e116ce051c74c820d1ab9051e0fc843916aa064457340e1842a3d5c29d80e081bf14ac2828147002609fc05f8d3b1a56074406f427f817e0ccc13f820f08a2136c20b887a84ff349469a8291128109e6011803b037f086c1b2407b8076094c3a4862509ca0b6201dc25300f600ec4f582d8807701ec337866d03f2085c0118253019a00ec13d85650a5e06fc41b87c1008600340ff403b88d607e42d0852f091e4ad401d814700860dba066c0230aca158c411407b88c611ac337866d03f2008c2b2856304a608f403d859d042a208c13c856928b227ac2e3840b019909e651185c713d601fa03dc46b0cde19b40fc80230ace158c12983f30d8209e429f8219042a09fc2959051013e029c017807b00fe139c0a2427f839651142d0427993d609aa138c1df0f4909b64b2807514dd09960bb8ff08443))))) (q (q (q (ReplayFast.packedGroup 6 0xa242f082570d1e2e420e9c161142a214403c86070be607e428f827d18764ea4416858907fe2e4c11c801b039e074c0f0c2cb1e75074e47a8a18822b33dc7ef81e11df103c60788114800315fc00041d181020ba405341c3805e4f642b181c082f308847d240498b4e0124149825b038500ee9ce803b0402081c697417199da0d4a0b6c3b11e41017e2fe816d08a627ea01fc05f062a018489c81712026045c2a381f9054a14b404981af093242cc2ad84af076a10cc22d93890492096420c806b007e27ba0b8c0612272151c297849921660c4425783b50c3e16ec0fb825880bf017c85983b5288a074a02fc499062a151c0fc82a50486404c296806109ca0ed42f185c51e86026c0d7809d042a0864194805f104900863ec84bb0041004600886da804b3afc1078fe48043020447140118952004462b828b00421f64044802502e205e44e98184804b004462b80210b9e175404480250fb212a414587ab050a099c0e8857683bb103442287af168a37ac49c81dd044734fc1098ef8802317542b481c1002200e414340118baa173c0e080390022099c44e4011815e00841438593002244c41118e8704da0c3c660426d80da02ba008c0af0b2613a4036912b0dba1abc0084125824a32bc13685b9195509b60f6868c84d309a47f08fdf0c8e3d0a134c76f1e92190c3288f4a84cb380470186431bfd05be044816f01023c2c84442638b2a416a129d0771365093603c83ff0a5a156a057c0af0e1108de1038d84846b3ccc1038d7c8447159c2b685de81231594477808f01220b8c29083172575088678f820b1ae107ae764904e83d3081c64441e58412084c63e41d18bf225620e4c1c91ca238cc1038d208393072410988c8839338a41058d1a837f36ac6d384811b1d06a65e18c210902303a052c0a527ae11145bd41a184b2025c4f94195a0fa0ba4840418f8a3e144c28c850f05ce29fa0c5d33d14f105f63e78b7e828f10cc206832c8277134c5104125995e07ac1dc41118a1614d4769410189a62152077c7ad09ee13d2065c53502fa1042057c0af1b1608246b940af8416081c7d340a78112413c3778080813321cc4424087824a0aaa036c01304a9010616a8acb282e0a2a01fc61709e500f64a7803d04120804759403b886e3522011c53522d1004e00980210b3221f401080130a5250940d088048043004c04f90510c82085c10c8215004604a401d906320ca00d462b9445011215942bc88dd01f60f7c29a92a5157207fc0b083610222000c01080410de24cb47f8826f071a00fc0a381a9031601b47c98dbd1dbe0e740ef83ae80db1b1c09d818f01de3b6a01fc023002600ec8318565011207fc088803520a2027c0b094450a6a237410a836100421bc47f8838d042e4cb4137821b20ca2184001804101f6456c55c8219254a07e41ef857918ae04a41298641007e021c0ca806d04da0abc04c8db31ed63d8c20b82f9133502660778de91bce364420b839d1645021e1ef808703d21b1c0e8813b03c9021e6f280ef1ed100fe009803b20c6159404481ff042e0854011836100424cb4137809f02c2511429a803511ba1bc47f886f90006010462b906504361904043803f1fa5021e01180130076418c2b2808903fe044401a9051013e0584a22853511ba08541b080210de23fc41c68217265a09bc10d906510c203ec8ad8ab904324a940fc8c57032a09b403682af1efa3ddc6db841716460e747b6406d810e288a01fcf731fae3f3477985e703be187201dc023042e086c07d91fb00761c3c010403b8026008c07d89eb0252085410b905100760b1c05782a11f4e3e546fa8d7304ee0fa40778faa8077008c10a83608047085400980a703f25114011806d007614bc021403b84f65072011c013014e07e4a22803b042a08648288253004600842ce859305ae00fa036c013042a085c03682a10592029c8a781f9288a007c01d8253124e14bc0df8099032244fc362409983f22d540658099190501b6053914f002607e4a228215042e09dc13a826f0826249c297818302be07fc2b28cc100da06fc08081910aaa19bc5208b88837f029c00f82530a7a1fa2080c013014e07e4a22852f0306057c0ff856520a22fe410b825300da2bf43898ded01322a0445340a7842a085c0098253014e04040d981bf04420a8413a81c8844309ec0e4c7930e8a05ea0dfc25f21e2457c07cc27b22b5029e10b821b04a6008405381b301f206fc3f882d8837f209c13587a881f3086c19140a78026008c2c985650042085410c821b20a2094c07c906f1ece09ac84381ff1162029a01dd051282e00ea08bc791118a01a448540af81f62ae4129817b23f606fc0578116837f004c4e184ed05aa1bec189802083533e646f780ef1f19030e09583da817f027404d81c6809f03ec1894013843202fc02780130cde030a009c04f017e004c10a82190436190433881cb0375065612989b103524a941f0404f8026013c10d8215064600841b0907c817f013c0098089042e0854a2c8535017e046c1638c6b096612e40ca80bf009e085c10a82c7082645620cac16f06c2088c65d408793ee271c4a988891415013e0438253032a06cc35180bf04a6021c0ca81b30026085c83e804f02c24cac07f404f802602fc02782150cd6094c043819503660f7c2028e631ce232943828e22809f) (ReplayFast.packedGroup 6 0x104169905101f2151c27286db0dc2167444785f5062a05e207cc7f70722078207bc04105a61b5ca0a406f87920102021c06b0341010607c81af0082010c008d31d0022023c07c9051015e0d2410c821b22be3b240a384111da607b2021c043006a01bc41b409f856a29d2021c035106e0104047804301f205dc0b790630b3a05cc143856720a2285407b81610356069462b94250286025c152824302fa240c2e284d714c625e401a809f11ba086c7f8811482df0c3480a821b069d050e831856720a2167450a808f01f205cc07b81ab034a010c020817d0286090404f8c228287418c2ce8173050e05dc0478161034a159462b942519da135c1a7821b186223740b789ab022b40fc2e28f7f0e723f7a021d0630aca158c62b8035284a023c02080f920a20d2c1a3826f02c2457c1758ec90de220dc0d2840900de045404b804308b218fc13489aa8087023c07c834704de3b24a12915f20a200d441b840908660694168804102c20bac3788c5720c6158c2b2834b0b3a0b1413d849300de04540a187bf0f3a025c49082ad0bca010c9a786cc822b0a9413482430c7e24ac22c855080df03e40d2806f011d010610281cb011e058407c81a520a228541098041069609ec0c19425006a418c62b88370ce6213451e822d04662e4c00d806f0316045410485ff133d062e04b8b6f16ba090405481be80872dfc04b89ae8083072c04781dd040a073c02180130081010e87881fb038d01060ee81cb011e449c10281cf0382166407c82130356069402080430082072c0478205039e03e40d2883700df254c04b8a1880b724cc04b82b9127d010e82880431a8206a445b863b150a254a020c1dd0396023c8938205039e07042c985990ac603e40d581a505b6190402d8041094a22d4008824100dd01069ec81cd03de141c6a082410081016e0ee81cb011e449c10281cf0382166407c821320a205840d581a5109a062c0d4824100b506a60b081730be22e9202dd051142a05f42b181cd00b6164c2cc856720a20d8c1168221044a1e2c4df84670aea06a427784f08317072c047905101f208141098161109a077489381cf0382164c2cc85670ac628540d581a5094a517c03f823b08ce0db430a81730446062c8288241044a0adc16088cf114203a446942259e0e3c3c4328dd8831703e40e581a5035608140ee81cf038216642c9808f224e062c111c80f02fa08862eb820907b907760e581dc8427023c0bb8175002204e41a38286840b072c04781610b3a09dc1409063038208140118079015d01060208700839f00d401c8011050d072e0d780f8833f23bc1a740f981f2067c1bb81ac833f072c04780f9033e394a0e5c0f917b906b61a8821706a903e68318565288a421c676853501f20d420cfcd2304260884739417984d20a920a1d20b012e22aa037cd410e0201bc0a18213039e3544363818a828715ec0e58ec502f241d436387670f6a050a037c36302f90046112801104ee09bc13a808f04be02bc10a82e705c20d440378aa3146a060c9db8535033e167c13081ad023304641488222844b09bc110808e835b3eac7ca8df5044a06b2110d2f726390776184808e808307d410f401184de088413782770022023c12f86db0b260704002940320a209d48c280410752505c13381610306008c2858079043207f410d8ed30aee051c422885319e2077430f40118db619ac0084221a5ea023a102c17b069204e2088c2051f4d023e088808f00f214a440e873480cf0cc445e8067113d023e088907d2752044403c85350bde41f439a82150916004c04788b103020d2c82d826321fe049438c855d144504461108111210e159483186a3210e159410b9063042a23741a58173014e0a0c25a84b305523192110c1110043413c84394130bee008210fc1e51995044608880ae841729ec00e89668223086c10c904f0ad241440098147022207b64af8d80817314d405c411182221b220f0c1e103da244c6b441ed842628fa0f0cfa71e6e081c6bf41cf9aca35141048d76839735541058efc833f29bc49782b916fd05b6104847a82333eec1098d7881bf3c8480e8d72810b0f5c842405f8136027408c4033a75241f40b081d302da200c61281b500f2516441b81cf006e00cc0f08595164e0a2417082e900be197c11d842304b202040cf84d513c1017e9d48837006e072c1e1808500be064406f41e18bde06d430841d38bde06d442141cb83c23e6a0b6c5ef036a210c115822d275206d433c9459039605b40da93a9045a19e4a2c822b0c8217ec0e98f3327fe3a447a581ed199a162c01490d90b4608820f6c22d2752309432085fb1e664ffc6118e911e96162c014821f0b4633340f6822187424db20e9c201196603046d141b5836a4ea483e840707fe0fdc30386052752309412c82e3044206de3168cef0472216a0c7c18f032906d69d4907d07ee101c0e983ff080a181c302809d0c2605849d4808903f20f7c426884108d218b411c81b504da096c7cd8ea919c23e547d481b71dc109b67998ccd1d223cec76681b71e95096e1008ead1d6a0cd41f0425991ae31320dac1b5045e0872110c1611081074e97b82d1055a01e430293a902e2200c151895d121a022420383ff07ee101430381f90c2605cc0b0884d108218b467782390cf208ec5c981cf034a0c040e98c5909de)) (q (ReplayFast.packedGroup 6 0x2fe04a819100ce2ce205cc007014a1be404a80b9131a301416a832f066d02e62478b2b153602540c88b310a4a2db405293f9131e23349378a50814b025412280a5017e027c05c40bf812a038459880bf09a6020c52840e1834e263c05f8095153a294205fc0b9121202544f58064813f027c164941d017e2242065cb310886200459140b981722a6c04a81a71662068c05286eb05ee2424269848f16563fd43dd87bf219e446424e906913ed02e654d80950736263a052c0951672019c4f581a7048a263c04a880b1211025e0d3898e812b001c56e406f86421082032cb3100ca3fd43dd90cf2096019c7fc806f16721e64528406580ce01947f7898d165101960b08b3100ca45cc8628097131d0196598806500ce1e645944067966202940338b3102b647b40d182f1017202548638a9b0a46401a05cc1a3083a02dc3208b31164611cc49240679662019c052c937131d019e05c8b3102b6029406588df04a23fb480087bb1456478c40080a100cd032e065917101424ecc4be8b228197134406588cb04a20acc37f40cb89a20afc52882470dfd02e648486eb05ee2412052ca9b012b011459a40678fce2c8a005cb310016422c3cc8b3d121229944c789f7057608fc033400b9662029400591031679002e04a80b9131e0be420d8b2305fe242c08b800a8173294c4ad86f10d622354829861508762c8a052cb31012a123c5288b2b121209142638082812b1cfc59e898d091e01947fa87bb2096433c528806fa28a263a032c987149a03bc4e68a06808b1b0c02280b9167a01945289171127a4ecc48482bf01421a9c5988883110213443208b230d4a110c30a86190c361aa400980b101561efc3e3879d0e5e405c38f8ad70b7e13f433c8673165611b4084806e80cb2cc40228b3d05f60acc0b487a0808b0294022804716450116052832523da242494c8a51021e1aac15f8b3111062204418825709a2110c354813b0c621cec0a887bb0f7e1f1c1228f67095a1da43ce91190e5e523c0508297202e40ac83480d3165601149ed8065012a039c38d40a5814a263a05cc98f1672029649b8b30813f097c164831b0afa04e40fd88348123001c12a408f8562091437f408385621bfa03fce37115a373203dc535030501e600389df12861a4c459406f800e14d41ff85ae80cf0bf43f5834080b70bc41474041800e0bf402d8b8103ee2d2c02093c880b70bd417e85b7000e016c0c381b3126e058417e82f905e229ec12f804122be03fa02dc05b05fa0be41788067030e025c10582c701f65152033c0fb029a287453e405b800e0bd417e82f905e228ec567801d058e01b419b4041848a0bf401f8097170500fe003806d1c710096012905105024c7429a818306b2032a012c2630a91004632b8908801300cc021400780120044003805a802300440478d27000e1a8c008808f02c2001c03c85ef20b60f7c81290ff02e2165c534821b042a0102008c52f06ae004403c824d0fbd00460038569007e01ba004c07b011e4bdc03f8351002205cc003807b001200942f1929326e6423c1b88836804b001c033807b011e4bd4008807f06a2086410a8173043606ac51a8009004a20dca2c8037031a06e40dd8821144634c40708265003a32d47bd407f800e019c03d808f25ea0d24351407b835e06b2037c0e1196500460088067800e01bc033853f00f207e4296807b062a151c15281b103f2404c27c90d500fe17bc131821b042a02e42ae83bb024a28943db8cf9141101ee1a782030122416a033c08f00ce0c241a8406780de0024003807b011e058403c85350306019c1a485ef20ce1bcc041921b0509020e303920f050901ee04792f7011e0b841a785ef00de001c87f921b0aba08f40d281ab001201bc03c8007042a020c09e8a61041a213c74181df1d7101be03c800712ba0d440b9806f0a7e26ec14184a7031d01be0038067002617bc03c90ff0049019e1a7895d2751016e0d7808f02c20d2c9d48259184a05cc0fe804300f206d40ca921b0511010e356804302223aa2021c16d28a101067368e711c46398c73a8e1703aa00a40ab4025811e0c2404780f7011e0c2c184808f000e0d440b9804103fa28340478161000e0d3c10d821914b608541a881ab0a6a05bca16807b1e16307c02183c323ae014c1df8413047a06ac047816f07be0024003802500b6019a012c53b004a01bc4278ebd1d6a191404f406f841e1e5c7ef8f7b0c123f0a02dc1ab011e288c052805b0dd1010e0d5808f000e01fc0c681b900ce010c0704009811e4bd4020808f000e07f400480b90ad1002600480f90082023c184806f06a205840fe80b9000e42ac0b9821504360864309828b1046214c03f811500f63c2c1398a35014a019c67886e9025a37f208ac07f03190026047806f00820c241a8816101f20bac0fe800702e6085410d8a3502ee097c2838009024e02e42a0807b14e60a2c41186b311d60e3c36985bc81f3023c18480f786a2001c0b98a0e81731c64305406f811e0c245144041a5ee023a008c569000f001c00980410792072c008400780de164c0e0804105a60d3c003821118ae02ba037c04100de02e497d80f920b2001c10840b9a63a0b4c36d859d04ee070426780b880df03dc02082d300f203e403784a504520d3a07cc2d3038a1b6c0cf859d111501be03c80f700de) (q (ReplayFast.packedGroup 6 0x29d2074c11f0de202945bd89ab036a29d418f861501d23c8c5b141b5823e1ac40528b7b13560be420d874316c505f6310811e814b26ac07e817d023e0a9c0da89eb126a0294a1a8ac8836b26ac07e817d14ea0be408f82a713d624d405281b5169a09148a9817d14ea26ac07e82f9023e0e9405080a91cc22d8a0dac11f054e2e142a381f7135505f607e811f054e2e144f58935023e05f48458ac882fb0afca1a89aa82ef05f4727415d82ee3932078c15d01e1032e12980ca810b14d404241b382ce248a005c3bf001506c622c800a835f118400541ad86d6002a039c073001506ae26e800a835313a400541a58592268a0d0d069143d047e50f89ab01fa047c12589eb126a01a415d8503170d047e08f8b7b01fa2e144d58b870e62007402091cd14ea397426f831b27f22b2208fc9ab091e2dc45bd8525098e047c53a83d1170d047e5bd80fd1fea1eec825809f023e24d487a8ac8823f01b407d84ed062646c408d82c90d6a01f408f84c311d60ecc7e2411f986e308c19c8c4c81c7047c071419f88d6002a0cdd09709fd029653a893505620ae4052419584921e0a02bc07d00ad029e1e1800b032a066c0538cc683370e741d18cc4832b0f0c0ca800a81bb00b4114805120ce037442f418b803608d41d0818a832b3cd4664839f1e5d06367a182371f41062e66682071919057e0af801a830b0804707417d9c26080471841798462419a0bbce11040238ba0b8cfdf19ee0e847e1416f85da006a0afc21f03ca07a20acc45f0015055e004907b015d04f63078568827741a43d18ad6826704cc07c413789d6002a099c2ed158504ae0488eb0824b20d43e040a79e5a0e8479a408d8b161d3a02cc3c50015015e0448185014e056202ac467001500364f58934800b05ec002802d01f6517c45f4005800a05ec13d8896800b00141178a76800b05ec0818a77011a00542b9800504ea225a002c337000a0e5c53b805500ae003c00681570d760a8442c8847024a04cc0958137200a1ac402c84e90276209c239813c826f2fb409b4157a4e605840af815711c105b61ff945882d33934725839d1c9d05660af816102af07fc2b2879282a3040c015817a829f451c905414d8712002a0a3c4e30015050e392800a819b11043f387bb2415001e00380cc827b001c232413b800e0f8209cc007079904de003826a8267001c1b7412d800e436a093c007037904960038be4822f001c4f1406d800e01b208ac007036504460038a488213001c4ee4105800e277a07fc00715e903f60038b0a81f3001c58240f7800e2ba2073c00713d1038600388fa8197001c58840bf800e25a205cc00705b102960038b08812b001c5454091a0a2004c004407d800e053a037c3c30015019698e93a880c7059c18e404587a600468d6800b80162a6c04a806f00ca00448668b3100c62424837804716722c8c15f8443008a482a008c011131d018e008898f139201ba008c011166a01f404880a5012a0bd4598806f1212106c0318307164610cc2148b38814b01f4598809500de1cfc49b8b388123002c54d407d80de0a9c0fc854700160d3404a806f0aa62c8c17a81f911e22c6a022c7c70f0227f2005c045001601960088b34808b001c0088065008a2cdc37889eb054e03540b0852f126a2ccc4c5807d164606f458b8c3109661d0a03ec095008a00440328b3713d624d406a898b054e2ccc15f8245015201f48a983a480fb0114008809500ca2cdc06a898b05f22792022c065012a07e44018b1d008a1a2441481a71646264447882f9013e294a022c00703f201944018b1d13d6242c59d81bd00ca0e144c8400b812a011459c800b0129004603e806f0e8e2a6c037807d002205945984083a31204ca008c091012a00441798082812f125c9054091812a01f400882f30c821e6c04893310f8e1e044c6834105622422048c5250ac101f64c7818700de0254128807d0022044c17c8091166227ac153890707d60acc16687772866412c41788df0ffe2124591409180de0244358809500220be420d8b23012e1d0c54d4097a2961582048c09500220be4041c659167100460088a5080fb0254008807d16621b9c528407d812a09440378011054e01f40418a99149e056415887a6810702541288011135a4084515407d812a004416d807d057e020c81b8d8314a1020e04a801105f2294203ec06f054e2ce2037c0651679004603280111679018e17a837a80230044031898f012e066a031c06f0c8200441538129030e422c05c401180de02545988011131e043422b8fed0f76412c09b90b500c501be48489eb00de00444c780a904ba2c8a037c06f121200446ce898f012a2cc4320801d074e01f47fa87bb209604dc082806395361bc4031406f80222cc422b806f0f8e3fd43548909131e2cc403ecb2b01fa2ce2037c09500221d344c781050faa2a6a008c6410656032c03e8473002227da031d46f1e4618540318b2280cf0bb4729406581220254032819100ce002c59c406580de2cc405280950122488c59584c700ce2ce43cd80651212020c05f406f812a27ac48480e116721e6c405806f131d038604a809113d624243cd806f131e2a7405fc09f14a101be052809102c201bc93940b9812a2ce454d8909131e1e6c4d64091953602e459a80a5012a091c17680911c5102e605f80130171) (ReplayFast.packedGroup 6 0xa9c56880111586025412580250576007c1ad80e500b616ca00fc0950496009415d850312e1004602f848f05321f1c3978025012a008c023844d0886056c269824b0576007c3c0872120d204bc08580e50022024c0c18535145a200454f404789a6092c15d920b029e1efc3e382f122321cbc8348ad7021620aa011c54700be123c0128095057604a408a80470592008c41e886b0351011e00f8025146233a44ab402380fa0aec09486b5059220f45e7814502a201da00fc095008e017c0128023056214bc0c882a7070a007c03389731e222ad2023c04712e2017c04a8023054e003401281a704a22b4490083ab0d7205645594047808e008c04a4047801a0094023809480bf009404a806b00be008c2a3806100c60032030c025012a017c011806b00c2049c0fc801f00ea062454f405f80be28e2035c05f14720254011838512e1018602f809500c228dc011806b02ca25ba035c09500be28dc0358095004a017c51b82b10046007c5588f1100e901ae00680230a8e018c012405f959a025401282bf00be02940308aa712e207dc54285270ed603945de92c080bf2b3402f8ac303f2003403080a5012a009426c8971021a2e340278ab3088a02a409d89d680bf029403580610df2023c050897101522acc0d8805e80d7151c0128129022a0254269806b224a1efc88c80ab02f603940978131057e04344b740aba24a1f1c39780930d9d023e2a380250252029408a808f00d6114c89287c7015a1cbc8b5408f8a8e009409480a5022a025403080ab015a024c12285eb011e0032056c7bb2096009429a818102a62adc4b8408f80c202ac3e3872f011d02ae01284d31f72482c0068443121d023e012809500c2107c0478ab308862b5c4eb40a580c2028e3f082331e25023e0a6916680eb14bc033406180c20252033c19f028501860308ac315a206440068251004a2b3440590010fda25c2030c547004600942698a39159a2b448e6897102b6478c05580b10142047c5538535152620d441f8182809f05340ac886e80970f4c033402591da00944f58ac2806307e400640258a8e23b404a804f006201844c680250095018647687f311da013c2a38031012a00944b8403180c201d43f9803080c301d40308095058e45645f681370126449422987c70e5e035c11e833a80eb01842a38095004628dc49b807512ae113420e8fef0346028451880a30df9013e2a388ed012a008c0278a390fe600c4826404f91da023c027407592ae01d4516404f89da151c4c6804f0095023e4768547004a025203ac535014901a6319800c809702fc0118956804b123c07d84ed1586008c51c8abb180a0c4c7fa80610f7a1f1c811872f009609140d2802505be2a9a012c6870a4a131c03a848708ba01b4012404b81f613b418982d50d6a26a4549802b0126018412281a5019e035c34a80a90866115c559800d12c2030a011c023009626344b882f91586044c025848f1576131c3fd86f513ad012e0118ac300963fbc566815512e1012e025811305f22b0c56688e90291012e01180fb158625c447481a3083a4dac050811f154d008e4768ac30046190408782b10fc60304566804b157614cc08381ab176606b4047404b8d56043c15887e309a614dc23b8ff523ba02b43dd87bf00d21da43d8879d292a1d6c34585a50b9a1f443aa875f00961c8c14b40c19586123c55d91dd016701a44eb40ad898e2692047cac3021e0ac43f181ab049e1efc2518aa68117004c00640639586011e17c825105620d043bb904b074a02843bc8775105e1e9c28084f7155e2a74023405f95662b4431e814d085d011e1f68ab315a22a9c0ac92348047134c158810f001a115c12886e702023fb437f809701ca1ef43e382f105e61dd43978ad112e2056c0238ab326462a9c29a8023103a060c2428093293d004603482bb019e0d0405082f10f290036068801101fa00345bd805f034624d4269824500c629d415886ff170d018e045801102b6018c0118a93110d018e0068b7b0022017c0d1893509a6034407e8b87169a018c0478a7480c700345bd801100be068c49a84d3102202cc3df91190f76433c29380d1170e03f40318ac90dd60bdc24e81a080c703445c3808b001a2dec008805f034624d426980fd00c629948b886e523f62e140508093244e152c19a801a8117041c07a810300be039400881a3126a00345bd84d30022056c07e8b711fea1efc88c8867110e29d202fc01102b6022c9b5902501ea017a045c01102b6488400680fd16f61254074817d126a134c2a687bf2232022c072810301ea219c53a8123015a40ba045c17d126a0034074801102b648845bd849501fa05fc2858199205e06746ce810b097e048c178842b14ea10cc158814f0182022a0ccc0b7002105f60748aff002103a60068b7b08e239b422684431681034606880e901f9047e12288a481d3006c1768ac881a31d1c008400d801a03f4008815b034e0d6c00b89d51c0a039404984af028e10cc0cc806b01420344394911914ce205a052c15b0346431a008c01101f9019e0a6842a802302945bd89ab01d22b240338011033629d2008c067014a26ac5bd80e915920bd420d8b63023e18f4791817d0a3624d41bd843308a60042033c9ab01d22b240528b7b170a007403340e9814a2dec4d5811f01d22e14845801d185e)))) (q (q (ReplayFast.packedGroup 6 0x164c0488003081200844a6801b046207aa019c0c90115005602a80c90006022c0108009282e50940198003018a030c11780b7002a01ea02ac0c9000616b402a805f0ee2019202fc0c900be02642c980088133026400d80b681930354064806d01ae315c02140c981ae1154001840d035a0edc03682490006057c06280c9046635343228d4e81ab01b400180d701aa078206bc58d01710356001806d18ae00f2033c1470015018e320891080c31904033403b8c8200ea008c06300210036030800c81a319042da40cf8c8211d2065c64108e1031e06e801080af0b6c02b40c382560032060c2cf002102fe06a8010817b2bdc00840bb82ae003204fc09f00210246048800c8013002400640b98c82416a05bc1b3002102ce16d91e081630b6c84340ada33a0042055cd0d002102a632084f8814b1904096409d90fe004204cc961001902569bc8010811f1904161408585b61cd2040c641263901fe49e801080fb1d1c00840798e16004203bc73b002101d68b8801080e30b6c83e406fa1160042035c2db209d01962f9801080bf199400640558cba003201fc627001900ce0b38010804f190431f40218cee003200fc1610021006e1338010800f0c6c008400380da000c057800700da000c032400787f201b400180550c0e19a4019818d282a062a001c06d07fe00840b08003000e0ffc036877e800f01f478540038de2144428b80030036505c0b0809d013601b41ff83fd09ae0b9400f80550362003412480271e5608cc11685b500c6021c003401f8006006c37884d7282a21ac2ce92e701f6017a00dc06d07fe010a001c3ff000601b4021400382c2027404d83f10006151403183210026026408e816308fe0742001c01f18ae0ffc03690630ac615942ce802700fa05cc00d809d013601b41ff83f107f608cc116821d00d60744001863f03f2015408a8171025208246f08f331e9a03ac780400388b6109408a918d0005007e62b83fd02c205fc072806d07f64abc01f845d00aa202400f824500f100fe0068249007d01ae2a186f10101019e87f865b00dd00ee98e803a80c70c8432640618cf64e8c004405d881a414402e40398cf200e2003c0071032032a02fc141050d00e632a800c802b056c031819d02ea017c090812301b612d42a28401207a20d2009c0610022017c26084bf096a12bc00980390029004e030801100be130425f84b5095e004c00ac1fb0989004e0318715005a031c009801500be12fc10d92970279004e0318715002a017c09091ed0025018e05b801480c3005405b82db00c61c54033854904ea0182033c21b002a017c25f8121203e20d2009c06b0026031a031c715002a017c09084bf23da02dc0318067018e01ae0168bcd035e0d72033c05f097e005405b80630e2a0192031c21b203e1cd2030c0df00c20b74031401580be048400a828f0e2a019c02f812123da01c4009835f08e236046e380bb00d633c2038c1570c1e02ba035c02d00ed019e02f81210246036c25a854500ce20d4200808480cf017c26084bf096a12bc38a85c30326006c03380c700c2018c01682dd098a07ec008406780be12bc4ea84b50982048c09087150036042c0728013042a086c3888835001a47b42a2808503f604cc00892bb05da416c070811102320402031cdc11af101866d78f01017a355a02fc0f50206239c3ca405d8a0a32dc2f4807080b7304460b86451835016645d801080931e64008402784d219cc0064023895e12fc005400180da000471c40058046009c00680130009008e0118a1a804f19040118483263a399a011c005043236640028215043639a45ea8bd71c3e008c2f7907d0026085c16d860f20e643fc1318e57031e399494a8e6b1c7619f402440239cce1e3462b8e650c86022a002ce2f0003007c000800511c605742f784530046416c30883df004d008e000815d11c600142c6859702ee05a41ce8184800b000400f802f000a238c124815d048a41f40068139022e05840488407088621340824001803e0014a12802300023e9c7338e45067201640178117284a115c2218c57001a1db40824059a84a315c8288c52800300140008c5720a208240b44027848a04240fc8116800300140008026805f14bc0a38556804f315c1048e4e8003007c00294250b7e19440129051045a08247258e4d1c3a0f8c000402384de0014a128027004a09ec5de81792825007e011801f004f315c0024023803e238c2f781d321fd007e120802f1c62007c70c81d51c0e09bc712802f003e38c470c81d51c0e09f471b827b20a237342c38e2c803f00bc00f826f00be016c00f802f004601740e19051101201640d481370171008e16d8dcd1c4a036414687630eca414413e871d1c5a01fc01380ec803f016c714802f03b2014400f829b053a389401182dd002207ec44b802b02d6038c00c401fa7b208a400f889711c606dc27c405f9c4a38a400882dd045238aa02dc02f04f60764028802d027e01da017c05f00b638c471381f5005e326a02dc4fb00b65094002405f80be075c72181db1c35017e71887371c4d00be27d802f00a201dca0a8599005e01440e181c904520224079801880b7016c1048e4503e239ba012c64b0049016e71e81f11c9d009633a800c8047396470681e71c55007e10a889702da238a008c0250166275c0088ac300be) (ReplayFast.packedGroup 5 0x944cb880b135a01bc5aa4005800a00940048003019600845a4801f1002265a00fc009057e3904183806f00810016001800d000a008c5aa801f004a04a40518114804b000c52b401f8006007c0118b5514ae0084001800d000a069c4cb800904a226b40374023803e008c001800d000a2d4400482511016069c00d40238006007c52b8003001a04a4002811500422d2400480030d9601d405080cd10022d0a010c00316a1007e001801f001a265c1c28b49008e280200fc003001200340028129030e04541538b5514ae065c04f400d8012000c219844f08aa115c006801f16922d544f5802f122a069c4cb83831401007e0018009089e03da006c0090006113c07b80090006115c2278b490012000c227824908aa10cc4f5802f054e069c4cb891516a20034970902114ad0036004800308aa1114227804f16850026004808b001900260018837006a01b40044007800e397200ec00316a9006e00189968033000c07b401580062802008c00316a200744cb400d800602ea005cb49000701b400580310022000c12280f90886114c00c80fe8007002c0018091002a003405340198006002c03480448023000c79d800f84820914073400b8006092400584551e75002e001800b0022003c828803c801f0054005800f0022193c8288226801f000c00a800b004a003c04480b3002200dc00f8233009608c411683f50806092460c8f37182e3b2c79380bd0a42111477f80d10526021c52f40118016000c1248015014e493c09a8025001e022411980b30462004400d80ab0031006e0018015014e014c0398067022a3d0c7a4864f1cd9002e0078249002a000c054840507ee029c038801b00a602d4010800b095a195403b80628043000c1248015001e1014053801b00a201340408455032a3a2c7968da909963b1c014808d27b9006e00780030492005420280a700560224040801908fe006c22a8bcd12f6063c078401b8bde003c038840501520054001801b001612b432a80770466012c013401b801e0054001847f00e217bc05484b7029a063c05680270071003e001801b0076115c22a84450a6a003c00a8081017217bc2cb8061011e31c4758875307a601ac063802d0042078c02980671409003e0018535003600ec22a8015017217bc2cb8061011e31c43a9802307ce00b41d6806b0042003c029809d00ce0452010c5350249006e00a800300b90056036801b01ae0054001802100d62172010c01b049214d400a8003013602cc02d80570085006e00a808b0006006c01080af007e02c200dc003012231c404240158066005406485350062002400d9425012a01e408a401b8012)) (q (ReplayFast.packedGroup 3 0x30400d400393d6004c001800100462a7400e400380020be401182a713d6004c01083eb25c2360a000c005001a0094009811b13d6002c0048021000e1b2c00e832b01f60b1c008814b0002000c09b400793d60024005807f00de004400d8041000d00264f5800b091e01244c6801b005e188400e4005800a00940b7809e8007000c0678008805f000c4c9402d8cb20022015c1f3001100a600480030149009e00191630011008e1238008803f1804004401780062d12009c003122900160108009057e0014128800d003e069c1ad815b002e0394009809305e240dc3bd877d22321cac57d938701a5007e004800304a2) (q (ReplayFast.packedGroup 2 0x160018001000a004c158810f00560052002c0050942005a002c4ed000a007435880030002263407d82d5003626a484b8058800b000c0008023001a03bc17d801b012e263400940038016000c00d89eb000a0a9c000835b017e004c01080e5010643da002c01d0006000401180050dd635ac4f58012800b) (ReplayFast.packedGroup 1 0x1000601b40118027003e3d22001c0270052000a000c0010031000e007806d1e9100060008003000a008401682f305f60be400e807d0035)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31695 : (runProg 6 (evenMask 217) (s31695,get4 s31695 0) p31695).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h62 h64 h78 h84 h85 h87 h90 h94 h126 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u21 := (R u85 Z1042 85)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s31695 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3863,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u22 Z1106 22),(R (R (R Z5395 u62 62) u84 84) u126 126),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1986,(R (R Z6400 u64 64) u128 128),Z1986,Z1986⟩,⟨(R u22 Z2750 22),(R (R Z7289 u64 64) u128 128),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),(R (R Z4613 u62 62) u126 126),(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨(R u90 Z1353 90),Z5709,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2175,Z6721,Z2175,Z2175⟩,⟨(R u113 Z2928 113),Z7406,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u90 Z501 90),Z5023,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1585,Z5779,Z1585,Z1585⟩,⟨(R u45 Z2310 45),Z6889,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3235 u64 64),(R (R Z7642 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R u78 Z721 78) u94 94),(R (R Z5275 u62 62) u126 126),(R (R u78 Z721 78) u94 94),(R (R u78 Z721 78) u94 94)⟩,⟨Z1784,Z5867,Z1784,Z1784⟩,⟨(R u49 Z2526 49),(R (R Z7026 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3619,(R (R Z7768 u64 64) u128 128),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4113 u62 62) u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 Z1181 87),(R Z5414 u84 84),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2022,Z6488,Z2022,Z2022⟩,⟨(R Z2813 u23 23),(R Z7315 u16 16),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨Z300,Z4925,Z300,Z300⟩,⟨Z1407,Z5727,Z1407,Z1407⟩,⟨(R u43 Z2223 43),(R Z6772 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2993 u126 126),(R Z7453 u94 94),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R u107 Z556 107),Z5042,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u87 Z1612 87),Z5799,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2328 109),(R Z6928 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3339,(R (R (R Z7659 u64 64) u94 94) u128 128),Z3339,Z3339⟩⟩,⟨⟨Z776,Z5303,Z776,Z776⟩,⟨Z1853,Z6062,Z1853,Z1853⟩,⟨Z2574,Z7078,Z2574,Z2574⟩,⟨Z3679,(R (R (R Z7790 u64 64) u94 94) u128 128),Z3679,Z3679⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z4308 u62 62) u84 84) u126 126),Z88,Z88⟩,⟨(R u22 (R u8 Z1213 8) 22),Z5665,(R u22 (R u8 Z1213 8) 22),(R u22 (R u8 Z1213 8) 22)⟩,⟨Z2057,(R Z6580 u94 94),Z2057,Z2057⟩,⟨Z2840,(R Z7355 u16 16),Z2840,Z2840⟩⟩,⟨⟨(R u8 Z359 8),(R Z4949 u84 84),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1433,Z5744,Z1433,Z1433⟩,⟨(R u107 Z2240 107),Z6819,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3047,(R (R Z7488 u64 64) u128 128),Z3047,Z3047⟩⟩,⟨⟨Z608,(R Z5197 u84 84),Z608,Z608⟩,⟨(R (R Z1650 u16 16) u64 64),Z5819,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6972,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3439,Z7680,Z3439,Z3439⟩⟩,⟨⟨(R (R (R Z932 u81 81) u84 84) u86 86),(R Z5358 u84 84),(R (R (R Z932 u81 81) u84 84) u86 86),(R (R (R Z932 u81 81) u84 84) u86 86)⟩,⟨Z1885,Z6186,Z1885,Z1885⟩,⟨Z2633,(R (R Z7151 u64 64) u128 128),Z2633,Z2633⟩,⟨Z3761,(R (R Z7826 u64 64) u128 128),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z141,Z4536,Z141,Z141⟩,⟨(R u90 Z1283 90),Z5692,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2081,Z6674,Z2081,Z2081⟩,⟨Z2870,(R Z7379 u16 16),Z2870,Z2870⟩⟩,⟨⟨(R u65 Z449 65),Z5004,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u85 Z1503 85),Z5761,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R u107 Z2272 107),(R (R (R Z6855 u64 64) u94 94) u128 128),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3103 u128 128),(R (R (R Z7538 u64 64) u94 94) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z5254,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1731,Z5847,Z1731,Z1731⟩,⟨(R u49 Z2505 49),Z6997,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3555,(R (R (R Z7740 u64 64) u94 94) u128 128),Z3555,Z3555⟩⟩,⟨⟨Z999,(R Z5376 u84 84),Z999,Z999⟩,⟨Z1953,Z6302,Z1953,Z1953⟩,⟨(R Z2678 u84 84),(R (R Z7237 u64 64) u128 128),(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3823,(R (R Z7847 u64 64) u128 128),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u22 Z1110 22),(R Z5400 u84 84),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z1990,(R Z6460 u94 94),Z1990,Z1990⟩,⟨(R Z2781 u126 126),(R Z7297 u16 16),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u85 (R u65 Z226 65) 85),Z4660,(R u85 (R u65 Z226 65) 85),(R u85 (R u65 Z226 65) 85)⟩,⟨(R (R u90 Z1358 90) u94 94),Z5714,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2201,Z6727,Z2201,Z2201⟩,⟨Z2949,Z7426,Z2949,Z2949⟩⟩,⟨⟨(R u90 Z505 90),(R (R Z5027 u62 62) u126 126),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u87 Z1600 87),Z5783,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2314 109),Z6897,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3255,Z7646,Z3255,Z3255⟩⟩,⟨⟨(R Z746 u16 16),Z5280,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u107 Z1815 107),(R (R Z5872 u62 62) u126 126),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2531 49),Z7032,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3635,(R Z7774 u94 94),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4216,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 (R u85 Z1185 85) 87),Z5653,(R u87 (R u85 Z1185 85) 87),(R u87 (R u85 Z1185 85) 87)⟩,⟨Z2043,Z6518,Z2043,Z2043⟩,⟨Z2818,(R (R Z7334 u16 16) u94 94),Z2818,Z2818⟩⟩,⟨⟨(R u8 Z309 8),Z4932,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1411,Z5731,Z1411,Z1411⟩,⟨(R u107 Z2227 107),Z6781,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u43 Z3007 43),(R (R (R Z7460 u64 64) u94 94) u128 128),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z565,Z5046,Z565,Z565⟩,⟨(R u87 Z1616 87),Z5804,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u45 Z2334 45),Z6936,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3394,Z7665,Z3394,Z3394⟩⟩,⟨⟨Z809,Z5307,Z809,Z809⟩,⟨Z1861,Z6078,Z1861,Z1861⟩,⟨(R u49 Z2588 49),Z7112,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3684,(R (R (R Z7795 u64 64) u94 94) u128 128),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4484,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u22 (R u8 Z1217 8) 22),(R (R Z5670 u62 62) u126 126),(R u22 (R u8 Z1217 8) 22),(R u22 (R u8 Z1217 8) 22)⟩,⟨Z2061,(R Z6594 u94 94),Z2061,Z2061⟩,⟨Z2846,(R (R Z7362 u16 16) u94 94),Z2846,Z2846⟩⟩,⟨⟨(R u8 Z366 8),Z4992,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u90 Z1443 90),(R (R Z5748 u62 62) u126 126),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u43 Z2244 43),Z6824,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3073 u64 64),Z7507,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z613,(R Z5201 u84 84),Z613,Z613⟩,⟨Z1659,(R (R Z5830 u62 62) u126 126),Z1659,Z1659⟩,⟨(R Z2456 u64 64),Z6976,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3464,(R (R Z7684 u64 64) u128 128),Z3464,Z3464⟩⟩,⟨⟨(R u87 Z980 87),(R Z5363 u84 84),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1889,(R Z6234 u16 16),Z1889,Z1889⟩,⟨Z2648,(R (R Z7169 u64 64) u128 128),Z2648,Z2648⟩,⟨Z3765,Z7833,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),(R (R Z4548 u62 62) u126 126),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1292,Z5697,Z1292,Z1292⟩,⟨Z2089,Z6694,Z2089,Z2089⟩,⟨Z2878,(R Z7385 u16 16),Z2878,Z2878⟩⟩,⟨⟨Z474,Z5008,Z474,Z474⟩,⟨(R u85 Z1510 85),(R (R Z5766 u62 62) u126 126),(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨(R u107 Z2276 107),Z6863,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u45 Z3119 45),Z7547,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u109 Z663 109),Z5258,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1756,Z5851,Z1756,Z1756⟩,⟨(R u113 Z2509 113),(R Z7003 u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3572,Z7748,Z3572,Z3572⟩⟩,⟨⟨Z1003,(R (R (R Z5380 u62 62) u84 84) u126 126),Z1003,Z1003⟩,⟨Z1962,(R Z6316 u94 94),Z1962,Z1962⟩,⟨(R u113 Z2708 113),Z7254,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3829,(R (R Z7852 u64 64) u128 128),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3883,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u22 Z1114 22),(R Z5405 u84 84),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1994,Z6470,Z1994,Z1994⟩,⟨(R (R Z2785 u86 86) u126 126),(R Z7301 u16 16),(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨(R u85 (R u65 Z239 65) 85),(R (R Z4704 u62 62) u126 126),(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,⟨Z1365,Z5718,Z1365,Z1365⟩,⟨Z2205,Z6736,Z2205,Z2205⟩,⟨(R (R Z2972 u26 26) u62 62),(R (R Z7433 u64 64) u128 128),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨(R u43 Z525 43),Z5032,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1604,(R (R Z5788 u62 62) u126 126),Z1604,Z1604⟩,⟨(R u109 Z2320 109),Z6913,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3262 u128 128),(R (R Z7651 u64 64) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z750,Z5284,Z750,Z750⟩,⟨(R u107 Z1828 107),(R (R Z6026 u64 64) u128 128),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2551 113),Z7043,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3649,(R Z7778 u94 94),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4240,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 (R u85 Z1189 85) 87),Z5657,(R u87 (R u85 Z1189 85) 87),(R u87 (R u85 Z1189 85) 87)⟩,⟨Z2048,Z6540,Z2048,Z2048⟩,⟨(R u87 Z2822 87),(R Z7338 u16 16),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u87 Z343 87),(R Z4941 u84 84),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1419,Z5735,Z1419,Z1419⟩,⟨(R u107 Z2232 107),Z6789,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3031 107),Z7474,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R Z587 u16 16),Z5050,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1625,(R (R Z5809 u62 62) u126 126),Z1625,Z1625⟩,⟨(R u109 Z2360 109),Z6941,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3412,Z7669,Z3412,Z3412⟩⟩,⟨⟨Z822,Z5311,Z822,Z822⟩,⟨Z1870,(R (R Z6098 u64 64) u128 128),Z1870,Z1870⟩,⟨(R u113 Z2604 113),(R Z7128 u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3716,Z7804,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4500,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u8 Z1221 8),(R (R Z5678 u62 62) u126 126),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2066,(R (R (R Z6600 u64 64) u94 94) u128 128),Z2066,Z2066⟩,⟨Z2853,(R (R Z7366 u16 16) u94 94),Z2853,Z2853⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4996,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u90 Z1451 90),(R (R Z5752 u62 62) u126 126),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u43 Z2248 43),Z6843,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3087,Z7525,Z3087,Z3087⟩⟩,⟨⟨Z617,(R Z5205 u84 84),Z617,Z617⟩,⟨(R (R Z1674 u94 94) u128 128),(R (R Z5835 u62 62) u126 126),(R (R Z1674 u94 94) u128 128),(R (R Z1674 u94 94) u128 128)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6980,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3489,(R (R Z7726 u64 64) u128 128),Z3489,Z3489⟩⟩,⟨⟨Z991,(R Z5368 u84 84),Z991,Z991⟩,⟨(R u45 Z1899 45),(R (R Z6258 u16 16) u94 94),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2660,(R (R Z7201 u64 64) u128 128),Z2660,Z2660⟩,⟨Z3793,Z7837,Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z165,Z4568,Z165,Z165⟩,⟨(R u90 Z1336 90),Z5701,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R Z2099 u72 72),(R (R Z6708 u64 64) u128 128),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R Z2887 u128 128),(R (R (R Z7391 u16 16) u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u78 Z486 78),Z5012,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1572,Z5770,Z1572,Z1572⟩,⟨(R u45 Z2298 45),(R (R Z6873 u64 64) u128 128),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u109 Z3147 109),Z7553,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u78 Z702 78),(R (R Z5266 u62 62) u126 126),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1772,(R (R Z5858 u62 62) u126 126),Z1772,Z1772⟩,⟨(R u113 Z2515 113),(R Z7007 u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3589,Z7755,Z3589,Z3589⟩⟩,⟨⟨Z1007,(R Z5384 u84 84),Z1007,Z1007⟩,⟨Z1973,Z6334,Z1973,Z1973⟩,⟨(R u113 Z2718 113),(R Z7260 u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z4076,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u87 (R u85 Z1177 85) 87),(R (R (R Z5410 u62 62) u84 84) u126 126),(R u87 (R u85 Z1177 85) 87),(R u87 (R u85 Z1177 85) 87)⟩,⟨Z2017,Z6480,Z2017,Z2017⟩,⟨Z2801,(R Z7308 u16 16),Z2801,Z2801⟩⟩,⟨⟨(R u22 (R u8 Z263 8) 22),(R (R Z4729 u62 62) u126 126),(R u22 (R u8 Z263 8) 22),(R u22 (R u8 Z263 8) 22)⟩,⟨Z1385,Z5722,Z1385,Z1385⟩,⟨(R u43 Z2214 43),(R Z6764 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2986,Z7447,Z2986,Z2986⟩⟩,⟨⟨(R u107 Z547 107),Z5038,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1608,Z5793,Z1608,Z1608⟩,⟨(R u109 Z2324 109),(R Z6922 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3324,(R Z7655 u94 94),Z3324,Z3324⟩⟩,⟨⟨Z772,Z5293,Z772,Z772⟩,⟨Z1843,Z6046,Z1843,Z1843⟩,⟨(R u113 Z2555 113),(R Z7062 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3656,(R Z7785 u94 94),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4272 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z1194 87),(R (R Z5661 u62 62) u126 126),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u8 Z2053 8),(R (R Z6568 u64 64) u128 128),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R u87 Z2831 87),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R Z348 u72 72),(R Z4945 u84 84),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1423,Z5739,Z1423,Z1423⟩,⟨(R u107 Z2236 107),(R Z6797 u94 94),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u107 Z3041 107),(R (R Z7482 u64 64) u128 128),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z596,(R (R Z5054 u62 62) u126 126),Z596,Z596⟩,⟨Z1636,(R (R Z5814 u62 62) u126 126),Z1636,Z1636⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6949,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3433,Z7675,Z3433,Z3433⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5354 u84 84),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1881,Z6132,Z1881,Z1881⟩,⟨(R u113 Z2616 113),(R (R Z7136 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3756,(R (R Z7811 u64 64) u128 128),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4512,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1275 u26 26),Z5688,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2076,(R (R Z6628 u64 64) u128 128),Z2076,Z2076⟩,⟨(R Z2865 u64 64),(R Z7372 u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z5000 u62 62) u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1464 u84 84),Z5756,(R Z1464 u84 84),(R Z1464 u84 84)⟩,⟨(R u43 Z2252 43),(R Z6849 u94 94),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R Z3099 u128 128),(R Z7531 u94 94),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u45 Z634 45),Z5248,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5841 u62 62) u126 126),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R Z2484 u128 128),(R Z6992 u94 94),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3505,(R Z7736 u94 94),Z3505,Z3505⟩⟩,⟨⟨Z995,(R Z5372 u84 84),Z995,Z995⟩,⟨(R u109 Z1930 109),(R Z6278 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2668,Z7228,Z2668,Z2668⟩,⟨Z3811,(R (R Z7841 u64 64) u128 128),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4588,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u90 Z1343 90),(R (R Z5705 u62 62) u126 126),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6715 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2891 u128 128),Z7399,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u78 Z496 78),Z5018,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1578,Z5774,Z1578,Z1578⟩,⟨(R u45 Z2306 45),(R (R Z6882 u64 64) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3211,(R (R Z7563 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u78 Z715 78),Z5270,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1779,Z5863,Z1779,Z1779⟩,⟨Z2522,(R (R Z7015 u64 64) u128 128),Z2522,Z2522⟩,⟨Z3615,(R (R Z7762 u64 64) u128 128),Z3615,Z3615⟩⟩,⟨⟨Z1015,(R Z5389 u84 84),Z1015,Z1015⟩,⟨Z1981,Z6356,Z1981,Z1981⟩,⟨(R u113 (R u85 Z2726 85) 113),(R (R Z7271 u64 64) u128 128),(R u113 (R u85 Z2726 85) 113),(R u113 (R u85 Z2726 85) 113)⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3864,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u22 Z1107 22),(R Z5396 u84 84),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1987,Z6454,Z1987,Z1987⟩,⟨(R Z2755 u62 62),(R (R Z7291 u64 64) u128 128),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R Z218 u21 21),(R (R Z4615 u62 62) u126 126),(R Z218 u21 21),(R Z218 u21 21)⟩,⟨(R (R u90 Z1354 90) u94 94),Z5710,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2176,(R Z6722 u94 94),Z2176,Z2176⟩,⟨(R u113 Z2937 113),(R (R Z7410 u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z5024,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1588,Z5780,Z1588,Z1588⟩,⟨(R u45 Z2311 45),Z6891,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3236 u64 64),(R Z7643 u94 94),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R (R u78 Z722 78) u94 94),Z5276,(R (R u78 Z722 78) u94 94),(R (R u78 Z722 78) u94 94)⟩,⟨(R u43 Z1789 43),(R (R Z5868 u62 62) u126 126),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2528 49),Z7027,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3620,(R Z7769 u94 94),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4115 u62 62) u126 126),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 Z1182 87),(R (R (R Z5415 u62 62) u84 84) u126 126),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2026,(R (R Z6490 u64 64) u128 128),Z2026,Z2026⟩,⟨Z2815,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R u8 Z302 8),Z4927,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1408,Z5728,Z1408,Z1408⟩,⟨(R u43 Z2224 43),(R Z6774 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2999,(R Z7455 u94 94),Z2999,Z2999⟩⟩,⟨⟨(R u107 Z557 107),Z5043,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u87 Z1613 87),(R (R Z5800 u62 62) u126 126),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨Z2329,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2329,Z2329⟩,⟨Z3359,Z7661,Z3359,Z3359⟩⟩,⟨⟨(R u78 Z804 78),Z5304,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1856,(R Z6066 u94 94),Z1856,Z1856⟩,⟨(R u49 Z2576 49),(R (R Z7081 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3680,(R Z7791 u94 94),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4312 u84 84),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u22 Z1214 22),Z5666,(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨(R u8 Z2058 8),(R Z6582 u94 94),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2841,(R Z7357 u16 16),Z2841,Z2841⟩⟩,⟨⟨(R u8 Z360 8),(R (R (R Z4950 u62 62) u84 84) u126 126),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R Z1435 u26 26),(R (R Z5745 u62 62) u126 126),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u107 Z2241 107),(R Z6820 u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3052,Z7502,Z3052,Z3052⟩⟩,⟨⟨Z609,(R Z5198 u84 84),Z609,Z609⟩,⟨(R (R Z1651 u16 16) u64 64),(R (R Z5821 u62 62) u126 126),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6973 u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3460,(R (R Z7681 u64 64) u128 128),Z3460,Z3460⟩⟩,⟨⟨(R Z959 u23 23),(R Z5359 u84 84),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1886,Z6188,Z1886,Z1886⟩,⟨Z2645,(R (R Z7157 u64 64) u128 128),Z2645,Z2645⟩,⟨Z3762,(R (R Z7829 u64 64) u128 128),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z4540,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R u90 Z1284 90),Z5693,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2083,(R (R Z6686 u64 64) u128 128),Z2083,Z2083⟩,⟨Z2872,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨Z455,Z5005,Z455,Z455⟩,⟨(R u85 Z1506 85),Z5763,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u107 Z2273 107),Z6856,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3104 u128 128),Z7539,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u109 Z657 109),Z5255,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1742,(R (R Z5848 u62 62) u126 126),Z1742,Z1742⟩,⟨(R u113 Z2506 113),(R (R Z7000 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3559,Z7741,Z3559,Z3559⟩⟩,⟨⟨Z1000,(R Z5377 u84 84),Z1000,Z1000⟩,⟨Z1955,Z6304,Z1955,Z1955⟩,⟨(R Z2679 u84 84),(R Z7248 u94 94),(R Z2679 u84 84),(R Z2679 u84 84)⟩,⟨Z3824,(R (R Z7848 u64 64) u128 128),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3880,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u22 Z1111 22),(R (R (R Z5401 u62 62) u84 84) u126 126),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1991,Z6464,Z1991,Z1991⟩,⟨(R (R Z2782 u86 86) u126 126),(R (R Z7298 u16 16) u94 94),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨(R u65 Z227 65),Z4664,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R u90 Z1359 90) u94 94),(R (R Z5715 u62 62) u126 126),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2202,Z6729,Z2202,Z2202⟩,⟨Z2960,Z7428,Z2960,Z2960⟩⟩,⟨⟨Z512,Z5028,Z512,Z512⟩,⟨Z1601,(R (R Z5784 u62 62) u126 126),Z1601,Z1601⟩,⟨(R u109 Z2315 109),(R (R Z6900 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3258 u128 128),Z7647,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z747 u16 16),Z5281,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u107 Z1818 107),Z5972,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2532 49),(R (R Z7033 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3637,(R (R (R Z7775 u64 64) u94 94) u128 128),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4220,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 (R u85 Z1186 85) 87),Z5654,(R u87 (R u85 Z1186 85) 87),(R u87 (R u85 Z1186 85) 87)⟩,⟨Z2044,(R Z6534 u94 94),Z2044,Z2044⟩,⟨Z2819,(R Z7335 u16 16),Z2819,Z2819⟩⟩,⟨⟨(R u87 Z340 87),(R (R Z4935 u62 62) u126 126),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1412,Z5732,Z1412,Z1412⟩,⟨(R u107 Z2228 107),Z6783,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u43 Z3009 43),Z7464,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z567,Z5047,Z567,Z567⟩,⟨Z1617,(R (R Z5805 u62 62) u126 126),Z1617,Z1617⟩,⟨(R u109 Z2356 109),(R Z6937 u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3395,(R (R Z7666 u64 64) u128 128),Z3395,Z3395⟩⟩,⟨⟨(R u78 Z815 78),(R (R Z5308 u62 62) u126 126),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1862,Z6082,Z1862,Z1862⟩,⟨(R u49 Z2591 49),Z7116,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3688,(R (R (R Z7796 u64 64) u94 94) u128 128),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4492,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u8 Z1218 8),Z5671,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u8 Z2062 8),(R (R (R Z6597 u64 64) u94 94) u128 128),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2847,(R (R Z7363 u16 16) u94 94),Z2847,Z2847⟩⟩,⟨⟨(R u8 Z369 8),Z4993,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1445,Z5749,Z1445,Z1445⟩,⟨(R u43 Z2245 43),Z6825,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z3075 u64 64),Z7508,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z614,(R Z5202 u84 84),Z614,Z614⟩,⟨Z1668,Z5831,Z1668,Z1668⟩,⟨(R Z2457 u16 16),Z6977,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3465,(R (R Z7686 u64 64) u128 128),Z3465,Z3465⟩⟩,⟨⟨(R u87 Z981 87),(R Z5364 u84 84),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1890,(R Z6236 u16 16),Z1890,Z1890⟩,⟨Z2650,(R (R Z7171 u64 64) u128 128),Z2650,Z2650⟩,⟨Z3767,Z7834,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4552,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1293,Z5698,Z1293,Z1293⟩,⟨Z2092,Z6696,Z2092,Z2092⟩,⟨Z2879,(R Z7386 u16 16),Z2879,Z2879⟩⟩,⟨⟨(R Z483 u26 26),Z5009,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R Z1515 u94 94),Z5767,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2277 107),(R (R Z6868 u64 64) u128 128),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u45 Z3121 45),Z7549,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u109 Z664 109),Z5259,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1768,(R (R Z5852 u62 62) u126 126),Z1768,Z1768⟩,⟨(R u113 Z2511 113),(R Z7004 u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3575,Z7751,Z3575,Z3575⟩⟩,⟨⟨Z1004,(R Z5381 u84 84),Z1004,Z1004⟩,⟨Z1965,Z6320,Z1965,Z1965⟩,⟨(R u113 Z2712 113),(R (R Z7256 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3884,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u22 Z1115 22),(R (R (R Z5406 u62 62) u84 84) u126 126),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z1995,Z6472,Z1995,Z1995⟩,⟨(R (R Z2786 u86 86) u126 126),(R Z7302 u16 16),(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩⟩,⟨⟨Z247,(R (R Z4716 u62 62) u126 126),Z247,Z247⟩,⟨Z1371,Z5719,Z1371,Z1371⟩,⟨Z2206,(R (R Z6747 u64 64) u128 128),Z2206,Z2206⟩,⟨Z2975,(R (R Z7443 u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨(R u43 Z531 43),Z5033,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1605,Z5789,Z1605,Z1605⟩,⟨(R u109 Z2321 109),(R (R Z6916 u64 64) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3263,(R Z7652 u94 94),Z3263,Z3263⟩⟩,⟨⟨Z755,Z5287,Z755,Z755⟩,⟨(R u107 Z1830 107),(R (R Z6028 u64 64) u128 128),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2552 113),(R Z7053 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3651,(R Z7780 u94 94),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4248 u62 62) u126 126),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 (R u85 Z1190 85) 87),Z5658,(R u87 (R u85 Z1190 85) 87),(R u87 (R u85 Z1190 85) 87)⟩,⟨Z2049,Z6552,Z2049,Z2049⟩,⟨(R u87 Z2823 87),(R Z7339 u16 16),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z344,(R Z4942 u84 84),Z344,Z344⟩,⟨Z1420,(R (R Z5736 u62 62) u126 126),Z1420,Z1420⟩,⟨(R u107 Z2233 107),(R (R Z6792 u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3033 107),Z7475,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z588 u16 16),Z5051,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1626,Z5811,Z1626,Z1626⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6942,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3417,(R (R Z7672 u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨(R Z828 u72 72),(R (R Z5312 u62 62) u126 126),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1873,(R Z6108 u16 16),Z1873,Z1873⟩,⟨(R u113 Z2605 113),Z7130,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3719,(R (R Z7807 u64 64) u128 128),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4505 u62 62) u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1236 87),Z5679,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u8 Z2067 8),Z6606,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2856,(R (R (R (R Z7369 u16 16) u64 64) u94 94) u128 128),Z2856,Z2856⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z4997,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R u90 Z1452 90),Z5753,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u43 Z2249 43),Z6844,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3092,Z7526,Z3092,Z3092⟩⟩,⟨⟨Z618,(R (R (R Z5206 u62 62) u84 84) u126 126),Z618,Z618⟩,⟨(R (R Z1675 u94 94) u128 128),Z5836,(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨Z2479,(R (R Z6981 u64 64) u128 128),Z2479,Z2479⟩,⟨Z3496,(R Z7733 u94 94),Z3496,Z3496⟩⟩,⟨⟨Z992,(R Z5369 u84 84),Z992,Z992⟩,⟨(R u109 Z1918 109),(R (R Z6260 u16 16) u94 94),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2662,(R Z7206 u94 94),Z2662,Z2662⟩,⟨Z3794,Z7838,Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z176,Z4572,Z176,Z176⟩,⟨(R u90 Z1337 90),Z5702,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R Z2100 u72 72),(R (R Z6710 u64 64) u128 128),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R Z2888 u128 128),(R (R (R Z7394 u16 16) u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u90 Z488 90),Z5013,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1573,Z5771,Z1573,Z1573⟩,⟨(R u45 Z2299 45),Z6874,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 Z3150 109),Z7555,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u78 Z708 78),Z5267,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1774,Z5859,Z1774,Z1774⟩,⟨(R u113 Z2516 113),(R (R (R Z7008 u64 64) u94 94) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3598,Z7757,Z3598,Z3598⟩⟩,⟨⟨Z1008,(R Z5385 u84 84),Z1008,Z1008⟩,⟨Z1975,Z6336,Z1975,Z1975⟩,⟨(R u113 Z2719 113),(R Z7261 u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4080,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u87 (R u85 Z1178 85) 87),(R Z5411 u84 84),(R u87 (R u85 Z1178 85) 87),(R u87 (R u85 Z1178 85) 87)⟩,⟨Z2018,Z6482,Z2018,Z2018⟩,⟨Z2804,(R Z7310 u16 16),Z2804,Z2804⟩⟩,⟨⟨(R u78 Z282 78),(R (R Z4731 u62 62) u126 126),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1388,(R (R Z5723 u62 62) u126 126),Z1388,Z1388⟩,⟨(R u43 Z2218 43),(R Z6767 u16 16),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u90 Z2987 90),Z7448,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u107 Z548 107),Z5039,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u87 Z1609 87),(R (R Z5794 u62 62) u126 126),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 Z2325 109),(R (R Z6923 u16 16) u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3325,(R Z7656 u94 94),Z3325,Z3325⟩⟩,⟨⟨Z773,(R (R Z5296 u62 62) u126 126),Z773,Z773⟩,⟨Z1847,Z6054,Z1847,Z1847⟩,⟨(R u113 Z2556 113),(R Z7064 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3671,(R (R (R Z7786 u64 64) u94 94) u128 128),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4280 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z1199 87),Z5662,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2054,(R Z6572 u94 94),Z2054,Z2054⟩,⟨(R u87 Z2832 87),(R Z7347 u16 16),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u8 Z354 8),(R Z4946 u84 84),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1430,(R (R Z5741 u62 62) u126 126),Z1430,Z1430⟩,⟨(R u107 Z2237 107),Z6801,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u107 Z3042 107),Z7483,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z599,Z5055,Z599,Z599⟩,⟨(R Z1647 u64 64),Z5815,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6950 u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3434,(R (R Z7677 u64 64) u128 128),Z3434,Z3434⟩⟩,⟨⟨Z883,(R Z5355 u84 84),Z883,Z883⟩,⟨Z1882,Z6154,Z1882,Z1882⟩,⟨(R u113 Z2617 113),(R Z7141 u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3758,(R (R Z7814 u64 64) u128 128),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4516,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1276 u26 26),Z5689,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2077,Z6648,Z2077,Z2077⟩,⟨(R Z2866 u64 64),(R Z7373 u16 16),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u65 Z434 65),Z5001,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1466,Z5758,Z1466,Z1466⟩,⟨(R u107 Z2269 107),(R Z6851 u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z3100 u128 128),(R Z7532 u94 94),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z5249,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5843,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2485 u128 128),Z6994,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3506,(R Z7737 u94 94),Z3506,Z3506⟩⟩,⟨⟨Z996,(R Z5373 u84 84),Z996,Z996⟩,⟨(R u109 Z1931 109),(R Z6280 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2671,(R Z7229 u94 94),Z2671,Z2671⟩,⟨Z3813,(R (R Z7842 u64 64) u128 128),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z4592,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u90 Z1347 90),Z5706,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6716,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2892 u128 128),Z7401,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R (R Z5019 u62 62) u126 126),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1579,Z5776,Z1579,Z1579⟩,⟨(R u45 Z2307 45),(R (R Z6883 u64 64) u128 128),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3226,(R (R Z7566 u64 64) u128 128),Z3226,Z3226⟩⟩,⟨⟨(R (R u78 Z718 78) u94 94),Z5271,(R (R u78 Z718 78) u94 94),(R (R u78 Z718 78) u94 94)⟩,⟨Z1780,(R (R Z5864 u62 62) u126 126),Z1780,Z1780⟩,⟨(R u49 Z2523 49),Z7018,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3616,(R (R Z7765 u64 64) u128 128),Z3616,Z3616⟩⟩,⟨⟨(R u87 (R u85 Z1082 85) 87),(R Z5392 u84 84),(R u87 (R u85 Z1082 85) 87),(R u87 (R u85 Z1082 85) 87)⟩,⟨Z1982,Z6364,Z1982,Z1982⟩,⟨Z2734,(R (R Z7277 u64 64) u128 128),Z2734,Z2734⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3866,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u22 Z1108 22),(R Z5398 u84 84),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1988,Z6456,Z1988,Z1988⟩,⟨Z2763,(R Z7293 u16 16),Z2763,Z2763⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4616 u62 62) u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R u90 Z1355 90) u94 94),Z5711,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2177,Z6723,Z2177,Z2177⟩,⟨Z2942,Z7424,Z2942,Z2942⟩⟩,⟨⟨(R u78 Z503 78),Z5025,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1591,(R (R Z5781 u62 62) u126 126),Z1591,Z1591⟩,⟨(R u45 Z2312 45),(R Z6892 u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3237,Z7644,Z3237,Z3237⟩⟩,⟨⟨(R (R u78 Z723 78) u94 94),Z5277,(R (R u78 Z723 78) u94 94),(R (R u78 Z723 78) u94 94)⟩,⟨(R u43 Z1792 43),(R (R Z5869 u62 62) u126 126),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2529 49),(R (R Z7030 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3632,(R Z7771 u94 94),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4116 u62 62) u126 126),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 Z1183 87),(R Z5416 u84 84),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2028,(R (R Z6492 u64 64) u128 128),Z2028,Z2028⟩,⟨Z2816,(R Z7332 u16 16),Z2816,Z2816⟩⟩,⟨⟨(R u8 Z304 8),Z4928,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨Z1409,Z5729,Z1409,Z1409⟩,⟨(R u43 Z2225 43),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u43 Z3002 43),(R Z7456 u94 94),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u107 Z558 107),Z5044,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1614,Z5801,Z1614,Z1614⟩,⟨(R u45 Z2330 45),Z6932,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3366,Z7662,Z3366,Z3366⟩⟩,⟨⟨(R u78 Z806 78),(R (R Z5305 u62 62) u126 126),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1858,(R Z6068 u94 94),Z1858,Z1858⟩,⟨(R u49 Z2578 49),Z7088,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3682,(R Z7792 u94 94),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4472,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u22 (R u8 Z1215 8) 22),Z5667,(R u22 (R u8 Z1215 8) 22),(R u22 (R u8 Z1215 8) 22)⟩,⟨(R u8 Z2059 8),(R Z6586 u94 94),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2843,(R Z7358 u16 16),Z2843,Z2843⟩⟩,⟨⟨(R u8 Z363 8),(R Z4951 u84 84),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u90 Z1440 90),Z5746,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨Z2242,Z6822,Z2242,Z2242⟩,⟨Z3061,(R Z7503 u94 94),Z3061,Z3061⟩⟩,⟨⟨Z611,(R Z5199 u84 84),Z611,Z611⟩,⟨Z1656,(R (R Z5826 u62 62) u126 126),Z1656,Z1656⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6974,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3462,Z7682,Z3462,Z3462⟩⟩,⟨⟨(R Z962 u23 23),(R Z5360 u84 84),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1887,(R Z6198 u94 94),Z1887,Z1887⟩,⟨Z2646,Z7159,Z2646,Z2646⟩,⟨Z3763,(R (R Z7831 u64 64) u128 128),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),(R (R Z4545 u62 62) u126 126),(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R u90 Z1286 90),Z5694,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2086,(R (R Z6688 u64 64) u128 128),Z2086,Z2086⟩,⟨Z2873,(R Z7383 u16 16),Z2873,Z2873⟩⟩,⟨⟨Z459,Z5006,Z459,Z459⟩,⟨(R u85 Z1507 85),Z5764,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u107 Z2274 107),Z6859,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3105,Z7542,Z3105,Z3105⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z5256 u62 62) u126 126),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1754,Z5849,Z1754,Z1754⟩,⟨(R u113 Z2507 113),(R Z7001 u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3560,Z7744,Z3560,Z3560⟩⟩,⟨⟨Z1001,(R Z5378 u84 84),Z1001,Z1001⟩,⟨Z1956,Z6312,Z1956,Z1956⟩,⟨(R Z2680 u84 84),Z7251,(R Z2680 u84 84),(R Z2680 u84 84)⟩,⟨Z3825,(R (R Z7850 u64 64) u128 128),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3881,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u22 Z1112 22),(R Z5402 u84 84),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1992,Z6466,Z1992,Z1992⟩,⟨(R Z2783 u86 86),(R Z7299 u16 16),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R u85 (R u65 Z232 65) 85),(R (R Z4668 u62 62) u126 126),(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,⟨Z1360,Z5716,Z1360,Z1360⟩,⟨Z2203,(R (R Z6730 u64 64) u128 128),Z2203,Z2203⟩,⟨(R Z2970 u26 26),Z7429,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u43 Z519 43),Z5029,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1602,(R (R Z5786 u62 62) u126 126),Z1602,Z1602⟩,⟨(R u109 Z2316 109),Z6905,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3260 u128 128),Z7648,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z748 u16 16),Z5282,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u107 Z1819 107),Z5976,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2549 113),(R (R Z7036 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3639,(R Z7776 u94 94),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4232,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 (R u85 Z1187 85) 87),Z5655,(R u87 (R u85 Z1187 85) 87),(R u87 (R u85 Z1187 85) 87)⟩,⟨Z2046,(R Z6536 u94 94),Z2046,Z2046⟩,⟨(R u87 Z2820 87),(R Z7336 u16 16),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z341,Z4936,Z341,Z341⟩,⟨Z1413,Z5733,Z1413,Z1413⟩,⟨(R u107 Z2229 107),(R Z6784 u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u43 Z3018 43),(R (R Z7467 u64 64) u128 128),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z579,Z5048,Z579,Z579⟩,⟨(R u87 Z1618 87),Z5807,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2357 109),Z6938,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3397,Z7667,Z3397,Z3397⟩⟩,⟨⟨(R u78 Z816 78),Z5309,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1863,Z6086,Z1863,Z1863⟩,⟨(R u113 Z2602 113),(R (R Z7117 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3708,Z7798,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4497,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1219,Z5674,Z1219,Z1219⟩,⟨(R u8 Z2064 8),(R (R (R Z6598 u64 64) u94 94) u128 128),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2850,(R (R Z7364 u16 16) u94 94),Z2850,Z2850⟩⟩,⟨⟨(R u8 Z372 8),Z4994,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1446,(R (R Z5750 u62 62) u126 126),Z1446,Z1446⟩,⟨(R u43 Z2246 43),(R (R Z6828 u64 64) u128 128),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z3077 u64 64),(R (R Z7511 u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z615,(R Z5203 u84 84),Z615,Z615⟩,⟨(R Z1672 u94 94),(R (R Z5833 u62 62) u126 126),(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6978,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3467,(R (R Z7687 u64 64) u128 128),Z3467,Z3467⟩⟩,⟨⟨(R (R Z986 u81 81) u84 84),(R Z5366 u84 84),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R u45 Z1892 45),(R Z6248 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2651,(R Z7176 u16 16),Z2651,Z2651⟩,⟨Z3771,Z7835,Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4556,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R Z1306 u81 81),Z5699,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R Z2097 u72 72),(R (R Z6698 u64 64) u128 128),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2882,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R Z5010 u62 62) u126 126),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u22 Z1521 22),Z5768,(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u107 Z2278 107),Z6869,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u109 Z3143 109),(R (R Z7551 u64 64) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u78 Z698 78),Z5263,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1769,Z5854,Z1769,Z1769⟩,⟨(R u113 Z2512 113),(R Z7005 u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3578,Z7752,Z3578,Z3578⟩⟩,⟨⟨Z1005,(R Z5382 u84 84),Z1005,Z1005⟩,⟨Z1967,Z6328,Z1967,Z1967⟩,⟨(R u113 Z2713 113),(R Z7257 u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3885,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u87 (R u85 Z1175 85) 87),(R Z5407 u84 84),(R u87 (R u85 Z1175 85) 87),(R u87 (R u85 Z1175 85) 87)⟩,⟨Z1996,Z6476,Z1996,Z1996⟩,⟨Z2787,(R Z7303 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R u22 (R u8 Z250 8) 22),Z4720,(R u22 (R u8 Z250 8) 22),(R u22 (R u8 Z250 8) 22)⟩,⟨Z1383,Z5720,Z1383,Z1383⟩,⟨(R u43 Z2212 43),(R Z6755 u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u90 Z2976 90),(R Z7444 u94 94),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z5034 u62 62) u126 126),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u87 Z1606 87),Z5791,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2322 109),(R Z6917 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3317,(R Z7653 u94 94),Z3317,Z3317⟩⟩,⟨⟨Z756,Z5289,Z756,Z756⟩,⟨Z1833,Z6042,Z1833,Z1833⟩,⟨(R u113 Z2553 113),(R Z7056 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3653,(R (R (R Z7781 u64 64) u94 94) u128 128),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4252,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u87 Z1192 87),Z5659,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2050,Z6554,Z2050,Z2050⟩,⟨(R u87 Z2828 87),(R Z7340 u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u87 Z345 87),(R Z4943 u84 84),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1421,Z5737,Z1421,Z1421⟩,⟨(R u107 Z2234 107),Z6794,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3035 107),(R (R Z7478 u64 64) u128 128),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z5052 u62 62) u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1627,(R (R Z5812 u62 62) u126 126),Z1627,Z1627⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6943,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3418,Z7673,Z3418,Z3418⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5352 u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1876,Z6116,Z1876,Z1876⟩,⟨(R u113 Z2612 113),Z7133,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3722,Z7808,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4507 u62 62) u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u86 86),Z5682,(R (R (R Z1253 u72 72) u84 84) u86 86),(R (R (R Z1253 u72 72) u84 84) u86 86)⟩,⟨(R u8 Z2068 8),Z6614,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2859,(R Z7370 u16 16),Z2859,Z2859⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4998,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u90 Z1455 90),Z5754,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u43 Z2250 43),(R (R Z6847 u64 64) u128 128),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3093,Z7527,Z3093,Z3093⟩⟩,⟨⟨(R u45 Z631 45),(R Z5207 u84 84),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R (R Z1677 u94 94) u128 128),(R (R Z5837 u62 62) u126 126),(R (R Z1677 u94 94) u128 128),(R (R Z1677 u94 94) u128 128)⟩,⟨(R Z2482 u128 128),(R Z6983 u94 94),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3498,(R Z7734 u94 94),Z3498,Z3498⟩⟩,⟨⟨Z993,(R Z5370 u84 84),Z993,Z993⟩,⟨(R u109 Z1924 109),(R Z6270 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2665,Z7209,Z2665,Z2665⟩,⟨Z3800,(R (R Z7839 u64 64) u128 128),Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z182,Z4576,Z182,Z182⟩,⟨(R u90 Z1341 90),(R (R Z5703 u62 62) u126 126),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R Z2101 u72 72),Z6713,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2889,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2889,Z2889⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z5014,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1575,(R (R Z5772 u62 62) u126 126),Z1575,Z1575⟩,⟨(R u45 Z2300 45),(R (R Z6877 u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u109 Z3151 109),(R (R Z7556 u64 64) u128 128),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u78 Z710 78),Z5268,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1775,(R (R Z5860 u62 62) u126 126),Z1775,Z1775⟩,⟨(R u113 Z2518 113),Z7010,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3613,(R (R Z7758 u64 64) u128 128),Z3613,Z3613⟩⟩,⟨⟨Z1009,(R Z5387 u84 84),Z1009,Z1009⟩,⟨Z1976,(R (R Z6346 u64 64) u128 128),Z1976,Z1976⟩,⟨(R u113 (R u85 Z2720 85) 113),(R (R (R Z7264 u64 64) u94 94) u128 128),(R u113 (R u85 Z2720 85) 113),(R u113 (R u85 Z2720 85) 113)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4084,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 Z1179 87),(R Z5412 u84 84),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2020,Z6484,Z2020,Z2020⟩,⟨(R Z2809 u23 23),(R (R Z7311 u16 16) u94 94),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u78 Z291 78),(R (R Z4732 u62 62) u126 126),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1391,Z5724,Z1391,Z1391⟩,⟨(R u43 Z2221 43),(R Z6769 u16 16),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u90 Z2988 90),Z7449,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z5040 u62 62) u126 126),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1610,Z5795,Z1610,Z1610⟩,⟨(R u109 Z2326 109),(R Z6924 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3326,(R Z7657 u94 94),Z3326,Z3326⟩⟩,⟨⟨Z774,Z5297,Z774,Z774⟩,⟨Z1849,Z6056,Z1849,Z1849⟩,⟨(R u113 Z2557 113),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3672,(R Z7787 u94 94),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4296 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1201,Z5663,Z1201,Z1201⟩,⟨Z2055,(R Z6574 u94 94),Z2055,Z2055⟩,⟨(R u87 Z2833 87),(R (R Z7353 u16 16) u94 94),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u8 Z356 8),(R Z4947 u84 84),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1431,Z5742,Z1431,Z1431⟩,⟨(R u107 Z2238 107),Z6802,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3044 107),(R (R Z7485 u64 64) u128 128),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z602,(R (R Z5056 u62 62) u126 126),Z602,Z602⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R Z5816 u62 62) u126 126),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6955,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3436,Z7678,Z3436,Z3436⟩⟩,⟨⟨(R Z907 u26 26),(R Z5356 u84 84),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1883,Z6160,Z1883,Z1883⟩,⟨Z2626,(R Z7143 u94 94),Z2626,Z2626⟩,⟨Z3759,(R (R Z7817 u64 64) u128 128),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4520,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1279 u26 26),Z5690,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2078,(R (R Z6650 u64 64) u128 128),Z2078,Z2078⟩,⟨Z2867,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R u65 Z440 65),Z5002,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1467,(R (R Z5759 u62 62) u126 126),Z1467,Z1467⟩,⟨(R u107 Z2270 107),(R Z6852 u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3101 u128 128),(R Z7534 u94 94),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z5251,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5845 u62 62) u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2486 u128 128),Z6995,(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3512,(R Z7738 u94 94),Z3512,Z3512⟩⟩,⟨⟨Z997,(R Z5374 u84 84),Z997,Z997⟩,⟨Z1939,(R (R (R Z6292 u16 16) u64 64) u128 128),Z1939,Z1939⟩,⟨Z2675,Z7233,Z2675,Z2675⟩,⟨Z3816,Z7843,Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4600,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u90 Z1348 90),(R (R Z5707 u62 62) u126 126),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6719,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u49 Z2902 49),(R Z7402 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u78 Z498 78),Z5021,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1582,(R (R Z5777 u62 62) u126 126),Z1582,Z1582⟩,⟨(R u45 Z2308 45),(R Z6885 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3232 u64 64),(R Z7634 u94 94),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u78 Z719 78),Z5272,(R u78 Z719 78),(R u78 Z719 78)⟩,⟨Z1781,Z5865,Z1781,Z1781⟩,⟨(R u49 Z2524 49),(R (R Z7021 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3617,Z7766,Z3617,Z3617⟩⟩,⟨⟨(R u87 (R u85 Z1083 85) 87),(R Z5393 u84 84),(R u87 (R u85 Z1083 85) 87),(R u87 (R u85 Z1083 85) 87)⟩,⟨Z1984,(R Z6366 u94 94),Z1984,Z1984⟩,⟨Z2737,(R (R Z7282 u64 64) u128 128),Z2737,Z2737⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3868,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u22 Z1109 22),(R Z5399 u84 84),(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨Z1989,(R Z6458 u94 94),Z1989,Z1989⟩,⟨Z2772,(R Z7295 u16 16),Z2772,Z2772⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4644 u62 62) u126 126),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R u90 Z1356 90) u94 94),Z5712,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2178,Z6724,Z2178,Z2178⟩,⟨Z2946,(R Z7425 u94 94),Z2946,Z2946⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z5026,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1599,Z5782,Z1599,Z1599⟩,⟨(R u109 Z2313 109),Z6895,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3248,Z7645,Z3248,Z3248⟩⟩,⟨⟨Z724,Z5279,Z724,Z724⟩,⟨Z1807,(R (R Z5871 u62 62) u126 126),Z1807,Z1807⟩,⟨(R u49 Z2530 49),Z7031,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3633,(R Z7772 u94 94),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4208,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z1184 87),(R (R (R Z5417 u62 62) u84 84) u126 126),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2032,(R Z6498 u94 94),Z2032,Z2032⟩,⟨(R u87 Z2817 87),(R Z7333 u16 16),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u8 Z305 8),Z4929,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1410,(R (R Z5730 u62 62) u126 126),Z1410,Z1410⟩,⟨(R u107 Z2226 107),Z6779,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u43 Z3005 43),(R Z7457 u94 94),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z559,(R (R Z5045 u62 62) u126 126),Z559,Z559⟩,⟨(R u87 Z1615 87),Z5802,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u45 Z2331 45),Z6934,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3392,Z7663,Z3392,Z3392⟩⟩,⟨⟨(R u78 Z807 78),Z5306,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1859,Z6074,Z1859,Z1859⟩,⟨(R u49 Z2579 49),Z7111,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3683,(R (R (R Z7793 u64 64) u94 94) u128 128),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4480,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u22 Z1216 22),Z5669,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2060,(R Z6588 u94 94),Z2060,Z2060⟩,⟨Z2844,(R (R (R Z7361 u16 16) u64 64) u128 128),Z2844,Z2844⟩⟩,⟨⟨(R u8 Z365 8),Z4991,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u90 Z1442 90),Z5747,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u43 Z2243 43),Z6823,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3067,Z7506,Z3067,Z3067⟩⟩,⟨⟨Z612,(R Z5200 u84 84),Z612,Z612⟩,⟨Z1657,Z5828,Z1657,Z1657⟩,⟨Z2435,Z6975,Z2435,Z2435⟩,⟨Z3463,Z7683,Z3463,Z3463⟩⟩,⟨⟨(R u87 Z979 87),(R (R (R Z5361 u62 62) u84 84) u126 126),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1888,(R (R Z6230 u64 64) u128 128),Z1888,Z1888⟩,⟨Z2647,(R (R Z7162 u64 64) u128 128),Z2647,Z2647⟩,⟨Z3764,(R (R Z7832 u64 64) u128 128),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z156,(R (R Z4547 u62 62) u126 126),Z156,Z156⟩,⟨(R u90 Z1287 90),(R (R Z5696 u62 62) u126 126),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2087,Z6690,Z2087,Z2087⟩,⟨Z2876,(R Z7384 u16 16),Z2876,Z2876⟩⟩,⟨⟨Z463,Z5007,Z463,Z463⟩,⟨(R u85 Z1509 85),Z5765,(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨(R u107 Z2275 107),(R (R Z6862 u64 64) u128 128),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u45 Z3117 45),Z7546,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u109 Z660 109),Z5257,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1755,(R (R Z5850 u62 62) u126 126),Z1755,Z1755⟩,⟨(R u113 Z2508 113),(R Z7002 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3561,(R (R Z7747 u64 64) u128 128),Z3561,Z3561⟩⟩,⟨⟨Z1002,(R Z5379 u84 84),Z1002,Z1002⟩,⟨Z1959,(R Z6314 u94 94),Z1959,Z1959⟩,⟨(R u49 Z2682 49),Z7252,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3826,(R (R Z7851 u64 64) u128 128),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3882,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u22 Z1113 22),(R Z5403 u84 84),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1993,Z6468,Z1993,Z1993⟩,⟨(R (R Z2784 u86 86) u126 126),(R Z7300 u16 16),(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩⟩,⟨⟨(R u85 (R u65 Z237 65) 85),(R (R Z4688 u62 62) u126 126),(R u85 (R u65 Z237 65) 85),(R u85 (R u65 Z237 65) 85)⟩,⟨Z1362,Z5717,Z1362,Z1362⟩,⟨Z2204,(R Z6732 u16 16),Z2204,Z2204⟩,⟨(R (R Z2971 u26 26) u62 62),Z7430,(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨(R u43 Z522 43),Z5031,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u87 Z1603 87),Z5787,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 Z2317 109),(R Z6908 u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3261 u128 128),Z7650,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z5283 u62 62) u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u107 Z1827 107),Z5984,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2550 113),Z7041,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3641,(R Z7777 u94 94),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4236,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 (R u85 Z1188 85) 87),Z5656,(R u87 (R u85 Z1188 85) 87),(R u87 (R u85 Z1188 85) 87)⟩,⟨Z2047,Z6538,Z2047,Z2047⟩,⟨Z2821,(R Z7337 u16 16),Z2821,Z2821⟩⟩,⟨⟨(R u87 Z342 87),(R Z4940 u84 84),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1418,Z5734,Z1418,Z1418⟩,⟨(R u107 Z2230 107),Z6788,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3028 107),(R (R Z7473 u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z5049 u62 62) u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1621,Z5808,Z1621,Z1621⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6940,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3399,Z7668,Z3399,Z3399⟩⟩,⟨⟨(R u78 Z819 78),(R (R Z5310 u62 62) u126 126),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1867,Z6094,Z1867,Z1867⟩,⟨(R u113 Z2603 113),(R (R Z7127 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3715,(R (R Z7802 u64 64) u128 128),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4499,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u8 Z1220 8),Z5677,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u8 Z2065 8),(R (R (R Z6599 u64 64) u94 94) u128 128),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2852,(R (R Z7365 u16 16) u94 94),Z2852,Z2852⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z4995,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1449,Z5751,Z1449,Z1449⟩,⟨(R u43 Z2247 43),(R Z6839 u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3078 u64 64),(R Z7522 u94 94),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z616,(R Z5204 u84 84),Z616,Z616⟩,⟨(R (R Z1673 u94 94) u128 128),Z5834,(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6979,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3488,(R (R (R Z7704 u64 64) u94 94) u128 128),Z3488,Z3488⟩⟩,⟨⟨Z990,(R Z5367 u84 84),Z990,Z990⟩,⟨(R u45 Z1898 45),(R Z6254 u16 16),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2659,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2659,Z2659⟩,⟨Z3773,(R (R Z7836 u64 64) u128 128),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z161,Z4560,Z161,Z161⟩,⟨(R u90 Z1335 90),(R (R Z5700 u62 62) u126 126),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R Z2098 u72 72),(R (R Z6700 u64 64) u128 128),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2885,(R Z7388 u16 16),Z2885,Z2885⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z5011,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R (R (R Z1542 u14 14) u26 26) u62 62),Z5769,(R (R (R Z1542 u14 14) u26 26) u62 62),(R (R (R Z1542 u14 14) u26 26) u62 62)⟩,⟨Z2294,Z6871,Z2294,Z2294⟩,⟨(R u109 Z3145 109),Z7552,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u78 Z699 78),Z5265,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1770,(R (R Z5855 u62 62) u126 126),Z1770,Z1770⟩,⟨(R u113 Z2513 113),(R Z7006 u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3581,(R (R Z7753 u64 64) u128 128),Z3581,Z3581⟩⟩,⟨⟨Z1006,(R Z5383 u84 84),Z1006,Z1006⟩,⟨Z1969,Z6332,Z1969,Z1969⟩,⟨(R u113 (R u85 Z2714 85) 113),(R Z7259 u94 94),(R u113 (R u85 Z2714 85) 113),(R u113 (R u85 Z2714 85) 113)⟩,Z3843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3886,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 (R u85 Z1176 85) 87),(R Z5409 u84 84),(R u87 (R u85 Z1176 85) 87),(R u87 (R u85 Z1176 85) 87)⟩,⟨Z2006,Z6478,Z2006,Z2006⟩,⟨Z2795,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨(R u8 Z251 8),(R (R Z4724 u62 62) u126 126),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1384,Z5721,Z1384,Z1384⟩,⟨(R u43 Z2213 43),(R (R Z6763 u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u90 Z2982 90),Z7445,(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u107 Z545 107),Z5035,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u87 Z1607 87),Z5792,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2323 109),(R Z6920 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3319,(R Z7654 u94 94),Z3319,Z3319⟩⟩,⟨⟨Z758,(R (R Z5290 u62 62) u126 126),Z758,Z758⟩,⟨Z1837,Z6044,Z1837,Z1837⟩,⟨(R u113 Z2554 113),(R (R Z7059 u16 16) u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3654,(R Z7783 u94 94),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4268 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u87 Z1193 87),Z5660,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2051,(R (R Z6566 u64 64) u128 128),Z2051,Z2051⟩,⟨(R u87 Z2829 87),(R Z7341 u16 16),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u87 Z346 87),(R Z4944 u84 84),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1422,Z5738,Z1422,Z1422⟩,⟨(R u107 Z2235 107),Z6796,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u107 Z3037 107),Z7479,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z591 u16 16),Z5053,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1630,Z5813,Z1630,Z1630⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6945 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3432,Z7674,Z3432,Z3432⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5353 u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1879,Z6124,Z1879,Z1879⟩,⟨(R u113 Z2614 113),Z7135,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3735,Z7810,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4508 u62 62) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1254,(R (R Z5685 u62 62) u126 126),Z1254,Z1254⟩,⟨(R u8 Z2069 8),Z6616,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R Z2864 u64 64),(R Z7371 u16 16),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4999,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1458,Z5755,Z1458,Z1458⟩,⟨(R u43 Z2251 43),(R Z6848 u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3098,(R (R Z7530 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R u45 Z633 45),Z5247,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5838,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2483,(R (R Z6991 u64 64) u128 128),Z2483,Z2483⟩,⟨Z3500,(R Z7735 u94 94),Z3500,Z3500⟩⟩,⟨⟨Z994,(R (R (R Z5371 u62 62) u84 84) u126 126),Z994,Z994⟩,⟨(R u109 Z1925 109),(R Z6272 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2666,Z7210,Z2666,Z2666⟩,⟨Z3810,Z7840,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R (R Z4584 u62 62) u126 126),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R u90 Z1342 90),Z5704,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6714,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2890 u128 128),(R (R (R Z7397 u16 16) u64 64) u128 128),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u78 Z492 78),Z5016,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1576,Z5773,Z1576,Z1576⟩,⟨(R u45 Z2301 45),(R (R Z6880 u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3153 u126 126),Z7557,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R u78 Z712 78),Z5269,(R u78 Z712 78),(R u78 Z712 78)⟩,⟨Z1778,(R (R Z5862 u62 62) u126 126),Z1778,Z1778⟩,⟨(R u113 (R Z2521 u81 81) 113),Z7012,(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,⟨Z3614,Z7761,Z3614,Z3614⟩⟩,⟨⟨Z1014,(R (R (R Z5388 u62 62) u84 84) u126 126),Z1014,Z1014⟩,⟨Z1979,(R (R Z6348 u64 64) u128 128),Z1979,Z1979⟩,⟨(R u113 (R u85 Z2725 85) 113),Z7267,(R u113 (R u85 Z2725 85) 113),(R u113 (R u85 Z2725 85) 113)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4092,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u87 Z1180 87),(R (R (R Z5413 u62 62) u84 84) u126 126),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2021,Z6486,Z2021,Z2021⟩,⟨(R Z2810 u23 23),(R Z7314 u16 16),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R Z4921 u84 84),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨Z1395,Z5725,Z1395,Z1395⟩,⟨(R u43 Z2222 43),(R Z6771 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u90 Z2992 90),(R (R Z7452 u64 64) u128 128),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u107 Z554 107),Z5041,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1611,Z5798,Z1611,Z1611⟩,⟨(R u109 Z2327 109),(R Z6926 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3327,(R Z7658 u94 94),Z3327,Z3327⟩⟩,⟨⟨Z775,(R (R Z5301 u62 62) u126 126),Z775,Z775⟩,⟨Z1850,Z6058,Z1850,Z1850⟩,⟨(R u113 Z2558 113),(R Z7073 u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3677,(R Z7789 u94 94),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z87,(R Z4300 u84 84),Z87,Z87⟩,⟨(R u22 Z1212 22),Z5664,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R u8 Z2056 8),(R Z6578 u94 94),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2834,(R Z7354 u16 16),Z2834,Z2834⟩⟩,⟨⟨(R u8 Z357 8),(R Z4948 u84 84),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1432,Z5743,Z1432,Z1432⟩,⟨(R u107 Z2239 107),(R (R Z6805 u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3045 107),(R (R Z7487 u64 64) u128 128),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z605,(R Z5196 u84 84),Z605,Z605⟩,⟨(R (R Z1649 u16 16) u64 64),Z5818,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6958 u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3437,Z7679,Z3437,Z3437⟩⟩,⟨⟨(R u90 Z929 90),(R Z5357 u84 84),(R u90 Z929 90),(R u90 Z929 90)⟩,⟨Z1884,(R (R Z6168 u64 64) u128 128),Z1884,Z1884⟩,⟨Z2628,(R (R (R Z7144 u64 64) u94 94) u128 128),Z2628,Z2628⟩,⟨Z3760,(R (R Z7822 u64 64) u128 128),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z139,Z4532,Z139,Z139⟩,⟨(R u90 Z1281 90),(R (R Z5691 u62 62) u126 126),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2080,(R (R Z6672 u64 64) u128 128),Z2080,Z2080⟩,⟨Z2869,(R Z7377 u16 16),Z2869,Z2869⟩⟩,⟨⟨(R u65 Z446 65),Z5003,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1489,Z5760,Z1489,Z1489⟩,⟨(R u107 Z2271 107),(R Z6854 u94 94),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3102,(R Z7537 u94 94),Z3102,Z3102⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z5253,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5846,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2491 49),Z6996,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3553,(R Z7739 u94 94),Z3553,Z3553⟩⟩,⟨⟨Z998,(R Z5375 u84 84),Z998,Z998⟩,⟨Z1943,Z6296,Z1943,Z1943⟩,⟨(R Z2677 u84 84),Z7234,(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3820,(R (R Z7845 u64 64) u128 128),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),Z4608,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨(R u90 Z1349 90),Z5708,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6720,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2924 113),Z7405,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z500,Z5022,Z500,Z500⟩,⟨Z1584,Z5778,Z1584,Z1584⟩,⟨(R u45 Z2309 45),Z6886,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3234 u64 64),Z7639,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R u78 Z720 78) u94 94),Z5274,(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨Z1782,(R (R Z5866 u62 62) u126 126),Z1782,Z1782⟩,⟨(R u49 Z2525 49),Z7023,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3618,(R (R Z7767 u64 64) u128 128),Z3618,Z3618⟩⟩,⟨⟨(R (R u85 (R Z1093 u81 81) 85) u86 86),(R Z5394 u84 84),(R (R u85 (R Z1093 u81 81) 85) u86 86),(R (R u85 (R Z1093 u81 81) 85) u86 86)⟩,⟨Z1985,Z6386,Z1985,Z1985⟩,⟨(R u22 Z2738 22),(R (R Z7286 u64 64) u128 128),(R u22 Z2738 22),(R u22 Z2738 22)⟩,Z3862⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31695 ok31695)
