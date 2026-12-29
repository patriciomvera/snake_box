import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s30135 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 209263) (lf 3589) (lf 3589)) (node (lf 26147) (lf 8948395816800280) (lf 26147) (lf 26147)) (node (lf 35395) (lf 33317503048) (lf 35395) (lf 35395)) (node (lf 25168269069390) (lf 8600948529221644) (lf 25168269069390) (lf 25168269069390))) (node (node (lf 22720877191) (lf 51154972) (lf 22720877191) (lf 22720877191)) (node (lf 10492234943190562) (lf 13218583964700) (lf 10492234943190562) (lf 10492234943190562)) (node (lf 8389164252630158) (lf 27959273040) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 31773241) (lf 14319999819844) (lf 31773241) (lf 31773241))) (node (node (lf 10876100105) (lf 26221252666) (lf 10876100105) (lf 10876100105)) (node (lf 20899323727888) (lf 17063668125726) (lf 20899323727888) (lf 20899323727888)) (node (lf 56994457) (lf 31730751548) (lf 56994457) (lf 56994457)) (node (lf 206093) (lf 15965762908202) (lf 206093) (lf 206093))) (node (node (lf 78361) (lf 8947707548285968) (lf 78361) (lf 78361)) (node (lf 33738815147) (lf 17477865607212) (lf 33738815147) (lf 33738815147)) (node (lf 28625445) (lf 9776971914252) (lf 28625445) (lf 28625445)) (lf 220475))) (node (node (node (lf 83603) (lf 211867) (lf 83603) (lf 83603)) (node (lf 8033879178167428) (lf 12802248963096) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 60661447) (lf 14519709476872) (lf 60661447) (lf 60661447)) (node (lf 62247633) (lf 14312731080718) (lf 62247633) (lf 62247633))) (node (node (lf 37558923) (lf 14182426123294) (lf 37558923) (lf 37558923)) (node (lf 14642600491) (lf 25795002396) (lf 14642600491) (lf 14642600491)) (node (lf 109267) (lf 28363481126) (lf 109267) (lf 109267)) (node (lf 128699) (lf 12254091698212) (lf 128699) (lf 128699))) (node (node (lf 21647137417) (lf 17068242825280) (lf 21647137417) (lf 21647137417)) (node (lf 64317093) (lf 11842323765288) (lf 64317093) (lf 64317093)) (node (lf 128735) (lf 9776431897608) (lf 128735) (lf 128735)) (node (lf 220441) (lf 31165804592) (lf 220441) (lf 220441))) (node (node (lf 14864921996436) (lf 6556819495873552) (lf 14864921996436) (lf 14864921996436)) (node (lf 8740697631) (lf 8738942876680246) (lf 8740697631) (lf 8740697631)) (node (lf 27577895) (lf 11288799365132) (lf 27577895) (lf 27577895)) (lf 214345))) (node (node (node (lf 39131781) (lf 14182422453264) (lf 39131781) (lf 39131781)) (node (lf 6587436581) (lf 8951419473799192) (lf 6587436581) (lf 6587436581)) (node (lf 104011) (lf 15347297047564) (lf 104011) (lf 104011)) (node (lf 65399539) (lf 14313536380948) (lf 65399539) (lf 65399539))) (node (node (lf 11811341) (lf 17068646789160) (lf 11811341) (lf 11811341)) (node (lf 14645746189) (lf 17488066179100) (lf 14645746189) (lf 14645746189)) (node (lf 61017) (lf 29975148586) (lf 61017) (lf 61017)) (node (lf 33353327) (lf 15964957603876) (lf 33353327) (lf 33353327))) (node (node (lf 7400970914441363) (lf 17483244043348) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 5588619561984085014) (lf 8950047231737896) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 49759) (lf 11425701448712) (lf 49759) (lf 49759)) (node (lf 208165) (lf 16245742149680) (lf 208165) (lf 208165))) (node (node (lf 8194897429) (lf 14587878477840) (lf 8194897429) (lf 8194897429)) (node (lf 50691743) (lf 7261199774810170) (lf 50691743) (lf 50691743)) (node (lf 12674634408824872) (lf 8174475453420556) (lf 12674634408824872) (lf 12674634408824872)) (lf 210263))) (node (node (node (lf 52236935) (lf 14594741413912) (lf 52236935) (lf 52236935)) (node (lf 7663276553) (lf 13216704909340) (lf 7663276553) (lf 7663276553)) (node (lf 11688645606017036) (lf 14522128550932) (lf 11688645606017036) (lf 11688645606017036)) (node (lf 65400563) (lf 25543343152) (lf 65400563) (lf 65400563))) (node (node (lf 27821153931) (lf 17068647837740) (lf 27821153931) (lf 27821153931)) (node (lf 62750375) (lf 12528170069022) (lf 62750375) (lf 62750375)) (node (lf 126663) (lf 15971285258290) (lf 126663) (lf 126663)) (node (lf 201607) (lf 13491315439654) (lf 201607) (lf 201607))) (node (node (lf 14588969297028) (lf 10464712994832) (lf 14588969297028) (lf 14588969297028)) (node (lf 16257413657) (lf 8738254339730476) (lf 16257413657) (lf 16257413657)) (node (lf 6381115388755739682) (lf 14311925772296) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 203057) (lf 14319978842172) (lf 203057) (lf 203057))) (node (node (lf 7821947101064334) (lf 14176633763864) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 8740698673) (lf 17068231528512) (lf 8740698673) (lf 8740698673)) (node (lf 62248619) (lf 13075507343372) (lf 62248619) (lf 62248619)) (lf 200035)))) (node (node (node (node (lf 9739) (lf 202101) (lf 9739) (lf 9739)) (node (lf 91811) (lf 11840169990168) (lf 91811) (lf 91811)) (node (lf 104131) (lf 8740320487450702) (lf 104131) (lf 104131)) (node (lf 66969319) (lf 11289065703438) (lf 66969319) (lf 66969319))) (node (node (lf 22722974341) (lf 28505319452) (lf 22722974341) (lf 22722974341)) (node (lf 49109675) (lf 24452819996) (lf 49109675) (lf 49109675)) (node (lf 25469519) (lf 15347303339044) (lf 25469519) (lf 25469519)) (node (lf 17144231350488) (lf 11429459545124) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 10884489741) (lf 25007276090) (lf 10884489741) (lf 10884489741)) (node (lf 10774259678340642) (lf 8739901728136222) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 47643) (lf 16383605267518) (lf 47643) (lf 47643)) (node (lf 208143) (lf 13491852310570) (lf 208143) (lf 208143))) (node (node (lf 7656974857) (lf 11564218339344) (lf 7656974857) (lf 7656974857)) (node (lf 17205419660442) (lf 14591639726124) (lf 17205419660442) (lf 17205419660442)) (node (lf 62247653) (lf 10189285632012) (lf 62247653) (lf 62247653)) (lf 205117))) (node (node (node (lf 3412485) (lf 209281) (lf 3412485) (lf 3412485)) (node (lf 10351220159693830) (lf 7261195211407384) (lf 10351220159693830) (lf 10351220159693830)) (node (lf 14112034373) (lf 14522662278152) (lf 14112034373) (lf 14112034373)) (node (lf 61984976) (lf 7331837491841038) (lf 61984976) (lf 61984976))) (node (node (lf 44899979) (lf 17068644167710) (lf 44899979) (lf 44899979)) (node (lf 8199099917) (lf 28476215324) (lf 8199099917) (lf 8199099917)) (node (lf 109141) (lf 29974100006) (lf 109141) (lf 109141)) (node (lf 65922747) (lf 14315683864612) (lf 65922747) (lf 65922747))) (node (node (lf 11014615144584) (lf 27700010056) (lf 11014615144584) (lf 11014615144584)) (node (lf 64054436) (lf 6767928951204904) (lf 64054436) (lf 64054436)) (node (lf 128715) (lf 7328538151626760) (lf 128715) (lf 128715)) (node (lf 220445) (lf 26324531248) (lf 220445) (lf 220445))) (node (node (lf 79387) (lf 8738250581634064) (lf 79387) (lf 79387)) (node (lf 17062723103) (lf 17479207784502) (lf 17062723103) (lf 17062723103)) (node (lf 62771943) (lf 7329638200133644) (lf 62771943) (lf 62771943)) (lf 215373))) (node (node (node (lf 51718789) (lf 26210254864) (lf 51718789) (lf 51718789)) (node (lf 7663276583) (lf 11566088993820) (lf 7663276583) (lf 7663276583)) (node (lf 16108059722890) (lf 28356671500) (lf 16108059722890) (lf 16108059722890)) (node (lf 65399525) (lf 22053679140) (lf 65399525) (lf 65399525))) (node (node (lf 11839114384516) (lf 13424770706476) (lf 11839114384516) (lf 11839114384516)) (node (lf 31855037069) (lf 11566097387550) (lf 31855037069) (lf 31855037069)) (node (lf 36375) (lf 16246161070122) (lf 36375) (lf 36375)) (node (lf 17557085609182) (lf 8317002870458404) (lf 17557085609182) (lf 17557085609182))) (node (node (lf 3898878469) (lf 33317503043) (lf 3898878469) (lf 3898878469)) (node (lf 16930540709030) (lf 17477328736296) (lf 16930540709030) (lf 16930540709030)) (node (lf 114383) (lf 11700577260552) (lf 114383) (lf 114383)) (node (lf 204071) (lf 14317562916914) (lf 204071) (lf 204071))) (node (node (lf 9998691925767188) (lf 7473262444452880) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 25684700831) (lf 8950049647657018) (lf 25684700831) (lf 25684700831)) (node (lf 33481412265) (lf 12250870472716) (lf 33481412265) (lf 33481412265)) (lf 210267))) (node (node (node (lf 6977933276680327) (lf 17480959458328) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 5335924988247820296) (lf 17065010286620) (lf 5335924988247820296) (lf 5335924988247820296)) (node (lf 14918915655) (lf 28358766612) (lf 14918915655) (lf 14918915655)) (node (lf 66973427) (lf 31717382192) (lf 66973427) (lf 66973427))) (node (node (lf 27824824975) (lf 13426115510326) (lf 27824824975) (lf 27824824975)) (node (lf 31993713830) (lf 8949358694788126) (lf 31993713830) (lf 31993713830)) (node (lf 111193) (lf 58488888) (lf 111193) (lf 111193)) (node (lf 205711) (lf 16789862905894) (lf 205711) (lf 205711))) (node (node (lf 6565383) (lf 11839088900112) (lf 6565383) (lf 6565383)) (node (lf 10985779033821208) (lf 8738529217639468) (lf 10985779033821208) (lf 10985779033821208)) (node (lf 124647) (lf 14311925774344) (lf 124647) (lf 124647)) (node (lf 199987) (lf 16793889441852) (lf 199987) (lf 199987))) (node (node (lf 7824008685366414) (lf 17475181230104) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 17071665) (lf 8739906291539008) (lf 17071665) (lf 17071665)) (node (lf 8812479994762410) (lf 16786373242892) (lf 8812479994762410) (lf 8812479994762410)) (lf 201065)))) (node (node (node (node (lf 75397) (lf 213369) (lf 75397) (lf 75397)) (node (lf 5263725831013024772) (lf 8948670694709272) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 30657317570) (lf 8953900622737486) (lf 30657317570) (lf 30657317570)) (node (lf 130799) (lf 11701382566926) (lf 130799) (lf 130799))) (node (node (lf 11564235426948) (lf 34142485532) (lf 11564235426948) (lf 11564235426948)) (node (lf 31590275755) (lf 24983401500) (lf 31590275755) (lf 31590275755)) (node (lf 13040393745) (lf 29973575716) (lf 13040393745) (lf 13040393745)) (node (lf 33484820696) (lf 11704337454116) (lf 33484820696) (lf 33484820696))) (node (node (lf 9575653213215752) (lf 17479754382394) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 48064147) (lf 17063668138014) (lf 48064147) (lf 48064147)) (node (lf 38427) (lf 16795926849616) (lf 38427) (lf 38427)) (node (lf 198933) (lf 16378081343530) (lf 198933) (lf 198933))) (node (node (lf 9857679021583368) (lf 8948394743058448) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 8740173341) (lf 17477865619500) (lf 8740173341) (lf 8740173341)) (node (lf 64346853) (lf 11703822603276) (lf 64346853) (lf 64346853)) (lf 215361))) (node (node (node (lf 5511685) (lf 13421542128656) (lf 5511685) (lf 5511685)) (node (lf 60641959) (lf 8950045084254232) (lf 60641959) (lf 60641959)) (node (lf 10890807817) (lf 28355622920) (lf 10890807817) (lf 10890807817)) (node (lf 64349875) (lf 16789066016788) (lf 64349875) (lf 64349875))) (node (node (lf 72205) (lf 13423427475496) (lf 72205) (lf 72205)) (node (lf 6588484109) (lf 14596199980060) (lf 6588484109) (lf 6588484109)) (node (lf 6128983214411523092) (lf 16246160021542) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 33618516188) (lf 16789594464292) (lf 33618516188) (lf 33618516188))) (node (node (lf 14315164081288) (lf 34142485576) (lf 14315164081288) (lf 14315164081288)) (node (lf 64047252) (lf 8738253802859560) (lf 64047252) (lf 64047252)) (node (lf 113245) (lf 14315161690120) (lf 113245) (lf 113245)) (node (lf 217375) (lf 31972685872) (lf 217375) (lf 217375))) (node (node (lf 8140299) (lf 12801175221264) (lf 8140299) (lf 8140299)) (node (lf 17062194719) (lf 8951011183467574) (lf 17062194719) (lf 17062194719)) (node (lf 62770855) (lf 11426236222476) (lf 62770855) (lf 62770855)) (lf 215375))) (node (node (node (lf 10228231) (lf 13421544225816) (lf 10228231) (lf 10228231)) (node (lf 14107824679) (lf 21225290780) (lf 14107824679) (lf 14107824679)) (node (lf 21269005) (lf 29972569102) (lf 21269005) (lf 21269005)) (node (lf 65399509) (lf 15964972306468) (lf 65399509) (lf 65399509))) (node (node (lf 23122482308) (lf 13426112888876) (lf 23122482308) (lf 23122482308)) (node (lf 31720818828) (lf 6415396690745374) (lf 31720818828) (lf 31720818828)) (node (lf 114393) (lf 55341104) (lf 114393) (lf 114393)) (node (lf 8989227831901374) (lf 12254360133670) (lf 8989227831901374) (lf 8989227831901374))) (node (node (lf 9716662359303172) (lf 34124382275) (lf 9716662359303172) (lf 9716662359303172)) (node (lf 8739122729) (lf 17065010315304) (lf 8739122729) (lf 8739122729)) (node (lf 52837) (lf 18269364232) (lf 52837) (lf 52837)) (node (lf 197931) (lf 31165806648) (lf 197931) (lf 197931))) (node (node (lf 81439) (lf 17061789089808) (lf 81439) (lf 81439)) (node (lf 34275686047) (lf 8740317803096122) (lf 34275686047) (lf 34275686047)) (node (lf 65393321) (lf 13487825772556) (lf 65393321) (lf 65393321)) (lf 207763))) (node (node (node (lf 5509489161) (lf 23128201244) (lf 5509489161) (lf 5509489161)) (node (lf 31317117577) (lf 13217241782300) (lf 31317117577) (lf 31317117577)) (node (lf 6020121941324106766) (lf 14527765717012) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 64868023) (lf 27959271480) (lf 64868023) (lf 64868023))) (node (node (lf 41754247) (lf 24470405174) (lf 41754247) (lf 41754247)) (node (lf 8737020457) (lf 12803054269470) (lf 8737020457) (lf 8737020457)) (node (lf 23374361) (lf 31193878584) (lf 23374361) (lf 23374361)) (node (lf 209815) (lf 22832767018) (lf 209815) (lf 209815))) (node (node (lf 41759383) (lf 19346241552) (lf 41759383) (lf 41759383)) (node (lf 8202774059) (lf 7472304129867820) (lf 8202774059) (lf 8202774059)) (node (lf 100003) (lf 7331424369671176) (lf 100003) (lf 100003)) (node (lf 214327) (lf 16248963387452) (lf 214327) (lf 214327))) (node (node (lf 25946305169) (lf 8947708622027800) (lf 25946305169) (lf 25946305169)) (node (lf 17068593) (lf 8951424842508352) (lf 17068593) (lf 17068593)) (node (lf 62248621) (lf 15961736378380) (lf 62248621) (lf 62248621)) (lf 209257)))) (node (node (node (node (lf 99975) (lf 199555) (lf 99975) (lf 99975)) (node (lf 44386949) (lf 8949357889481752) (lf 44386949) (lf 44386949)) (node (lf 101959) (lf 17488066179168) (lf 101959) (lf 101959)) (node (lf 66969295) (lf 19074674702) (lf 66969295) (lf 66969295))) (node (node (lf 71179) (lf 13424767036446) (lf 71179) (lf 71179)) (node (lf 88621) (lf 17479744648220) (lf 88621) (lf 88621)) (node (lf 13040390673) (lf 15971281588260) (lf 13040390673) (lf 13040390673)) (node (lf 33355323) (lf 7330053738222628) (lf 33355323) (lf 33355323))) (node (node (lf 28089589389) (lf 14182435036224) (lf 28089589389) (lf 28089589389)) (node (lf 63792787) (lf 6556135522326568) (lf 63792787) (lf 63792787)) (node (lf 113363) (lf 9638992943112) (lf 113363) (lf 113363)) (node (lf 206101) (lf 23906509872) (lf 206101) (lf 206101))) (node (node (lf 29167530645) (lf 7470925982226448) (lf 29167530645) (lf 29167530645)) (node (lf 21723960603692) (lf 8738530559816758) (lf 21723960603692) (lf 21723960603692)) (node (lf 64342693) (lf 13490529011724) (lf 64342693) (lf 64342693)) (lf 204101))) (node (node (node (lf 18106885) (lf 13425300239376) (lf 18106885) (lf 18106885)) (node (lf 60649127) (lf 14176638508056) (lf 60649127) (lf 60649127)) (node (lf 5911824443228325896) (lf 16383591111688) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 16271074901) (lf 11427313110036) (lf 16271074901) (lf 16271074901))) (node (node (lf 6047408653) (lf 26216534056) (lf 6047408653) (lf 6047408653)) (node (lf 14642600461) (lf 17070915889180) (lf 14642600461) (lf 14642600461)) (node (lf 8599858840176788) (lf 29975142442) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 33618516188) (lf 16239836557348) (lf 33618516188) (lf 33618516188))) (node (node (lf 13380115) (lf 17482447125582) (lf 13380115) (lf 13380115)) (node (lf 8470687271) (lf 7261197358891048) (lf 8470687271) (lf 8470687271)) (node (lf 47701) (lf 11288263542792) (lf 47701) (lf 47701)) (node (lf 199973) (lf 14319978842160) (lf 199973) (lf 199973))) (node (node (lf 49102491) (lf 7472300371771408) (lf 49102491) (lf 49102491)) (node (lf 34276212411) (lf 17066889363510) (lf 34276212411) (lf 34276212411)) (node (lf 119401) (lf 11701116228620) (lf 119401) (lf 119401)) (lf 212309))) (node (node (node (lf 18632199) (lf 13425302336536) (lf 18632199) (lf 18632199)) (node (lf 14105727525) (lf 17475986537500) (lf 14105727525) (lf 14105727525)) (node (lf 11688645606020164) (lf 28357193742) (lf 11688645606020164) (lf 11688645606020164)) (node (lf 126583) (lf 22858981418) (lf 126583) (lf 126583))) (node (node (lf 10611334663) (lf 14594746656812) (lf 10611334663) (lf 10611334663)) (node (lf 50157199) (lf 11840981587998) (lf 50157199) (lf 50157199)) (node (lf 108231) (lf 28366630962) (lf 108231) (lf 108231)) (node (lf 31769153) (lf 12254362756134) (lf 31769153) (lf 31769153))) (node (node (lf 55913107) (lf 10464695169040) (lf 55913107) (lf 55913107)) (node (lf 16255315497) (lf 6767929488075820) (lf 16255315497) (lf 16255315497)) (node (lf 54887) (lf 16236078456840) (lf 54887) (lf 54887)) (node (lf 207147) (lf 13494536666172) (lf 207147) (lf 207147))) (node (node (lf 10069198377856014) (lf 11565283686424) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 66944671) (lf 8953897938382906) (lf 66944671) (lf 66944671)) (node (lf 28628523) (lf 16374054805516) (lf 28628523) (lf 28628523)) (lf 217441))) (node (node (node (lf 4757210232804084740) (lf 26221245468) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 31182900360) (lf 23110637596) (lf 31182900360) (lf 31182900360)) (node (lf 32132931215) (lf 16795911120916) (lf 32132931215) (lf 32132931215)) (node (lf 16271594041) (lf 27959271484) (lf 16271594041) (lf 16271594041))) (node (node (lf 2285640201) (lf 17479217511478) (lf 2285640201) (lf 2285640201)) (node (lf 10700453749739536) (lf 7472302250819614) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 31765065) (lf 28369779772) (lf 31765065) (lf 31765065)) (node (lf 206089) (lf 16240641859626) (lf 206089) (lf 206089))) (node (node (lf 41758343) (lf 17474107488272) (lf 41758343) (lf 41758343)) (node (lf 5660817894048289818) (lf 14179318140972) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 27576901) (lf 8388192490790920) (lf 27576901) (lf 27576901)) (lf 207161)) (node (node (lf 25812086928) (lf 6766964731039768) (lf 25812086928) (lf 25812086928)) (node (lf 50691232) (lf 17482429013064) (lf 50691232) (lf 50691232)) (node (lf 122479) (lf 7331424906542092) (lf 122479) (lf 122479)) (lf 207213))))) (node (node (node (node (node (lf 5637) (lf 218023) (lf 5637) (lf 5637)) (node (lf 84643) (lf 6415395885439000) (lf 84643) (lf 84643)) (node (lf 36419) (lf 34124382280) (lf 36419) (lf 36419)) (node (lf 66969323) (lf 21512091662) (lf 66969323) (lf 66969323))) (node (node (lf 22722974343) (lf 27669317148) (lf 22722974343) (lf 22722974343)) (node (lf 10492233063875594) (lf 24446528540) (lf 10492233063875594) (lf 10492233063875594)) (node (lf 8389164117101710) (lf 31999213678) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 31765049) (lf 15970877886544) (lf 31765049) (lf 31765049))) (node (node (lf 10884489743) (lf 14182433463354) (lf 10884489743) (lf 10884489743)) (node (lf 10700453749739536) (lf 17475986559006) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 65385113) (lf 31999188028) (lf 65385113) (lf 65385113)) (node (lf 197903) (lf 16240641863722) (lf 197903) (lf 197903))) (node (node (lf 3361483273) (lf 6063276210278416) (lf 3361483273) (lf 3361483273)) (node (lf 13081846043802) (lf 7473266202549292) (lf 13081846043802) (lf 13081846043802)) (node (lf 30722629) (lf 7328126371634188) (lf 30722629) (lf 30722629)) (lf 198973))) (node (node (node (lf 99987) (lf 219519) (lf 99987) (lf 99987)) (node (lf 85543) (lf 8738526533284888) (lf 85543) (lf 85543)) (node (lf 54365831) (lf 28361953288) (lf 54365831) (lf 54365831)) (node (lf 62511336) (lf 15962004813838) (lf 62511336) (lf 62511336))) (node (node (lf 40704651) (lf 14594742986782) (lf 40704651) (lf 40704651)) (node (lf 8199099941) (lf 17068231524380) (lf 8199099941) (lf 8199099941)) (node (lf 108227) (lf 14523743888422) (lf 108227) (lf 108227)) (node (lf 66975475) (lf 22026412068) (lf 66975475) (lf 66975475))) (node (node (lf 28089588361) (lf 17068653080640) (lf 28089588361) (lf 28089588361)) (node (lf 64317077) (lf 8737566608087080) (lf 64317077) (lf 64317077)) (node (lf 108235) (lf 9776433994760) (lf 108235) (lf 108235)) (node (lf 211229) (lf 31703724080) (lf 211229) (lf 211229))) (node (node (lf 14863981684872) (lf 6767925729979408) (lf 14863981684872) (lf 14863981684872)) (node (lf 17062723131) (lf 14592978751542) (lf 17062723131) (lf 17062723131)) (node (lf 29150791) (lf 11288800413708) (lf 29150791) (lf 29150791)) (lf 216393))) (node (node (node (lf 43326085) (lf 14590444349456) (lf 43326085) (lf 43326085)) (node (lf 7661178405) (lf 17062862831640) (lf 7661178405) (lf 7661178405)) (node (lf 40523) (lf 28356665356) (lf 40523) (lf 40523)) (node (lf 65399539) (lf 19879981076) (lf 65399539) (lf 65399539))) (node (node (lf 4829408839209325572) (lf 17477338463272) (lf 4829408839209325572) (lf 4829408839209325572)) (node (lf 23264578189) (lf 6063278089326622) (lf 23264578189) (lf 23264578189)) (node (lf 45591) (lf 14525355555882) (lf 45591) (lf 45591)) (node (lf 33349183) (lf 16239836559396) (lf 33349183) (lf 33349183))) (node (node (lf 76309) (lf 17483252431956) (lf 76309) (lf 76309)) (node (lf 25683650215) (lf 14178781270056) (lf 25683650215) (lf 25683650215)) (node (lf 48719) (lf 11425702497288) (lf 48719) (lf 48719)) (node (lf 197927) (lf 16383181627440) (lf 197927) (lf 197927))) (node (node (lf 8194894349) (lf 19352555536) (lf 8194894349) (lf 8194894349)) (node (lf 66945727) (lf 7472306008916026) (lf 66945727) (lf 66945727)) (node (lf 12674634408300584) (lf 8315212942824460) (lf 12674634408300584) (lf 12674634408300584)) (lf 213335))) (node (node (node (lf 43851399) (lf 21917384728) (lf 43851399) (lf 43851399)) (node (lf 14107828777) (lf 22567473180) (lf 14107828777) (lf 14107828777)) (node (lf 106063) (lf 14522665423892) (lf 106063) (lf 106063)) (node (lf 66974455) (lf 26348652592) (lf 66974455) (lf 66974455))) (node (node (lf 21378702983) (lf 17477875334188) (lf 21378702983) (lf 21378702983)) (node (lf 62738063) (lf 7471615056047134) (lf 62738063) (lf 62738063)) (node (lf 102039) (lf 16246163167282) (lf 102039) (lf 102039)) (node (lf 201987) (lf 15965226039334) (lf 201987) (lf 201987))) (node (node (lf 77335) (lf 8947295231422480) (lf 77335) (lf 77335)) (node (lf 16255308313) (lf 8949360573836332) (lf 16255308313) (lf 16255308313)) (node (lf 118501) (lf 15961199505416) (lf 118501) (lf 118501)) (node (lf 207153) (lf 15969252575292) (lf 207153) (lf 207153))) (node (node (lf 7824008820896918) (lf 14588952197144) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 17071677) (lf 17480549961792) (lf 17071677) (lf 17071677)) (node (lf 62772907) (lf 15961736376332) (lf 62772907) (lf 62772907)) (lf 202083)))) (node (node (node (node (lf 4650039322884967428) (lf 205173) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 84517) (lf 7470927055968280) (lf 84517) (lf 84517)) (node (lf 100933) (lf 8951426721556558) (lf 100933) (lf 100933)) (node (lf 62770895) (lf 11289068849166) (lf 62770895) (lf 62770895))) (node (node (lf 22722978441) (lf 51167260) (lf 22722978441) (lf 22722978441)) (node (lf 45438603) (lf 17066889341980) (lf 45438603) (lf 45438603)) (node (lf 21274129) (lf 29973569572) (lf 21274129) (lf 21274129)) (node (lf 33484826856) (lf 11429460593700) (lf 33484826856) (lf 33484826856))) (node (node (lf 10884489737) (lf 26221264954) (lf 10884489737) (lf 10884489737)) (node (lf 10774259140674578) (lf 14589760677918) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 42571) (lf 16795922131006) (lf 42571) (lf 42571)) (node (lf 211217) (lf 14316489177130) (lf 211217) (lf 211217))) (node (node (lf 9855475836790792) (lf 7470651104317456) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 17205014647962) (lf 8740315924047916) (lf 17205014647962) (lf 17205014647962)) (node (lf 64344805) (lf 10189288777740) (lf 64344805) (lf 64344805)) (lf 209815))) (node (node (node (lf 5509637) (lf 13420736819216) (lf 5509637) (lf 5509637)) (node (lf 5299825683971458054) (lf 7472301445513240) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 9816541705) (lf 28355616776) (lf 9816541705) (lf 9816541705)) (node (lf 124531) (lf 21513664532) (lf 124531) (lf 124531))) (node (node (lf 44906123) (lf 17476666063902) (lf 44906123) (lf 44906123)) (node (lf 14645746219) (lf 25202716) (lf 14645746219) (lf 14645746219)) (node (lf 15725791765) (lf 14525354507302) (lf 15725791765) (lf 15725791765)) (node (lf 65918651) (lf 15964957597732) (lf 65918651) (lf 65918651))) (node (node (lf 7329364009621640) (lf 28505319496) (lf 7329364009621640) (lf 7329364009621640)) (node (lf 64054420) (lf 12529512246312) (lf 64054420) (lf 64054420)) (node (lf 104091) (lf 21510512648) (lf 104091) (lf 104091)) (node (lf 210207) (lf 27938289712) (lf 210207) (lf 210207))) (node (node (lf 8141339) (lf 8949356815739920) (lf 8141339) (lf 8141339)) (node (lf 8471211551) (lf 7473267544726582) (lf 8471211551) (lf 8471211551)) (node (lf 64869095) (lf 8174063136557068) (lf 64869095) (lf 64869095)) (lf 216397))) (node (node (node (lf 51726981) (lf 17068640497680) (lf 51726981) (lf 51726981)) (node (lf 6587436553) (lf 11840967949340) (lf 6587436553) (lf 6587436553)) (node (lf 19696141) (lf 18815416332) (lf 19696141) (lf 19696141)) (node (lf 65399509) (lf 22053681188) (lf 65399509) (lf 65399509))) (node (node (lf 19364385924) (lf 13217241782307) (lf 19364385924) (lf 19364385924)) (node (lf 23264315532) (lf 11566103679006) (lf 23264315532) (lf 23264315532)) (node (lf 60951) (lf 16383600024618) (lf 60951) (lf 60951)) (node (lf 17557085600958) (lf 8317827504185380) (lf 17557085600958) (lf 17557085600958))) (node (node (lf 11416121877) (lf 33337176160) (lf 11416121877) (lf 11416121877)) (node (lf 16930540709014) (lf 14178785991720) (lf 16930540709014) (lf 16930540709014)) (node (lf 130783) (lf 11700580406280) (lf 130783) (lf 130783)) (node (lf 207143) (lf 16241715607602) (lf 207143) (lf 207143))) (node (node (lf 9998691925767180) (lf 14587881629712) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 34275686071) (lf 24989700154) (lf 34275686071) (lf 34275686071)) (node (lf 65393381) (lf 18805186572) (lf 65393381) (lf 65393381)) (lf 212315))) (node (node (node (lf 70153) (lf 26213891100) (lf 70153) (lf 70153)) (node (lf 22726658697) (lf 17477328719900) (lf 22726658697) (lf 22726658697)) (node (lf 14918915599) (lf 28358768660) (lf 14918915599) (lf 14918915599)) (node (lf 64874167) (lf 31985818672) (lf 64874167) (lf 64874167))) (node (node (lf 54338191) (lf 26220204086) (lf 54338191) (lf 54338191)) (node (lf 31988468878) (lf 6768202486936606) (lf 31988468878) (lf 31988468878)) (node (lf 25473621) (lf 28369779768) (lf 25473621) (lf 25473621)) (node (lf 206083) (lf 7331840713066534) (lf 206083) (lf 206083))) (node (node (lf 14430743) (lf 12526286288912) (lf 14430743) (lf 14430743)) (node (lf 95803) (lf 8949635451745324) (lf 95803) (lf 95803)) (node (lf 118467) (lf 15961199507464) (lf 118467) (lf 118467)) (node (lf 202035) (lf 15970863194172) (lf 202035) (lf 202035))) (node (node (lf 21650813585) (lf 6062590089247768) (lf 21650813585) (lf 21650813585)) (node (lf 8740172337) (lf 8951012525644864) (lf 8740172337) (lf 8740172337)) (node (lf 121453) (lf 13075507345420) (lf 121453) (lf 121453)) (lf 202089)))) (node (node (node (node (lf 83589) (lf 214393) (lf 83589) (lf 83589)) (node (lf 10280713976038404) (lf 12527364762648) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 28505900164) (lf 17070915895380) (lf 28505900164) (lf 28505900164)) (node (lf 122575) (lf 11701385712654) (lf 122575) (lf 122575))) (node (node (lf 11565309168772) (lf 11841668929566) (lf 11565309168772) (lf 11565309168772)) (node (lf 49108619) (lf 14181197181980) (lf 49108619) (lf 49108619)) (node (lf 25469513) (lf 14525353983012) (lf 25469513) (lf 25469513)) (node (lf 33484296408) (lf 11704338502692) (lf 33484296408) (lf 33484296408))) (node (node (lf 9575653213214728) (lf 17480968371258) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 63794867) (lf 17475986571294) (lf 63794867) (lf 63794867)) (node (lf 63003) (lf 5005819820644360) (lf 63003) (lf 63003)) (node (lf 199957) (lf 16790399776810) (lf 199957) (lf 199957))) (node (node (lf 9857679021582344) (lf 6415394811697168) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 8202770973) (lf 8953896059334700) (lf 8202770973) (lf 8202770973)) (node (lf 62245573) (lf 21511561228) (lf 62245573) (lf 62245573)) (lf 217409))) (node (node (node (lf 9705989) (lf 11841665259536) (lf 9705989) (lf 9705989)) (node (lf 24606232199) (lf 14588952219672) (lf 24606232199) (lf 24606232199)) (node (lf 14112033289) (lf 14525346642952) (lf 14112033289) (lf 14112033289)) (node (lf 64874163) (lf 5992633124538388) (lf 64874163) (lf 64874163))) (node (node (lf 4463115) (lf 13424769657896) (lf 4463115) (lf 4463115)) (node (lf 14642600485) (lf 27674057756) (lf 14642600485) (lf 14642600485)) (node (lf 8600134121530564) (lf 16383598976038) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 65661164) (lf 22027464740) (lf 65661164) (lf 65661164))) (node (node (lf 14315164080264) (lf 14596229081166) (lf 14315164080264) (lf 14315164080264)) (node (lf 93751) (lf 12804396446760) (lf 93751) (lf 93751)) (node (lf 25475669) (lf 5851894024521736) (lf 25475669) (lf 25475669)) (node (lf 218399) (lf 32779565104) (lf 218399) (lf 218399))) (node (node (lf 15482395) (lf 8738525459543056) (lf 15482395) (lf 15482395)) (node (lf 25954186935) (lf 14592981903414) (lf 25954186935) (lf 25954186935)) (node (lf 64868007) (lf 11426239368204) (lf 64868007) (lf 64868007)) (lf 216399))) (node (node (node (lf 10231303) (lf 11841667356696) (lf 10231303) (lf 10231303)) (node (lf 14103629321) (lf 14589757504540) (lf 14103629321) (lf 14103629321)) (node (lf 28615181) (lf 14521858541582) (lf 28615181) (lf 28615181)) (node (lf 64342741) (lf 16239850215460) (lf 64342741) (lf 64342741))) (node (node (lf 23123270276) (lf 23128215596) (lf 23123270276) (lf 23123270276)) (node (lf 50157223) (lf 6767240414255134) (lf 50157223) (lf 50157223)) (node (lf 111303) (lf 58486832) (lf 111303) (lf 111303)) (node (lf 33354337) (lf 22294847526) (lf 33354337) (lf 33354337))) (node (node (lf 9716662896962052) (lf 34142485600) (lf 9716662896962052) (lf 9716662896962052)) (node (lf 8739122713) (lf 17477328748584) (lf 8739122713) (lf 8739122713)) (node (lf 54885) (lf 13487288901640) (lf 54885) (lf 54885)) (node (lf 199979) (lf 31703726136) (lf 199979) (lf 199979))) (node (node (lf 10069194215795726) (lf 17474107523088) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 50163359) (lf 8951424037201978) (lf 50163359) (lf 50163359)) (node (lf 17073763371176) (lf 14312462639116) (lf 17073763371176) (lf 17073763371176)) (lf 211297))) (node (node (node (lf 9804456457) (lf 26217568284) (lf 9804456457) (lf 9804456457)) (node (lf 22726396040) (lf 23104346140) (lf 22726396040) (lf 22726396040)) (node (lf 6020685853485732878) (lf 15971277393940) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 8953906156129462) (lf 31180509240) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 54345359) (lf 26220216374) (lf 54345359) (lf 54345359)) (node (lf 6588486161) (lf 8738527338591262) (lf 6588486161) (lf 6588486161)) (node (lf 25473609) (lf 31730751544) (lf 25473609) (lf 25473609)) (node (lf 222127) (lf 13491852304426) (lf 222127) (lf 222127))) (node (node (lf 40185479) (lf 14587878455312) (lf 40185479) (lf 40185479)) (node (lf 8471209515) (lf 13217250181164) (lf 8471209515) (lf 8471209515)) (node (lf 8530729332999330) (lf 7331836686534664) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 198969) (lf 16798721298492) (lf 198969) (lf 198969))) (node (node (lf 21650550928) (lf 6063277284020248) (lf 21650550928) (lf 21650550928)) (node (lf 11263474171670576) (lf 17068231540800) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 121573) (lf 16236615333900) (lf 121573) (lf 121573)) (lf 199021)))) (node (node (node (node (lf 75403) (lf 201607) (lf 75403) (lf 75403)) (node (lf 60117669) (lf 6768201681630232) (lf 60117669) (lf 60117669)) (node (lf 20746823) (lf 14518635730952) (lf 20746823) (lf 20746823)) (node (lf 62773993) (lf 13075775778830) (lf 62773993) (lf 62773993))) (node (node (lf 3938827) (lf 13425303909406) (lf 3938827) (lf 3938827)) (node (lf 6588487205) (lf 25788710940) (lf 6588487205) (lf 6588487205)) (node (lf 54894225) (lf 16246159497252) (lf 54894225) (lf 54894225)) (node (lf 130811) (lf 8174478674646052) (lf 130811) (lf 130811))) (node (node (lf 21647138441) (lf 14594751899712) (lf 21647138441) (lf 21647138441)) (node (lf 32664022707) (lf 6767241756432424) (lf 32664022707) (lf 32664022707)) (node (lf 113355) (lf 9638995040264) (lf 113355) (lf 113355)) (node (lf 211225) (lf 15757360) (lf 211225) (lf 211225))) (node (node (lf 29167530633) (lf 11839102539792) (lf 29167530633) (lf 29167530633)) (node (lf 21723960596508) (lf 8949636793922614) (lf 21723960596508) (lf 21723960596508)) (node (lf 60132005) (lf 14315162738700) (lf 60132005) (lf 60132005)) (lf 209223))) (node (node (node (lf 37032581) (lf 13216054804496) (lf 37032581) (lf 37032581)) (node (lf 31052353159) (lf 8951007156935704) (lf 31052353159) (lf 31052353159)) (node (lf 5912387942937561096) (lf 14521858017292) (lf 5912387942937561096) (lf 5912387942937561096)) (node (lf 25579782202468) (lf 11702187873300) (lf 25579782202468) (lf 25579782202468))) (node (node (lf 7610893) (lf 22591356968) (lf 7610893) (lf 7610893)) (node (lf 8199096845) (lf 17483234322460) (lf 8199096845) (lf 8199096845)) (node (lf 8600133718083732) (lf 14523744937002) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 64084188) (lf 13078728570916) (lf 64084188) (lf 64084188))) (node (node (lf 13383187) (lf 28496937044) (lf 13383187) (lf 13383187)) (node (lf 15986880039) (lf 7472303592996904) (lf 15986880039) (lf 15986880039)) (node (lf 24422941) (lf 8174062599686152) (lf 24422941) (lf 24422941)) (node (lf 202021) (lf 15969252575280) (lf 202021) (lf 202021))) (node (node (lf 49100435) (lf 13213492084752) (lf 49100435) (lf 49100435)) (node (lf 50691767) (lf 17479207796790) (lf 50691767) (lf 50691767)) (node (lf 16267907625) (lf 11701117277196) (lf 16267907625) (lf 16267907625)) (lf 214357))) (node (node (node (lf 37556871) (lf 13216056901656) (lf 37556871) (lf 37556871)) (node (lf 7661177353) (lf 11842310131740) (lf 7661177353) (lf 7661177353)) (node (lf 11687544482203660) (lf 28357195790) (lf 11687544482203660) (lf 11687544482203660)) (node (lf 33354359) (lf 22858987562) (lf 33354359) (lf 33354359))) (node (node (lf 9505142734590982) (lf 23128227884) (lf 9505142734590982) (lf 9505142734590982)) (node (lf 62750379) (lf 8737565265909790) (lf 62750379) (lf 62750379)) (node (lf 126675) (lf 28366633010) (lf 126675) (lf 126675)) (node (lf 51571114048) (lf 22295900198) (lf 51571114048) (lf 51571114048))) (node (node (lf 40184453) (lf 6062176698642448) (lf 40184453) (lf 40184453)) (node (lf 16255315481) (lf 12530049117228) (lf 16255315481) (lf 16255315481)) (node (lf 58983) (lf 12250336224264) (lf 58983) (lf 58983)) (node (lf 208171) (lf 14319173532732) (lf 208171) (lf 208171))) (node (node (lf 21650812559) (lf 11840162641944) (lf 21650812559) (lf 21650812559)) (node (lf 8950050334534814) (lf 14182002495552) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 29152843) (lf 16786373238796) (lf 29152843) (lf 29152843)) (lf 218465))) (node (node (node (lf 4758337232222555140) (lf 25812566044) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 31182899336) (lf 17065547159580) (lf 31182899336) (lf 31182899336)) (node (lf 8389164252632262) (lf 28364587050) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 31779433) (lf 31180509244) (lf 31779433) (lf 31779433))) (node (node (lf 6581132813) (lf 17480967322678) (lf 6581132813) (lf 6581132813)) (node (lf 20899323729960) (lf 8738939655454750) (lf 20899323729960) (lf 20899323729960)) (node (lf 23368217) (lf 28371355708) (lf 23368217) (lf 23368217)) (node (lf 198925) (lf 16378081337386) (lf 198925) (lf 198925))) (node (node (lf 48053911) (lf 6766276462525456) (lf 48053911) (lf 48053911)) (node (lf 25684698795) (lf 14591636574252) (lf 25684698795) (lf 25684698795)) (node (lf 27576869) (lf 8599298724896776) (lf 27576869) (lf 27576869)) (lf 208185)) (node (node (lf 18979) (lf 7470652178059288) (lf 18979) (lf 18979)) (node (lf 50691232) (lf 28479367240) (lf 50691232) (lf 50691232)) (node (lf 25168269071462) (lf 7331837223405580) (lf 25168269071462) (lf 25168269071462)) (lf 209261))))) (node (node (node (node (node (lf 5639) (lf 199029) (lf 5639) (lf 5639)) (node (lf 85667) (lf 6556133374842904) (lf 85667) (lf 85667)) (node (lf 101059) (lf 17488066179144) (lf 101059) (lf 101059)) (node (lf 62772943) (lf 14315163262990) (lf 62772943) (lf 62772943))) (node (node (lf 20573393541) (lf 27700010012) (lf 20573393541) (lf 20573393541)) (node (lf 5372024290913567754) (lf 14180660309020) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 107089) (lf 14522132745252) (lf 107089) (lf 107089)) (node (lf 6777679273082794040) (lf 5992772710976548) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 6581131785) (lf 14593536337978) (lf 6581131785) (lf 6581131785)) (node (lf 91699) (lf 7473264323501086) (lf 91699) (lf 91699)) (node (lf 33342990488) (lf 32804497468) (lf 33342990488) (lf 33342990488)) (node (lf 203023) (lf 16790399774762) (lf 203023) (lf 203023))) (node (node (lf 7656975893) (lf 6415119933788176) (lf 7656975893) (lf 7656975893)) (node (lf 17205419664554) (lf 14179322862636) (lf 17205419664554) (lf 17205419664554)) (node (lf 30722597) (lf 11015017211916) (lf 30722597) (lf 30722597)) (lf 199997))) (node (node (node (lf 6836920372497540) (lf 221567) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 10347921624810502) (lf 8949632767390744) (lf 10347921624810502) (lf 10347921624810502)) (node (lf 15833180767366) (lf 14521856968712) (lf 15833180767366) (lf 15833180767366)) (node (lf 62511312) (lf 16236883769358) (lf 62511312) (lf 62511312))) (node (node (lf 44898955) (lf 21918957598) (lf 44898955) (lf 44898955)) (node (lf 6051088909) (lf 17480549957660) (lf 6051088909) (lf 6051088909)) (node (lf 124627) (lf 28363485222) (lf 124627) (lf 124627)) (node (lf 66975467) (lf 22027460644) (lf 66975467) (lf 66975467))) (node (node (lf 28093784717) (lf 17480559688768) (lf 28093784717) (lf 28093784717)) (node (lf 64309909) (lf 8948672842192936) (lf 64309909) (lf 64309909)) (node (lf 128723) (lf 9776435043336) (lf 128723) (lf 128723)) (node (lf 212253) (lf 32779563056) (lf 212253) (lf 212253))) (node (node (lf 14864921996424) (lf 12526291020816) (lf 14864921996424) (lf 14864921996424)) (node (lf 8740695583) (lf 24452829238) (lf 8740695583) (lf 8740695583)) (node (lf 29150759) (lf 6696319497816076) (lf 29150759) (lf 29150759)) (lf 211277))) (node (node (node (lf 51714693) (lf 14594739316752) (lf 51714693) (lf 51714693)) (node (lf 5513169417) (lf 17475181264920) (lf 5513169417) (lf 5513169417)) (node (lf 61710027) (lf 29967278092) (lf 61710027) (lf 61710027)) (node (lf 64349909) (lf 14313536385044) (lf 64349909) (lf 64349909))) (node (node (lf 23257750155) (lf 17480963652648) (lf 23257750155) (lf 23257750155)) (node (lf 31855040165) (lf 6415121812836382) (lf 31855040165) (lf 31855040165)) (node (lf 42567) (lf 14526160865322) (lf 42567) (lf 42567)) (node (lf 17077952063) (lf 16377276037156) (lf 17077952063) (lf 17077952063))) (node (node (lf 3898878483) (lf 33317503011) (lf 3898878483) (lf 3898878483)) (node (lf 33201942195) (lf 14591099703336) (lf 33201942195) (lf 33201942195)) (node (lf 65119) (lf 7329775102217224) (lf 65119) (lf 65119)) (node (lf 200999) (lf 16795500060720) (lf 200999) (lf 200999))) (node (node (lf 9996488740972556) (lf 17061789077520) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 34276212383) (lf 13219129229370) (lf 34276212383) (lf 34276212383)) (node (lf 65393383) (lf 8385581687526412) (lf 65393383) (lf 65393383)) (lf 214359))) (node (node (node (lf 43855495) (lf 26212352024) (lf 43855495) (lf 43855495)) (node (lf 14105727497) (lf 14591099686940) (lf 14105727497) (lf 14105727497)) (node (lf 10892383815) (lf 28358762516) (lf 10892383815) (lf 10892383815)) (node (lf 65400551) (lf 27959271472) (lf 65400551) (lf 65400551))) (node (node (lf 38084231) (lf 17480964701228) (lf 38084231) (lf 38084231)) (node (lf 62750351) (lf 12528176360478) (lf 62750351) (lf 62750351)) (node (lf 126615) (lf 16383602121778) (lf 126615) (lf 126615)) (node (lf 203659) (lf 16240104994854) (lf 203659) (lf 203659))) (node (node (lf 6565395) (lf 10877012555792) (lf 6565395) (lf 6565395)) (node (lf 10981929802813464) (lf 6768204365984812) (lf 10981929802813464) (lf 10981929802813464)) (node (lf 117443) (lf 13074970474504) (lf 117443) (lf 117443)) (node (lf 208177) (lf 16244131530812) (lf 208177) (lf 208177))) (node (node (lf 7824008820896910) (lf 20426274840) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 8740696625) (lf 7473268886903872) (lf 8740696625) (lf 8740696625)) (node (lf 65918635) (lf 16236615331852) (lf 65918635) (lf 65918635)) (lf 209251)))) (node (node (node (node (lf 69253) (lf 209269) (lf 69253) (lf 69253)) (node (lf 10276865685341188) (lf 11840176281624) (lf 10276865685341188) (lf 10276865685341188)) (node (lf 22319685) (lf 17070110589006) (lf 22319685) (lf 22319685)) (node (lf 122599) (lf 11426507803662) (lf 122599) (lf 122599))) (node (node (lf 5921439234722948) (lf 33328787484) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 61692587) (lf 17479207775260) (lf 61692587) (lf 61692587)) (node (lf 13040393801) (lf 28362960932) (lf 13040393801) (lf 13040393801)) (node (lf 33484826840) (lf 8174203796737060) (lf 33484826840) (lf 33484826840))) (node (node (lf 9575649051678728) (lf 17067437518906) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 10774259677545490) (lf 8740314044999710) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 42523) (lf 15971293122640) (lf 42523) (lf 42523)) (node (lf 213265) (lf 15965762910250) (lf 213265) (lf 213265))) (node (node (lf 9857674860046344) (lf 11564224630800) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 8809174868251802) (lf 8951422158153772) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 61196997) (lf 6695219986180108) (lf 61196997) (lf 61196997)) (lf 211265))) (node (node (node (lf 9703941) (lf 21915252752) (lf 9703941) (lf 9703941)) (node (lf 48059047) (lf 13214565826584) (lf 48059047) (lf 48059047)) (node (lf 14112034313) (lf 14523736024072) (lf 14112034313) (lf 14112034313)) (node (lf 30729779) (lf 13078214245396) (lf 30729779) (lf 30729779))) (node (node (lf 53302923) (lf 17480961031198) (lf 53302923) (lf 53302923)) (node (lf 14641550861) (lf 33317490716) (lf 14641550861) (lf 14641550861)) (node (lf 6128983214411523140) (lf 14526159816742) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 65923821) (lf 16239836553252) (lf 65923821) (lf 65923821))) (node (node (lf 14313150027912) (lf 51167304) (lf 14313150027912) (lf 14313150027912)) (node (lf 32795871380) (lf 7471616398224424) (lf 32795871380) (lf 32795871380)) (node (lf 128667) (lf 21510516744) (lf 128667) (lf 128667)) (node (lf 213279) (lf 31165806640) (lf 213279) (lf 213279))) (node (node (lf 15481371) (lf 6768200607888400) (lf 15481371) (lf 15481371)) (node (lf 17062196791) (lf 14180665039926) (lf 17062196791) (lf 17062196791)) (node (lf 61198023) (lf 8314800625960972) (lf 61198023) (lf 61198023)) (lf 210255))) (node (node (node (lf 69127) (lf 17480957361168) (lf 69127) (lf 69127)) (node (lf 14105727527) (lf 12528165338140) (lf 14105727527) (lf 14105727527)) (node (lf 28612109) (lf 29967284236) (lf 28612109) (lf 28612109)) (node (lf 127733) (lf 13491071125540) (lf 127733) (lf 127733))) (node (node (lf 11839114384516) (lf 13217267744812) (lf 11839114384516) (lf 11839114384516)) (node (lf 31720821924) (lf 8737290388000798) (lf 31720821924) (lf 31720821924)) (node (lf 6165082517612825622) (lf 16795916888106) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 17557083503806) (lf 11704603792422) (lf 17557083503806) (lf 17557083503806))) (node (node (lf 11416119813) (lf 34124382243) (lf 11416119813) (lf 11416119813)) (node (lf 16929599868054) (lf 14591102855208) (lf 16929599868054) (lf 16929599868054)) (node (lf 114335) (lf 7330049980126216) (lf 114335) (lf 114335)) (node (lf 208167) (lf 25517652024) (lf 208167) (lf 208167))) (node (node (lf 5119330265992800268) (lf 8740312165951504) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 50165407) (lf 17479744655418) (lf 50165407) (lf 50165407)) (node (lf 61196969) (lf 18806235148) (lf 61196969) (lf 61196969)) (lf 215387))) (node (node (node (lf 9804452359) (lf 22591328284) (lf 9804452359) (lf 9804452359)) (node (lf 31317118629) (lf 12530044393500) (lf 31317118629) (lf 31317118629)) (node (lf 14918913551) (lf 14525349788692) (lf 14918913551) (lf 14918913551)) (node (lf 66973415) (lf 41973816) (lf 66973415) (lf 66973415))) (node (node (lf 41754251) (lf 14182432414774) (lf 41754251) (lf 41754251)) (node (lf 31993713806) (lf 7260783699850270) (lf 31993713806) (lf 31993713806)) (node (lf 23374409) (lf 28371355704) (lf 23374409) (lf 23374409)) (node (lf 207763) (lf 12254897004586) (lf 207763) (lf 207763))) (node (node (lf 14433815) (lf 12801165244432) (lf 14433815) (lf 14433815)) (node (lf 8471737907) (lf 13217243889708) (lf 8471737907) (lf 8471737907)) (node (lf 120515) (lf 16236078462984) (lf 120515) (lf 120515)) (node (lf 205107) (lf 16245742149692) (lf 205107) (lf 205107))) (node (node (lf 25946308249) (lf 10878103600152) (lf 25946308249) (lf 25946308249)) (node (lf 17070649) (lf 14594324080704) (lf 17070649) (lf 17070649)) (node (lf 25028547102764) (lf 13487825778700) (lf 25028547102764) (lf 25028547102764)) (lf 204137)))) (node (node (node (node (lf 99973) (lf 215971) (lf 99973) (lf 99973)) (node (lf 10280714512909316) (lf 12527371054104) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 30653383812) (lf 17483234328660) (lf 30653383812) (lf 30653383812)) (node (lf 66969323) (lf 19074670606) (lf 66969323) (lf 66969323))) (node (node (lf 11565311005318) (lf 13423424854046) (lf 11565311005318) (lf 11565311005318)) (node (lf 61699755) (lf 24989692956) (lf 61699755) (lf 61699755)) (node (lf 21271057) (lf 14526159292452) (lf 21271057) (lf 21271057)) (node (lf 128635) (lf 6696735035905060) (lf 128635) (lf 128635))) (node (node (lf 19499129481) (lf 25812570176) (lf 19499129481) (lf 19499129481)) (node (lf 49112723) (lf 8953894180286494) (lf 49112723) (lf 49112723)) (node (lf 6237280849675981850) (lf 11013942417416) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 202005) (lf 7331841249937450) (lf 202005) (lf 202005))) (node (node (lf 21649239689) (lf 6767238535206928) (lf 21649239689) (lf 21649239689)) (node (lf 8740166173) (lf 12806269203510) (lf 8740166173) (lf 8740166173)) (node (lf 62245541) (lf 21511567372) (lf 62245541) (lf 62245541)) (lf 219457))) (node (node (node (lf 18094597) (lf 13423421184016) (lf 18094597) (lf 18094597)) (node (lf 31052354215) (lf 20426297368) (lf 31052354215) (lf 31052354215)) (node (lf 14114132489) (lf 15971274248200) (lf 14114132489) (lf 14114132489)) (node (lf 8813030826419378) (lf 11289874155540) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 6047406603) (lf 13216730873896) (lf 6047406603) (lf 6047406603)) (node (lf 8200149517) (lf 17070110579740) (lf 8200149517) (lf 8200149517)) (node (lf 7755433910044820) (lf 16795915839526) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 65661148) (lf 14315683868708) (lf 65661148) (lf 65661148))) (node (node (lf 75283) (lf 27700019278) (lf 75283) (lf 75283)) (node (lf 8470687283) (lf 8949634914874408) (lf 8470687283) (lf 8470687283)) (node (lf 49757) (lf 5992631513925640) (lf 49757) (lf 49757)) (node (lf 220447) (lf 13494536666160) (lf 220447) (lf 220447))) (node (node (lf 41760403) (lf 8949631693648912) (lf 41760403) (lf 41760403)) (node (lf 50691771) (lf 8740317266225206) (lf 50691771) (lf 50691771)) (node (lf 60657319) (lf 11701114131468) (lf 60657319) (lf 60657319)) (lf 221519))) (node (node (node (lf 18619911) (lf 13423423281176) (lf 18619911) (lf 18619911)) (node (lf 7663276581) (lf 21231582236) (lf 7663276581) (lf 7663276581)) (node (lf 24414733) (lf 14522663851022) (lf 24414733) (lf 24414733)) (node (lf 125669) (lf 22322116646) (lf 125669) (lf 125669))) (node (node (lf 73231) (lf 26217582636) (lf 73231) (lf 73231)) (node (lf 44912271) (lf 11840975296542) (lf 44912271) (lf 44912271)) (node (lf 126681) (lf 55343152) (lf 126681) (lf 126681)) (node (lf 33354305) (lf 22295896102) (lf 33354305) (lf 33354305))) (node (node (lf 40184467) (lf 17488075881592) (lf 40184467) (lf 40184467)) (node (lf 16257413687) (lf 8953895522463784) (lf 16257413687) (lf 16257413687)) (node (lf 58981) (lf 14311925768200) (lf 58981) (lf 58981)) (node (lf 203051) (lf 31972685880) (lf 203051) (lf 203051))) (node (node (lf 10069198377858070) (lf 8953892301238288) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 66944695) (lf 17067426234426) (lf 66944695) (lf 66944695)) (node (lf 120427) (lf 15961736372236) (lf 120427) (lf 120427)) (lf 213345))) (node (node (node (lf 9808650761) (lf 24470383644) (lf 9808650761) (lf 9808650761)) (node (lf 31182900388) (lf 14179318126620) (lf 31182900388) (lf 31182900388)) (node (lf 6020685853485730830) (lf 16246155302932) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 127609) (lf 25543343164) (lf 127609) (lf 127609))) (node (node (lf 7258857692533894) (lf 17066900647990) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 8737020433) (lf 8949633572697118) (lf 8737020433) (lf 8737020433)) (node (lf 31769177) (lf 31999188024) (lf 31769177) (lf 31769177)) (node (lf 198921) (lf 14316489170986) (lf 198921) (lf 198921))) (node (node (lf 48050839) (lf 19352533008) (lf 48050839) (lf 48050839)) (node (lf 7932237339) (lf 8738941534502956) (lf 7932237339) (lf 7932237339)) (node (lf 28627557) (lf 8177086256685064) (lf 28627557) (lf 28627557)) (node (lf 201017) (lf 16386939738172) (lf 201017) (lf 201017))) (node (node (lf 25812090008) (lf 6415121007530008) (lf 25812090008) (lf 25812090008)) (node (lf 50691232) (lf 17480549974080) (lf 50691232) (lf 50691232)) (node (lf 121517) (lf 16374054811660) (lf 121517) (lf 121517)) (lf 200045)))) (node (node (node (node (lf 83595) (lf 213919) (lf 83595) (lf 83595)) (node (lf 45435525) (lf 12802242671640) (lf 45435525) (lf 45435525)) (node (lf 19172871) (lf 15343269451784) (lf 19172871) (lf 19172871)) (node (lf 62773969) (lf 13075775780878) (lf 62773969) (lf 62773969))) (node (node (lf 11278859) (lf 13426109218846) (lf 11278859) (lf 11278859)) (node (lf 8200149547) (lf 14182002491420) (lf 8200149547) (lf 8200149547)) (node (lf 54893712) (lf 16383598451748) (lf 54893712) (lf 54893712)) (node (lf 128755) (lf 8315216164049956) (lf 128755) (lf 128755))) (node (node (lf 28089589385) (lf 25812582464) (lf 28089589385) (lf 28089589385)) (node (lf 8527424342803602) (lf 11842317473832) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 128733) (lf 9638996088840) (lf 128733) (lf 128733)) (node (lf 213273) (lf 25517649968) (lf 213273) (lf 213273))) (node (node (lf 11015690987656) (lf 8737563386861584) (lf 11015690987656) (lf 11015690987656)) (node (lf 97855) (lf 13218586066998) (lf 97855) (lf 97855)) (node (lf 118375) (lf 5992632050796556) (lf 118375) (lf 118375)) (lf 211273))) (node (node (node (lf 43324037) (lf 13426105548816) (lf 43324037) (lf 43324037)) (node (lf 8104935117636742) (lf 14588955371544) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 5912387943877872648) (lf 15346491738124) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 25579378755668) (lf 11702191019028) (lf 25579378755668) (lf 25579378755668))) (node (node (lf 11805197) (lf 26216546344) (lf 11805197) (lf 11805197)) (node (lf 14645746213) (lf 33317503004) (lf 14645746213) (lf 14645746213)) (node (lf 45651) (lf 28364533802) (lf 45651) (lf 45651)) (node (lf 130687) (lf 13491047004196) (lf 130687) (lf 130687))) (node (node (lf 40708755) (lf 28505325652) (lf 40708755) (lf 40708755)) (node (lf 5588619561984091158) (lf 13216713310248) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 47645) (lf 8314800089090056) (lf 47645) (lf 47645)) (node (lf 204069) (lf 16244131530800) (lf 204069) (lf 204069))) (node (node (lf 49100427) (lf 8738937776406544) (lf 49100427) (lf 49100427)) (node (lf 25954184863) (lf 8953897401511990) (lf 25954184863) (lf 25954184863)) (node (lf 12674634408839208) (lf 6907838048785420) (lf 12674634408839208) (lf 12674634408839208)) (lf 217429))) (node (node (node (lf 39654023) (lf 13426107645976) (lf 39654023) (lf 39654023)) (node (lf 14107824677) (lf 12529507520540) (lf 14107824677) (lf 14107824677)) (node (lf 11688643993831436) (lf 14525348215822) (lf 11688643993831436) (lf 11688643993831436)) (node (lf 31780407) (lf 41971760) (lf 31780407) (lf 31780407))) (node (node (lf 21378702987) (lf 26217594924) (lf 21378702987) (lf 21378702987)) (node (lf 62740111) (lf 8948671500015646) (lf 62740111) (lf 62740111)) (node (lf 108183) (lf 14525357653042) (lf 108183) (lf 108183)) (node (lf 199555) (lf 15965226037286) (lf 199555) (lf 199555))) (node (node (lf 55915157) (lf 6765864145661968) (lf 55915157) (lf 55915157)) (node (lf 8739115545) (lf 7471616935095340) (lf 8739115545) (lf 8739115545)) (node (lf 58987) (lf 7330599735944200) (lf 58987) (lf 58987)) (node (lf 198961) (lf 16243326221372) (lf 198961) (lf 198961))) (node (node (lf 25677872783) (lf 12527360030744) (lf 25677872783) (lf 25677872783)) (node (lf 98881) (lf 14594320928832) (lf 98881) (lf 98881)) (node (lf 29152811) (lf 12250873095180) (lf 29152811) (lf 29152811)) (lf 220075))) (node (node (node (lf 4758337233296296964) (lf 26222821404) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 87595) (lf 17477865592860) (lf 87595) (lf 87595)) (node (lf 7825252091006094) (lf 41985584) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 31779385) (lf 31717382204) (lf 31779385) (lf 31779385))) (node (node (lf 10876100109) (lf 13219146793018) (lf 10876100109) (lf 10876100109)) (node (lf 20897309151248) (lf 14589757526046) (lf 20897309151248) (lf 20897309151248)) (node (lf 31765017) (lf 28374507580) (lf 31765017) (lf 31765017)) (node (lf 199949) (lf 16790399770666) (lf 199949) (lf 199949))) (node (node (lf 48049799) (lf 10877029858320) (lf 48049799) (lf 48049799)) (node (lf 25684698779) (lf 23110651948) (lf 25684698779) (lf 25684698779)) (node (lf 30726757) (lf 11014211902476) (lf 30726757) (lf 30726757)) (lf 210235)) (node (node (lf 20003) (lf 11565298372632) (lf 20003) (lf 20003)) (node (lf 50691232) (lf 17070915889224) (lf 50691232) (lf 50691232)) (node (lf 25166254492750) (lf 8176262159829004) (lf 25166254492750) (lf 25166254492750)) (lf 197999))))) (node (node (node (node (node (lf 9735) (lf 200053) (lf 9735) (lf 9735)) (node (lf 87715) (lf 6767239608948760) (lf 87715) (lf 87715)) (node (lf 102083) (lf 14596203128910) (lf 102083) (lf 102083)) (node (lf 122603) (lf 5992632319232014) (lf 122603) (lf 122603))) (node (node (lf 22720877189) (lf 28496930844) (lf 22720877189) (lf 22720877189)) (node (lf 10492234942923786) (lf 14592978742300) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 21274185) (lf 14522669618212) (lf 21274185) (lf 21274185)) (node (lf 33485089513) (lf 11429457447972) (lf 33485089513) (lf 33485089513))) (node (node (lf 10876099081) (lf 14594750326842) (lf 10876099081) (lf 10876099081)) (node (lf 10770410849977362) (lf 14177443814430) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 47691) (lf 15971288404030) (lf 47691) (lf 47691)) (node (lf 206095) (lf 13079533877290) (lf 206095) (lf 206095))) (node (node (lf 7656975881) (lf 6766963657297936) (lf 7656975881) (lf 7656975881)) (node (lf 17205419664538) (lf 8739903607184428) (lf 17205419664538) (lf 17205419664538)) (node (lf 26511909) (lf 5991532539160588) (lf 26511909) (lf 26511909)) (lf 203069))) (node (node (node (lf 68101) (lf 205185) (lf 68101) (lf 68101)) (node (lf 10351222039006754) (lf 13214559535128) (lf 10351222039006754) (lf 10351222039006754)) (node (lf 10890808901) (lf 14522125405192) (lf 10890808901) (lf 10890808901)) (node (lf 62509264) (lf 16374323247118) (lf 62509264) (lf 62509264))) (node (node (lf 53287563) (lf 26213924894) (lf 53287563) (lf 53287563)) (node (lf 14641550885) (lf 27669336092) (lf 14641550885) (lf 14641550885)) (node (lf 108179) (lf 28363487270) (lf 108179) (lf 108179)) (node (lf 66975419) (lf 13491046998052) (lf 66975419) (lf 66975419))) (node (node (lf 28093784713) (lf 17480969944128) (lf 28093784713) (lf 28093784713)) (node (lf 46745748) (lf 6556822717099048) (lf 46745748) (lf 46745748)) (node (lf 108187) (lf 7328125834763272) (lf 108187) (lf 108187)) (node (lf 215325) (lf 25517652016) (lf 215325) (lf 215325))) (node (node (lf 14864921995400) (lf 12526297312272) (lf 14864921995400) (lf 14864921995400)) (node (lf 17062723127) (lf 17066889351222) (lf 17062723127) (lf 17062723127)) (node (lf 27037223) (lf 6907425731921932) (lf 27037223) (lf 27037223)) (lf 212301))) (node (node (node (lf 43330181) (lf 21915287568) (lf 43330181) (lf 43330181)) (node (lf 14103629349) (lf 8953893374980120) (lf 14103629349) (lf 14103629349)) (node (lf 54367883) (lf 18812270604) (lf 54367883) (lf 54367883)) (node (lf 125683) (lf 22053675044) (lf 125683) (lf 125683))) (node (node (lf 23257750149) (lf 12530072972332) (lf 23257750149) (lf 23257750149)) (node (lf 31855040141) (lf 6766965536346142) (lf 31855040141) (lf 31855040141)) (node (lf 42519) (lf 15971283161130) (lf 42519) (lf 42519)) (node (lf 6885977045520137278) (lf 7331840444631076) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 11416119827) (lf 33328787552) (lf 11416119827) (lf 11416119827)) (node (lf 13081309170838) (lf 22573781032) (lf 13081309170838) (lf 13081309170838)) (node (lf 48671) (lf 8174200038640648) (lf 48671) (lf 48671)) (node (lf 202023) (lf 16798721298480) (lf 202023) (lf 202023))) (node (node (lf 9998687764228108) (lf 17474107510800) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 50165431) (lf 8738943413551162) (lf 50165431) (lf 50165431)) (node (lf 61197993) (lf 8596687921632268) (lf 61197993) (lf 61197993)) (lf 217431))) (node (node (node (lf 52252295) (lf 17068642594840) (lf 52252295) (lf 52252295)) (node (lf 14107824649) (lf 22573764636) (lf 14107824649) (lf 14107824649)) (node (lf 14919441935) (lf 14523739169812) (lf 14919441935) (lf 14919441935)) (node (lf 65400503) (lf 31180509232) (lf 65400503) (lf 65400503))) (node (node (lf 41755279) (lf 13425310200886) (lf 41755279) (lf 41755279)) (node (lf 25546017934) (lf 8738252460682270) (lf 25546017934) (lf 25546017934)) (node (lf 8670640303869078) (lf 55343160) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 204035) (lf 16377544472614) (lf 204035) (lf 204035))) (node (node (lf 8139287) (lf 11564209944592) (lf 8139287) (lf 8139287)) (node (lf 10985779033828392) (lf 12804933317676) (lf 10985779033828392) (lf 10985779033828392)) (node (lf 120551) (lf 13487288907784) (lf 120551) (lf 120551)) (node (lf 197939) (lf 16381571008572) (lf 197939) (lf 197939))) (node (node (lf 7824008820894862) (lf 17062862796824) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 17071673) (lf 14182007217216) (lf 17071673) (lf 17071673)) (node (lf 61707947) (lf 16374054809612) (lf 61707947) (lf 61707947)) (lf 199017)))) (node (node (node (node (lf 71301) (lf 203659) (lf 71301) (lf 71301)) (node (lf 10280714513697314) (lf 8737564460603416) (lf 10280714513697314) (lf 10280714513697314)) (node (lf 5840189336398889988) (lf 17482429022286) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 66969295) (lf 6696457205206030) (lf 66969295) (lf 66969295))) (node (node (lf 10464723799172) (lf 33337176092) (lf 10464723799172) (lf 10464723799172)) (node (lf 25144153739) (lf 13219120837660) (lf 25144153739) (lf 25144153739)) (node (lf 10892382737) (lf 28362962980) (lf 10892382737) (lf 10892382737)) (node (lf 17144231350488) (lf 11704335356964) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 9575653213215756) (lf 17068651507770) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 49114803) (lf 8951420279105566) (lf 49114803) (lf 49114803)) (node (lf 63051) (lf 16383609986128) (lf 63051) (lf 63051)) (node (lf 216337) (lf 16240641865770) (lf 216337) (lf 216337))) (node (node (lf 9857679021583380) (lf 8737288508952592) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 8740173357) (lf 17065547186220) (lf 8740173357) (lf 8740173357)) (node (lf 61196965) (lf 11291505739788) (lf 61196965) (lf 61196965)) (lf 213313))) (node (node (node (lf 18092549) (lf 26210220048) (lf 18092549) (lf 18092549)) (node (lf 44387975) (lf 8738938850148376) (lf 44387975) (lf 44387975)) (node (lf 14114132549) (lf 28355620872) (lf 14114132549) (lf 14114132549)) (node (lf 64875251) (lf 14315164835860) (lf 64875251) (lf 64875251))) (node (node (lf 7118946179815563) (lf 11842341328936) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 8200149541) (lf 34124369948) (lf 8200149541) (lf 8200149541)) (node (lf 6128138514200037396) (lf 15971282112550) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 64346845) (lf 16377276031012) (lf 64346845) (lf 64346845))) (node (node (lf 14315164081292) (lf 33337176136) (lf 14315164081292) (lf 14315164081292)) (node (lf 32795871380) (lf 12529518537768) (lf 32795871380) (lf 32795871380)) (node (lf 8811378329097370) (lf 21510518792) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 215327) (lf 31703726128) (lf 215327) (lf 215327))) (node (node (lf 8140307) (lf 7471888054907920) (lf 8140307) (lf 8140307)) (node (lf 17062196767) (lf 8739904949361718) (lf 17062196767) (lf 17062196767)) (node (lf 61197991) (lf 5992769489751052) (lf 61197991) (lf 61197991)) (lf 213327))) (node (node (node (lf 3936775) (lf 26212317208) (lf 3936775) (lf 3936775)) (node (lf 7661178377) (lf 13215362726940) (lf 7661178377) (lf 7661178377)) (node (lf 28615237) (lf 14519711049742) (lf 28615237) (lf 28615237)) (node (lf 65399525) (lf 14315704852516) (lf 65399525) (lf 65399525))) (node (node (lf 23123270282) (lf 13217242578988) (lf 23123270282) (lf 23123270282)) (node (lf 31720821900) (lf 8948396622106654) (lf 31720821900) (lf 31720821900)) (node (lf 111315) (lf 28366627888) (lf 111315) (lf 111315)) (node (lf 17556546632894) (lf 11704606938150) (lf 17556546632894) (lf 17556546632894))) (node (node (lf 9712814068605956) (lf 34134096992) (lf 9712814068605956) (lf 9712814068605956)) (node (lf 16930540702870) (lf 8951421621282856) (lf 16930540702870) (lf 16930540702870)) (node (lf 12391577405141072) (lf 18268315656) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 214313) (lf 26324531256) (lf 214313) (lf 214313))) (node (node (lf 9998691925764108) (lf 8951418400057360) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 66944699) (lf 14593518774330) (lf 66944699) (lf 66944699)) (node (lf 33481411241) (lf 13075507339276) (lf 33481411241) (lf 33481411241)) (lf 221531))) (node (node (node (lf 9804452357) (lf 26216517660) (lf 9804452357) (lf 9804452357)) (node (lf 31317118601) (lf 12804923349020) (lf 31317118601) (lf 31317118601)) (node (lf 6020685853485732934) (lf 14526155098132) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 66973367) (lf 25543343160) (lf 66973367) (lf 66973367))) (node (node (lf 54337163) (lf 14594749278262) (lf 54337163) (lf 54337163)) (node (lf 31993711758) (lf 7471889933956126) (lf 31993711758) (lf 31993711758)) (node (lf 31765077) (lf 28374507576) (lf 31765077) (lf 31765077)) (node (lf 208131) (lf 22831718442) (lf 208131) (lf 208131))) (node (node (lf 40185491) (lf 13213483677712) (lf 40185491) (lf 40185491)) (node (lf 8471737899) (lf 7261197895761964) (lf 8471737899) (lf 8471737899)) (node (lf 124611) (lf 16373517940744) (lf 124611) (lf 124611)) (node (lf 210231) (lf 16795500060732) (lf 210231) (lf 210231))) (node (node (lf 25946308241) (lf 8736602387921944) (lf 25946308241) (lf 25946308241)) (node (lf 17070641) (lf 8740318608402496) (lf 17070641) (lf 17070641)) (node (lf 121579) (lf 14312462645260) (lf 121579) (lf 121579)) (lf 207209)))) (node (node (node (node (lf 71303) (lf 219513) (lf 71303) (lf 71303)) (node (lf 45437605) (lf 8738251655375896) (lf 45437605) (lf 45437605)) (node (lf 15696546595972) (lf 8953901428043860) (lf 15696546595972) (lf 15696546595972)) (node (lf 66969319) (lf 14312731074574) (lf 66969319) (lf 66969319))) (node (node (lf 11565311005316) (lf 12528863702046) (lf 11565311005316) (lf 11565311005316)) (node (lf 8245948021818506) (lf 17067426214940) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 25469457) (lf 14527769911332) (lf 25469457) (lf 25469457)) (node (lf 33355371) (lf 6907841270010916) (lf 33355371) (lf 33355371))) (node (node (lf 21647138445) (lf 26222825536) (lf 21647138445) (lf 21647138445)) (node (lf 63796915) (lf 6415398032922664) (lf 63796915) (lf 63796915)) (node (lf 114397) (lf 5990982246471688) (lf 114397) (lf 114397)) (node (lf 205077) (lf 8317003675764778) (lf 205077) (lf 205077))) (node (node (lf 21649238665) (lf 11839096248336) (lf 21649238665) (lf 21649238665)) (node (lf 11122667829090332) (lf 12806275494966) (lf 11122667829090332) (lf 11122667829090332)) (node (lf 64342725) (lf 13078212148236) (lf 64342725) (lf 64342725)) (lf 222127))) (node (node (node (lf 18098693) (lf 13424763366416) (lf 18098693) (lf 18098693)) (node (lf 48057991) (lf 17475181252632) (lf 48057991) (lf 48057991)) (node (lf 5912387943877872708) (lf 16246152157192) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 125557) (lf 7329639273875476) (lf 125557) (lf 125557))) (node (node (lf 7608843) (lf 13426111840296) (lf 7608843) (lf 7608843)) (node (lf 14645748269) (lf 28479367196) (lf 14645748269) (lf 14645748269)) (node (lf 8600134121530516) (lf 28364529706) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 65657052) (lf 15964957601828) (lf 65657052) (lf 65657052))) (node (node (lf 6040083) (lf 17070130262094) (lf 6040083) (lf 6040083)) (node (lf 7664854567) (lf 13216707018792) (lf 7664854567) (lf 7664854567)) (node (lf 25475613) (lf 11288260397064) (lf 25475613) (lf 25475613)) (node (lf 198949) (lf 14319173532720) (lf 198949) (lf 198949))) (node (node (lf 41760395) (lf 13213485793296) (lf 41760395) (lf 41760395)) (node (lf 25954186911) (lf 8951423500331062) (lf 25954186911) (lf 25954186911)) (node (lf 8671741968485542) (lf 6274519346467852) (lf 8671741968485542) (lf 8671741968485542)) (lf 211285))) (node (node (node (lf 10235399) (lf 13424765463576) (lf 10235399) (lf 10235399)) (node (lf 6587435529) (lf 17063668104220) (lf 6587435529) (lf 6587435529)) (node (lf 28609037) (lf 14523737596942) (lf 28609037) (lf 28609037)) (node (lf 125653) (lf 14315973287974) (lf 125653) (lf 125653))) (node (node (lf 10611335695) (lf 14591657289772) (lf 10611335695) (lf 10611335695)) (node (lf 62740135) (lf 7470927861274654) (lf 62740135) (lf 62740135)) (node (lf 111255) (lf 58488880) (lf 111255) (lf 111255)) (node (lf 33342017) (lf 15965226033190) (lf 33342017) (lf 33342017))) (node (node (lf 28628560531) (lf 17488084270200) (lf 28628560531) (lf 28628560531)) (node (lf 7664849433) (lf 6556823253969964) (lf 7664849433) (lf 7664849433)) (node (lf 51747) (lf 15961199501320) (lf 51747) (lf 51747)) (node (lf 204075) (lf 32779565112) (lf 204075) (lf 204075))) (node (node (lf 10069198377858062) (lf 10878086297624) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 34275683999) (lf 17479744667706) (lf 34275683999) (lf 34275683999)) (node (lf 29153899) (lf 16236615327756) (lf 29153899) (lf 29153899)) (lf 215393))) (node (node (node (lf 9808654857) (lf 26220194844) (lf 9808654857) (lf 9808654857)) (node (lf 15965644998792) (lf 14591636559900) (lf 15965644998792) (lf 15965644998792)) (node (lf 28105873039) (lf 16383594257428) (lf 28105873039) (lf 28105873039)) (node (lf 16271600185) (lf 26348652604) (lf 16271600185) (lf 16271600185))) (node (node (lf 74257) (lf 17068650459190) (lf 74257) (lf 74257)) (node (lf 8737018385) (lf 13215364841502) (lf 8737018385) (lf 8737018385)) (node (lf 25473561) (lf 32804497464) (lf 25473561) (lf 25473561)) (node (lf 201993) (lf 15965762904106) (lf 201993) (lf 201993))) (node (node (lf 41758355) (lf 17061789054992) (lf 41758355) (lf 41758355)) (node (lf 5660817894048293914) (lf 8950047768608812) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 30724709) (lf 8317823746088968) (lf 30724709) (lf 30724709)) (lf 205113)) (node (node (lf 25812090000) (lf 6555858496933912) (lf 25812090000) (lf 25812090000)) (node (lf 99006) (lf 8953898743689280) (lf 99006) (lf 99006)) (node (lf 62245549) (lf 16786373244940) (lf 62245549) (lf 62245549)) (lf 203117)))) (node (node (node (node (lf 99979) (lf 210303) (lf 99979) (lf 99979)) (node (lf 60119717) (lf 7471889128649752) (lf 60119717) (lf 60119717)) (node (lf 5876288089845695494) (lf 14518904167432) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 62771921) (lf 13488094214158) (lf 62771921) (lf 62771921))) (node (node (lf 11279883) (lf 26213912606) (lf 11279883) (lf 11279883)) (node (lf 6588487181) (lf 14594320924700) (lf 6588487181) (lf 6588487181)) (node (lf 43603) (lf 14522670142502) (lf 43603) (lf 43603)) (node (lf 128747) (lf 8385584908751908) (lf 128747) (lf 128747))) (node (node (lf 28093784719) (lf 26222837824) (lf 28093784719) (lf 28093784719)) (node (lf 47008405) (lf 7470929203451944) (lf 47008405) (lf 47008405)) (node (lf 113307) (lf 7327988395808776) (lf 113307) (lf 113307)) (node (lf 214297) (lf 27938287664) (lf 214297) (lf 214297))) (node (node (lf 7610840062175368) (lf 8948669620967440) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 8740697655) (lf 7472305472045110) (lf 8740697655) (lf 8740697655)) (node (lf 29151847) (lf 11288797267980) (lf 29151847) (lf 29151847)) (lf 213321))) (node (node (node (lf 51712645) (lf 26210242576) (lf 51712645) (lf 51712645)) (node (lf 86569) (lf 8740313239693336) (lf 86569) (lf 86569)) (node (lf 5912387943877871624) (lf 14522663326732) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 25579782195284) (lf 19879976980) (lf 25579782195284) (lf 25579782195284))) (node (node (lf 11803141) (lf 17065021599784) (lf 11803141) (lf 11803141)) (node (lf 14641547789) (lf 34124382236) (lf 14641547789) (lf 14641547789)) (node (lf 45639) (lf 28364535850) (lf 45639) (lf 45639)) (node (lf 33355375) (lf 14315683870756) (lf 33355375) (lf 33355375))) (node (node (lf 47000211) (lf 17070935568468) (lf 47000211) (lf 47000211)) (node (lf 5588619149531696150) (lf 8738940997632040) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 113365) (lf 11425699351560) (lf 113365) (lf 113365)) (node (lf 207141) (lf 15970863194160) (lf 207141) (lf 207141))) (node (node (lf 12803069781130) (lf 8950044010512400) (lf 12803069781130) (lf 12803069781130)) (node (lf 34276212407) (lf 13219122937914) (lf 34276212407) (lf 34276212407)) (node (lf 12673603213496360) (lf 7330050516997132) (lf 12673603213496360) (lf 12673603213496360)) (lf 221525))) (node (node (node (lf 43848327) (lf 14182424550424) (lf 43848327) (lf 43848327)) (node (lf 14103628297) (lf 12804386476060) (lf 14103628297) (lf 14103628297)) (node (lf 11688645606020108) (lf 14521860114452) (lf 11688645606020108) (lf 11688645606020108)) (node (lf 33353271) (lf 41973808) (lf 33353271) (lf 33353271))) (node (node (lf 38084235) (lf 17065558470700) (lf 38084235) (lf 38084235)) (node (lf 50155151) (lf 6556821374921758) (lf 50155151) (lf 50155151)) (node (lf 114375) (lf 14527773581362) (lf 114375) (lf 114375)) (node (lf 199939) (lf 13078997006374) (lf 199939) (lf 199939))) (node (node (lf 55913093) (lf 7469551592681488) (lf 55913093) (lf 55913093)) (node (lf 16257413673) (lf 12530055408684) (lf 16257413673) (lf 16257413673)) (node (lf 58947) (lf 18269368328) (lf 58947) (lf 58947)) (node (lf 201009) (lf 16380765699132) (lf 201009) (lf 201009))) (node (node (lf 25677346447) (lf 20419983384) (lf 25677346447) (lf 25677346447)) (node (lf 8740698681) (lf 25795006528) (lf 8740698681) (lf 8740698681)) (node (lf 62773995) (lf 18806239244) (lf 62773995) (lf 62773995)) (lf 197987))) (node (node (node (lf 20573393543) (lf 42766364) (lf 20573393543) (lf 20573393543)) (node (lf 10488934528992266) (lf 12806265531420) (lf 10488934528992266) (lf 10488934528992266)) (node (lf 8389164252632206) (lf 25543353918) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 16271069753) (lf 32791128124) (lf 16271069753) (lf 16271069753))) (node (node (lf 6581132809) (lf 13426116558906) (lf 6581132809) (lf 6581132809)) (node (lf 20899323729936) (lf 21231603742) (lf 20899323729936) (lf 20899323729936)) (node (lf 65385173) (lf 31193878588) (lf 65385173) (lf 65385173)) (node (lf 203021) (lf 22832771114) (lf 203021) (lf 203021))) (node (node (lf 6414433838244998) (lf 8736601314180112) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 25684694683) (lf 17065547173932) (lf 25684694683) (lf 25684694683)) (node (lf 28625477) (lf 9776968768524) (lf 28625477) (lf 28625477)) (lf 212283)) (node (node (lf 22051) (lf 8737289582694424) (lf 22051) (lf 22051)) (node (lf 98976) (lf 17483234322504) (lf 98976) (lf 98976)) (node (lf 25168269071438) (lf 8316999649232908) (lf 25168269071438) (lf 25168269071438)) (lf 205711))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1908cfa6bd4f0b3c39ac22ac9a8a2d29af219c9ae26a683fe3b38f0a36e8ea2141813e7f34f0b6aa9ac20049a8a6b487d67ed9a5220b8ece11f8eba3c185f23c28d7707b83860649a3d1ccc7d63c39a9a0ff8ece1cc850120bdf6a6ae9fbe0079a8a3b3801211f9aaa6b0863e6949ad21f59fd23a88dba3ae8f0617c81ee20b8b4a6bc8d7669381f60699a3d3c2daaa1f58ece1cd4d773c39a9a3b39aaa05085ca68f9ae20e18d7520bdaaa6b09f6a6ae80126b487d63c38ece11f9fd23a88dba3c1863e694882e6a29a9a7d69a4e0508f097f4c82e04c8f0e6a29a9a0ff8ece004847e13f85067e48ab22ee9ae27d69af27f3c5ca693482f7da9aba04c801e3c39a9a0ff8ece3a18e8a36e8dc24028ea61418aa62ae8bb26bb8b2a18f8642694882e6bd5f6b04c8f0e6a683fe3b39f6a3a28dc23a984fe1b89ad17dac1327dd8f0e7da5f773c39a8a6a683fe3b3801211f8ab22ad85063a98eaa3708dca6b08e8a3b5866e7dd84497dada8a6a683fe004847e7da844d7edc63e7da9ab93c3daaa6b08f0e7e2c7d66b44f0f7e29ae23c383fa7e29ae26b08ece004847e6aa85b26939fa67ed5fcb36e9fc97e2dfce36e8e866b0801211f9f8a6a284da16b8c4d7f3cece004847e6aa9fcb3ae85f57f1c1f617c5fc30fe866e1845fbf10b80117eddf8a0299ae27ed84517eece8640c8eba17c4dbf36f80157edcb4a16d9af13b3c5326b49aaa14e9a9a15a8ece68f5f8b0fe8672113844a2d280a66bc85ba6935f7f02181a13c3c5a66a24edb7e88601004daaa101801214c8eda110808668f856a6b44edb00485326aa8b2a6bb85721509a3e6a68ecf0218e4305281a1379d0323b34d771f086de1cb4d673798e41004c0126b04c7b7df8ecd2abcd6628e8d75004dad23b69af66aa87d60049a3e7ed8c7a2a98aae2c19ae67db858a6a6813a1418ea236e8f063c29a5218f9f893c2da3e6b483861cd4c7b7ed8b2a0049a3e6aa9ad21f58eda6bd9f8a7ee8f0a162863e6a69a520ff813a0e187363c18f0e36e8dca3a890121418aba20bc82e31e5fbb0049a3e6aa9ad21f58eda6bd80960239ae6694838625587363c38dca4048cfa31f5f8b3b69aba7e28f0a02386557e2c4027ed9aaa6b487d61629f8a6a65fb72cd9aee0049a3e22b9ae57e7ccfa31d4f333cc90173ff9015004daaa6b487d60218f0a1619a9a0ff8012694863e6ae9f8b1b89f9e1ccdf8a1cc5f7f40c8f05004c0863c28eda6bd843e004882f25489566b982a3202882d004daaa6b487d60218f0a1648eda6bd9aee2be85866a68bb20ff9f7e2f68fe63fb8dba3728ea238a90121418c7e00180121b182a17dfceda6bd9aee2be8bb26aa930b2f685f67eb8fe93c2c4061108b1e2ca8c513b6dad23b69f7e1619a3e4c29aaa19286426949ac26ae838601887d610082721cb8f063c28f0e36e8dc23728ece3af8e2a18385f61ab829d4c2ceda7df858668f9aaa1909ac26ae87d61b69ae216c85a6693825a6a281f6124866e4c287764c35fb337e9faf40d8ebd7dfceda2cc9aaa1019f6e110864a190801e01380866949ac26ae9a3e0e187d67eb9a3e6b984061b5852e2f09f7d7ebc40209c872e3c18f0e36e8dca3b38e2a183829e19a86ae6b896321da96353b6cb326aa84066a683fe3b6844219286420219a526b09aba6b49a3e1f586e27e34edb6a683fe6aa84067eb9ad21678eda0219f9e3a88eaa192864236e8dca6949ac26ae8eba3b587d617f860e17d81ee199866e1319a8a6ba8b5e065802e11e4edb3b69a997ebda9a6b49fae3b6c6e23b65faf1649a3e6b49a9a0ff9aaa1929a521f79f8d3fdcde23fd5fab40c8e853a3cdca3a34fcb2b08de23f25f9f14c9f9e6aa5fa717d9fa33a190323ae42fb0be869d7e7df9e1409a3e2ec85926bb5f9f04e853e13f5f9b3a29f9740d8ea57e4c6de6b4460f09c860d3b6c6426ae4dd33748ed97e3c38604e85521cb84fe7e2df823c15f877e08df52cdc80a0258b3620a4e3320280962cd882d376cdda38c5f8340c8ea17dfc8ae6bb5f7b40d8ed17d0c402128866e7d09f770038615380cfa23805f7329f896d7dbc4060258b361105f6b19b9ac17d9cfee7d8d01e39d5f5f2f3815a14b4fc73728fc62b05f5b0ff80a61145f574108e557d4c99a397902a3e253eb1af86aa1b093e97d3c0a22d0845169dcc162b94f474018f451bec49a1209a751a2cc66104868a18e86f61be815d355cd563548ae57c2df0a0f49f4b0db80497d1c7d61b25f432d084557cfcfaa2e1d03a3dc4b832e18aa22e05f3b29d895e0e39f373dd902a3935f3329b838e2a79f2f392903a3ea5f2b22188b57c9c88e2415f233509f1f14487117c6cd4e3665f1769f9a9e1289aad7c4ce564108e351c2ca060d2434f3998fba411433b0d389ae0ce47071c28a5a1c15f0f2ec8bd97c2c2ee0da83d17c1df0654a871e53c5f071c8872a5b35f032a383567be4bef2f88bee2b95eff0dc83c57bec74a7bdc2da0ea5ef3051814e2975eef0fd8421) (ReplayFast.packedGroup 6 0x46691a283acaae3468be62f7a0756f0c372350879a1c49bc2839ccce82f82f616a869d6f0cd420dc871245796e62a68a6e2a296b26f0940e0b589ee14aa0e60fc932a0f280e207983225b78e3e248902a3eb9aed839ca9a07383d20bc89ca26b919a468a0e36f385de11ea0df2e28c9a3445bcf27289ae3069fd22ab8c363445bc335083721c48a9a0b89f6a0f483d64ca819e05d9bc236185ba6f360db0a596e27d6cc9a7d660d70aa9305834e0d25bb8db25c860d336aa0b336996e5590c7aa365515f590915e82c42b30af82b201260bf2a682f60dc83d182bc1760e346930ba868e1a589aa4c1846e0d182b6012468f1a389ca1a4600f0b39ff57ebccde80e4ea73a99fae17c564b2808341591ca3a28f870d58fca9a8034f7724f8a760a5a052393902a3dda0bd4c1c10a03f8049457d3064579646369964a58dca9634d8cde1df8d9558cd03a3bf562f24f881a256558701d81993b7d0423b74c2b30a94b53e0d0423e0899952dccd23368ae54f9c9ca3654f674018f654c1d62e52d963682ca0ae56193e64c196420d58a8e457964627a8a6e369964a34d8a9624b8a9e3e990423959ef61cea0b54f9d15e59183e259093e636986b65928d362a5963e81b96321dca0b558fc29658fa0cf32b8f0d832ce564108fa62448a9d831c2960c7563783187fe58d60c7457964636c9641830c93e29d82960c78e3a40e8f7282fc81a25760af82b964a82ec78a2a68d3682dcc2236660b3590915e5918db258d60af590915e3699645824ca9a1e89efd25bc2ba25b602f24d890158eccce346515f4579641458cb968268ae5457cc9a345a0924f9915e4588b962e2963a80ba0ab8268ae634e8d69829c9920c660a33958e5a410903a3918f6e3e5838e806e01a257609f2069d01826cbde34f8d6180bc9ee29fa02e58f608f2a6a08d825c9e624c8a9d824cc9a2818d1a3308d162d58c9a345915e4588b962b98bde2ab608f1db9efd7d6c9427d64e6b3cb8e69822ca5a35a6087397867a820d02a3b8607f3eba07b40a8e3d81dccca3308ae581ccd4235a5013407901181bc2d61d5a06d808e022395606f27b8a820d9a0460ea4d473528d462b9606b2528d4631a60672a089262a76063250896d817c2da802605b73787d673060570588251259c94225960530d687220e4604f0e4a04b7f28e397e2c3560b39f8a0ea60477c4831d80dc2ce802602f2a08a6624f94b60a58926206895e7cf9aed04bca961eca03504ac12a006812d7f6cb967f64c933318a963208c9234da02d7f9c29624f9fe5810c61e1c1603f331a03b2a5a03734d8d9580cc61e1c3602f364a02b3018c122b960272818341808d0423e9601f0db81ba0f05ff7278893e7fd4f2b3ed8fba3ca601b2258a2940fd04240f601707c838d804c61e1a5600f1e482f67bf5aeb1e59ae9802ca8e1d083660ea5a2b05d80e668a600721fa0033dc9fff40e8f3d7fed02a3dd5ff7258831e7fccf7240e8e397fbcd4e3318a961dc8d957facf7240e8e597f9c9627f8cf7640a8e4e0e45fdf2d48d917f6ccc62a58b8a2b98d4a3018d917f5ca9634d8cc63648c123018d1a7f4cc823248ae57f3cfba3995fcb40e8e497efce564108f197edc2ea33786957e4c3567c09f8b0e49f7739590423915f6b0b89efd7d6ca7e27f896d7bcccc63289af327f8d196bbc9ee2a7442301c84213a1c6c227e832137ac0f63a1903237a5aeb3539ae33378d952dacaee33d8b79033c40a2da80cd6b0c0820685abb1468ae5064c14a0645aab39c90363af85f939dce764078fee2f6458f2f0814a163852d6a6c5f26a2dfae39c5a533408b79069c156297419f067801e0695a4f2818345406c9ca0d14fd72ee8fd53c4cffe3c44fd704f85053c3ca7e35a4f0b7bc81a13b3df8239b4ea3407901231d4de37ea8e6d207c802255881d372ce727eb85f5370c3861cd4d272eb8bd91cdc13607d8185033c0ce11e40130049ad11cccde240640136aa9ac21f587361cc8ab22a980121369aea6b08ece11f9aaa17d8ec23728d023f58b791ccc0121cd84da6ba8dc22cf9af26b487323a89ae1345cd1626a8d25370dad200487361369aea6b08ece11f9aaa1f58dc21909af62bb8cfe17d8b7a3c1cec23b4d01e3f54ea317087351cccf0e6a69f921cc4dc33c39a9a6ae86e21ccdaaa1cc9ac136ec37a0dd804935dc3fe1b787c27e3482f02680491cdcf0e6a29a9a0ff8ece004847e6b08f0a1cd9aba19b844e3a28dc23a98ed26b486e27f08aba14047376b09aaa7e29fbe3c2882e3c39a8a6a68ece004847e6aa9ad210c863e6949a4e6bb8bb23a88dba3ae8f0617c8d761cd5a4f00484f230d9af26aa8f0e6b080126938ece11f9a9a6a28f0a2ee9fca3a8c3fe3a18ea2114800a1415a4f1f89aa937ed03637e4f0b004842e00484326b49a8a2d29af22ac8f0e6a683fe3b38f0a14085067e4813e7f39ae13c2daaa6b087d63c280126a28f0e6a683fe11f8ea23a98dba3708ee63a286ce112800a7dd9aba)) (q (ReplayFast.packedGroup 6 0xa5893e27b8a6e2a09aee7cc8fa63ea904240e8f923dca01914ad40e27b8a6e2a086ae0b5852a38f902a3eba1066bb60cb3319fd7281a1510cfc6c646691a27f5833e5b95fd72819fd5590cc92346433f1b182f25b2915e5bb96424ca833e56996da281a0ca85596b1832c9e61d78d3229b8a820d682da32fa12e3958e5a3978e66410903a40a8fba3e98f963e290462a7a17a363890a24688822858bf25b7899a2a4883223d564359096d982cccce3485f4b3268d15590ca6e2a089e682580ea24c8fae40a8f42281919a4688c9a4f98d1a3458cc22dc9162840887d40be11e4ca491f05d9b350cfca0646691a2042c3d60b88a9a07383c20da836e4c1833e6b0825103fc3d60b88a9a07382620f080fe042836a7d246c745782f25ba891e5b9940e1b189fa5b2835a36996ee59095a68428e364108e5640b564334d8a6e2a09ae25ac82d614a8e3e40a8fae2a7892e244932a85a96dd247c91e5ba82f245796e65b2835a29b95a636996ee34d89ea590932a84696d9590cd365698a8e3ed96de832902f34d8a9684596b233796413edca963078d9227081d680b491f5b996ea82c96ee34d9ae25ac8cba45786b229b8a9a85d932a86196da27a8a8234d919a4688b768258fb63eb8fba40a902e3d08d0a2478c6e5b7a09a3588c1e2f994b636461874ca89ea29b8a8229f96e224b8a9e3eb902a3d0a17e5b661832dc8d0985fcb7603a881a21f617734da16a5b783d65ba915e27a8a820b88a9a46691a25b68b762498836221a1764108f5a23888de06a8bf20f08d920da836e26a93060d2617b29b8a820d68a2a24f896e5b861773ce886e20696e285cca0225b5ae32a687ae6b8616f1ec8d9985aca9a30781d236489c280b616324f895d82ce0b25ba614b05d839583bc79e36560c71af86ba50760af0a59ff56f0dfca3c7422705d82253c3c83621e469329ea0ad0bcc2f2350915e1a4a0ee8529bc250686ba0b3a162395904238da0c627897123258f0d858c3562a39f020ea96be1d49aea5c860c7831831e5c482867d65bc385286926f089d627ba1665055bc31a4a0ee6f09aea36b91c6326861e194865602384422ca8aad6f0c69283b8d4236ba1626f0971a859ca7e83e61630bca0ee8528dae1a4915e3509bc20d58a8e50896c61ae82ce0a5a0467be614b1a48a0685291b646ea15f326a0e9856ca06346614b1a4a14a83b6157333a1533268d19853c4061945e6b2069e69852ca063268dae3468cc647291c683a61473318d19849c08e0b0610329f881a5b860ef46696e61a482f24578c9a83e8aae29f96e2275a0ee503a1021ab8d165ac8b12187a10f194a10e195469384986925c78daa84d9721850ce5e8208681375c0163e88dd56f3c7966f3469385086925c9a137350a1351a4cdae849437b187878e80c83760de869125bccae25b614336ca12584fcb122b9613b0b3831d84dc79e82d613330d8aad849e1265b9612f2a387627bd5aeb2a59ae9849d6ea0ed82f25ba89ea29b83562a38a968498e564108fa68418a9d84acc2236461273509aea84596b1848c93e0a18961847c19e05d892e6cd61172a3a115846c9ea2a38b7603aa09624c8fa63eb904240a8e563d0887a26483aa1cea0b60ed61177bda1131cea0b5843c08e110610b0b386c614a610724996d9840ca7e5b8893e29b83562a382ce0a5852a38e8e3e40e902a3928f723eb838e25788a26bb5bc31e79bc1386dfca38660ff4108f5983ecd423268d6980ccd4280c432731b8d090c5c326261831582dca9682d5f732509f71839c92229b8a82221821e3858e1e41090063d68fb2238897e2a7498326189821a0421f05d8916087491f2dd89f203a88362478879838cdaa5c860d336c9fb736b97257dac9ae2728d194f9ccca2e28d110edcda65bb42f30bc83b656c95a6350879e4f95bcf1879fb54f9dbc236c95b50edcd421e88a960ed93e683e5bc32a58cc6365452b0c880ee5b643b71e88a9635083721c482e20f485ba7c642f38349bc25c995ba7da82f21e482f683e42f35bb9f6a0dc8d42326879a1c4852a83e89ae27282f26f3a0e20ed91c62ab8d122e28c3611e85dd838dcc21f19cbd6f3c2f227289ae47191ca45785ee4cf81ce6f38d121778b8a11e5f6b45796ee8388a9a1e69f6a0f5933e06781766e687c66e760e32a685ee4cf83d61e69f696f0e0d26f0a0e236b95b17dccc967dc60e31e6a0e28398dae5c760e735083728398711838cd420dc879a1c4870e4578dae5af971e1d3a0fe14aa0fa83883f24cd85ee73060e30bc81ce27289ae46e841283860ff5af874e45786a22a69f6a0f5933617b9e3983ec3722a69efe0f4a0f707383f183cc9e2831496f2508a7e25b60d70b88a9a0f583c20d2834206ea0d56f0e0d2350915e56996ea0dc9bc283c870e83d940e1ab861e5ac60f735083721c48a9a0b883d20548a061c3919a4688c9a18a81e201282b60d1807a19860f345787925ac86ae503a0ef2818c9a83b5f1776b84ce7c560ef) (ReplayFast.packedGroup 6 0x7cedf3a5b85f333ea8b867cca1617ced4e2503829629d89e27cca1622e18faa2a796e57ccc81a5b65f0b2c6882169dcdc637f516340c8c4d0cfc33e53850531ab9ffd413c0c2273504322c88de83f8f4940ecb8a45850372a1a0190abca020ab50332ef9a7540aca8e7e2502729d9fe5407c3fe7e3500f2a69f09401c93e7ce50032a09f313ffc9da83b468b00d86893feca9280b4feb2a0a095108cb0e1084d272ba8d251bec4961be460f100860d3cbc4a67d343af2a383ad112c3fa11246171008615184c402184461b1008619114c3fa114444f0fe844d141c3fe14144ff0ff84fd142c3fe14245030ff8501143c3fe143441f0fd841d10ac3f610a48e32a188e1258c93e258495b24f89590e9ca8e0e943b32a383b1363ca8a36348eb2a188e9237ca8623748e72a188e5109c3f6109441b0fd84193c0cf2e3c04dc74078dc538ad01e38a4def4078ded3e4d0363e44dbf40d8dbd3f8d0364034e2740d8e2539cd03639c4fc340d8fe93d5d0063d54e1f4018e1d3cdd02a3cd4f8b40a90253e1d03a3e14f4f40e8f4d3c5d0423e24efb4108ef920fcf1620f4fbf3c590513e8cf164004f9f3c58fe1383cfa23834df33e88df13e6cffe4134eef3ff8eed38bcffe38b4ac340c8ac13e5d0323fe4e0740c8e052b0cfbe2b04f933f08ac128acf9e28a4f8f3e68a293e2cf9228a4f873e58a29266cf8e2664f373e28999377cf86266483f3cd883d005cdde0054dcf3738015371cdc600561172d084570fe8455844c2da0eaca8e0ea610b27b8a9f2a08a9d7beca8e7be5f732a59f7182cca0682c60b734da0b53f5c3fe3f55f1b2a59f197c9ca927c94823202882131ac94a31a42832538281110c406110447b102847925dc94225d496b250896925cc94225c48932048891209c80a209482b202882923eca9223e484b203884914bc40e14b48ff2a488fd23dca9223d49032a48901241ca922414da32a58da1364ca963644d9b2a58d9918ec41218e470b0ba87090f3ca9a0f343c32a683c17bfca9a7bf43c72a683c50f2ca9a0f24d972a58d95367ca9636760bf1e4a0bd81accd281a458f103858d7d7c40e7d760ef24aa17d838cb7234560933468d164f98cc245843d32a683d1807c73a27d601b0e98a222385fff0b59aef27b8a820c8a07e6bb5fdf09381297dcccda7f75f373298c8a80a564334d9ae158ccbde52d4fbb2d58ba53d6da3a6d984a66f84f4358c8e5904bccc604b42af0d0834a0ab93053c8ca9a8074eff31b8d153b8c8367ca88727ff8f4d3b5c2ea0d14e9f2a58d4e83b4e67800886d38fc2e282449f72a382ce0ea452b29d829681442f334f8d3a2b9410b0cf82f2457852a04289a226a8a0627f8e3e83889f5395d02a3d0495f24f82968149f362574e4b84c8d1538fd6fa5b397125068a1f03b86ba3b549f727d86ba36b942127de10a36b9641042c52a042896f34d8cc63d646ef2b99fd23308d11134cbe6806410b14a833e0bc915e04286ee134896e0cf852a45786ee5be941a03b8ed65c49f720a1831638e903a3928a7a814496f0cf852a042915e0bc86ee5b384d3134a1091bbc6a21aea15650144d329b8dae5c0942259080ee7dc828627d410b14a833e0bc915e287810a1a8a1565af410b45782f20cf852a287972245782f20cf852a28796ce04287220d6a15656c874634c8a8a1ed96be32f9efa0b68e5a3978e6640e902a3ee8efe3b890461bc868236384fa1118bf2174410b0cf915e0bc852a28796ce1d18d321c8835a5be91b646e810a4cd85ee03a87e63c68f1e3c8904240e902a3be8e4a3a786ee1828c9a25b9f4a5c48b7229d84d281484160a18659287ca1e1a88dae38f4a1f842a11229b8a822878dae5c095ba27989262a78fa64108e567c08e3d844c7461cf8e3f85596c5287ce3e1c88a6e36b91ca4718a1e2a085ee8258f2a1f9610b36b96d514ac33e14a89a226a9fb6838cd3684a60c76f087e5394cf2e394564350897025c680ee3b5ca760a589f70c5a04a814452b457833e3b5a0c60bc96427ed852a5be96ce56c941a27d80ee0b383227c4a009590cf72590601b2f78ae57ede01a7ed971d806cdb28384ed70cf82f23b5a01a5be60d334da111817cd363d6601b5908d362a5915e0bc833e3b596ce7c1971e1af89f23dc95b22a387423088d9232c8cde5afa05e0b68e56397904240a8f1a3e287e617b933625b8fb65c4970a24f88362664f7334d8f717bdcc8e5bfccaa80a56430bc833e3b5833e838971d3b5e0d214acd3614a8db25bf452b36c852a0d68f5a3378a6e2a096c21cf8f7256d9ef639590423e9a0963b58fb64ce4f732a58c2285b4f5b2a5a1293b5c9e629b8a8236c8a9e246970d38fcdae5c04a1f042933d1b1d01e3b5452b36c96d10cfd6e60cf86c60bc915e5038a6e2a096ca0d6852a5bb8a9634d8cc63648bf230796de3dc89fe5b896da24688366bb8e3e3e98a1e4108f5a2374f7333191a2466964114ad40e0d68d3214a96b285589fe5b896da2498e3f))) (q (q (ReplayFast.packedGroup 6 0xa18cae5b68976039881621c887e2648d026bb502f0c29ffe5b843b781fa0950cfc9c2241430b5b994e20c280da40b833e5ba94e2503a0963eba07a71796b20ed8eff34d8d9733787aa365433f538940e0a58a6e036830a0cf8ba23bf8fae825902f242902d717c2d61ada0f16bdc0da24b93296a6c81a29ca0068585a631d789f5696c08a20a5a470508199640cba234555a785f8961468c46a3388b6d2e7cd162e788293bfd40e2789ffa3bf8961466cd4e36551973d98e613e4cc6e8484e671e9a17533cccd61898c69149c5261c44b932228c0a23d48570dc83d120ec87e0c3e002256430b03683f10c1c076066802e04742fb4f9a0a90b4cb7a3e48fd10b2c14206840db036a1065b942b30b383560e942933e99f560e94257206a16222c81bb3d58f79037ca722068e6685840db037940e5b9829285b8fa683f80da0b189920b582ce5ac95a636996ee1eb8cde0f383c606a81d229696de0ac8da1036c0da50396e60a4a16e3eba07a3ea8b863e99f5627b8a82037833e0c6831e1ad96b25388a6e06e95a621596e232b82fa33e9c6106ec35606e40db0a4825650380da03596e685b8fae39582ca53840db037940e036830a0c19a59036d6e60a4940e09594e285b8fae39582ca0c480d90a4d6e60a482d25b89ffe5ba42d35388a6e50389ee7cca16d0accbf223a42935ba940e0a1a0da53842570a48b925b8940e5b989ee0b480de0cf9c5e0ac96ea1ad96b2538a0963e98fae7d5a07a0be95a60b3825603583190bec2be46691a20be42b30a480de7178b925b8940e5b989ee0cf919a46894e28258fae81e830e698831a04082c60b395a63c882b10c3d40e5b980de0b48b925b894e28258fae3958fa627b8a820cf830e29f89fe32896da6408966205883a3e0886e32c8b72347483b5b68ca227f885a7f99d050a4d40e5b989ee2a082d2037833e0c4830a69896da46586b6538a0960a48fa620e8ec207b847e1819cc920ed90211f9f623a3841a72784e21359d0672b8cf2845883a3e051970a18b925b89f5a5ba4b935b9940e27b91962e482d22998a9e3ea8b8684c4b935b996ea2e49196299940e27b8a9e3ea8fae5b6919f2e18e5681e89620c68c6e2649f4d2e4d6ea46596e6299940e27b80de0cf919a4688a9e3ea8b86258a16231b96da2199d062e48b9e840a0a91ccc7323bd42570d590020e9816206a8255465d40e0a594e13fcda9a7bb4d2722188e121eca2223842d30379ce106ec1ba0ea40df5039f3a5ba8d2603742cb27e82860a596e229f8cae25d88165b6887220d89365b740df21e80de092824e08f94e207b833e11f940e46791965b98a6e8259aee3eb82ca0b4a07a0c582926a79a3669181363758ec6181487b5039f3a5ba887a349c6b65ac80de08f94e20cf96e60faa0963e9a0fe5b689365b7883622188de2fc87a685e4cef25d8b361984c732f58aad215c93e858896233b88563cd498f34d8d9921ec0de08f94e25039f3a5ba96e60fa8a8229ba0963e98faa2e180da26383060b596b282f96ca0d696da21e96e229f8cae24d96de2218f1634a8d6921eca6e27e828b206a161036e0963eba07a3958faa3d38fa683f8a6e27e919e465a0f20c796e20a182920a28a7e32b893625d96da5b7881603688367ca888605b886e22c88de3758ff234940df03794e25039f3a5ba89fa5b9a0963eb8e5681e8c726bd831a26496da34088796bdd40e7ce96ea5b98c721ad96b2538a0963eb8e560fa80de27e833e46691a20a182965b88a7e32ba06225d89a620596da21c887e20d8cfe5b78b366bd81d223e865a040810e22386220124c7350394e28258fae81e8e5629b80de7ce96ea27e9aee0c589920a182965b88cae29f897620588725b641bb1ce81ba7eb96ed06ec73a1d7a02e5b240df5039f3a5ba833e46691a25b983ea31c96e229f81ba1ad96b232b80de0af82fb0be83b5037d40e0c4833e07b847e72089765b686060378ec27d8841a2cd9c6d06ecc725b88a7e250940e53896e68258fa683f83ea0359f3a5ba89fa46691a27a489920c182d65aca16a5b2835a40081620969c8a07181b985aca9a0dc8d4282f8a5e06a81d222088e25b75e9331c96e229f940e53896e68258fae81e8fa683f83ea7ce96ea27e831e0a18cae81889aa5b68da65bb8d3685a8d925b78bf278fc83683b5d6b2c688290bec2f61eb8cde0be900e06ec1ba0ac4c7350394e25b9a0963eba07a3ea8b863e98a6e2a09f3a5ba89fa07b893e0a5a162258805e31c9d6a0c38cee3e0885721596d975ad40e0a5833e11fa0f20b582ca7229e3e1818ec27d886c6106861675a863e7a4617f7fc831985ec45a1776177116869d0bec4660be616f29aa10984cccfa258612b2f1852d847cc1e846cd363645f377cd8d9183bc88623760e318f84da1a64fb734d8fb5825ca6e842602f116a01b187868d7f9c9668188b9e7f95f3b7ce9fff27f833e3258d162e79f5a29f89667f9c09220a5f8f073a0bd7e2c45a1a35f4f8388879) (ReplayFast.packedGroup 6 0x449d1260b394e60a595aa3268d162dc8ba24cb915d449d4e60a58a764498c6e258a0162e195aa3eaa065449cd162e8915e2e58b8a2ab8bde44980ee0c6a07a3eba065449d1aa46982f233c8ae5213ca8a0a58a7624f80da21391ba46d96be0b58cbe449971e1ad9c5e7fd8e3638e8c6e7d58f827f28f4e7ff883256c8aae0f78bd62f9933605d838e0d48a220d688be5b3890a2458d4281c876e1c3970a28d862e40c88f5449c2d644986ae7eb915d449e0c25be484f036884e44983de5ad82964ce919e53b86b61fb876e5b4835a5c0c92e05d90014cecda64ce56b70b594ef36996c1467e0f2369a07a8079339449c0da21383e607ba0060a58a760368da65b095b60d59ffe5c08e5a2a79fca2e1838e228a161213c29629d884e0f79126467a005449c29629d9126467d19e4c98c6e2588b863ea9c814c9cd162e8915e5ad80e224b9051449cc9a4c98d162e8915e1ab9125213c3e607ba00632682963458b722e8915e21386ae5ad932f03b89266a6484f0a58a7624fa0f238d8e3a81e8b863eba1622a7884e20696b5449e0c24cb484f7d58a8a32f9ffe3e0884e56a5067232a002036912641996365c994e656e83560b394ee80550670a58a7641991ba46d96be5c797220b586b632e9c5e34d9ff638d8c6e3b78aae2f9963280e8d921cea02a19e860a81a50677fa8a760a590661fb878a836a07a807cfae86850670f7906641aa0064cfa1b27fd878a80e8c6e58c8aad7fac29629d83e607ba0067fa95b65689c5e38e8b86858881a56a54ef33ea0f253b8e357faca765c08a9e0d58296865a0b6807873a8589fea0ea61970a5a1c6836601f0d5829629da0b61ce83aa3969fca228838d5c0c3563e994ef7d5a195449c0da232a0020a58a7687294ee58d9702467933e0f791260b3a01631b8d162e8a1c680761cb46e91b686d972153bc0da232a0020a58a7687283de53b933e4679701872c0da232a0020a583e607ba006449a01631b8d162e8915e871831a83c80ee1ab96b5871c35629d8e3a81e9fca2e18fae44ac38e85888a22a7512756e912644aa1b5807e01e457519f0398fea24c919d807c0ee0c660170d5829629d89623db9f56569e01e1fb4e530b38356278829629d95a62588f6e3df9f56394a0160e961c32218f1639161bf31b8c71095c9da09561bb1e1a03909ec2ce0d5829629da0f27fd8e3631b9f5627d9a621ce827a5b361b34c986b64ce60db5c99c5e5b1602f2c48aad53bc78a80f54eb0798905525ca723e150e31d987ed232c0da53c88ca58d94fa4388da653d50e323290e252594e71de87ed438c8ca58d94fa4ed94ee53ca1b253794e68009a627d58fa6249a185232d4f253b93b680088ca53d90e25258da63dc94f9438d4da4eda00253b94f223290e6438a19e34da02e537932a7d58fa6861890a24494ea3078d9258c8c4980bcd3643990e21dc9fcf80e8d9a334963280a904732a8aad232d4da29990e6438a1b653e88ca80b8c9a3458ba2457892e83648cb32f82d62a08a6624fa1b253783661d5932a3979f567f38e6a3e99046861890a34c8f3628a8d8e20c88ca2208bf223d94e986dcd363248cc63928d9186cd0e64388c9a2ab8d162f98bde2e88b8a843862e2b961ab86a9421869e1a65c661af1dd87ed467cfaa4678fad86acda650761a73699715868c92e861619f53d8da653e619b2048a5d865c3aa864c73a1fb618f1da87ed862cc621c356f330796f1861ca662a7617f30788f585bc786366616b2999f324ca61332069ec1849c46e01261232d48b162b961170dca03109ec61e80c8656194827a849483f11684e9005c83e005610711784e5840df566984b232c8a0ef2ef8ae5205c1ae20588e5836c0e241494d982fc1ae086606306b83a50c8cfae81e8fa63b782d60c783220a180d619584f2182844619f5a630d99a6180bd2d20f79495801c2d60b393260f795a1800e00250589ee5c4600327889d65065fff0d5a12d7f9c3560ea41bb25681ba23056ef29c9f2a06e89595acce467d5a0fe21fd6b20e940db21fa17203656e73e98a9d5b8c1ae70256db2f98829368cd4e36842af3c882ad21fd6e621f82865b696e25baca6627589262069af558ccbe658c56df2218f15538ccc231a501b02288250d0c9ca0d0487f5b696e65b88a6627580da249881a2a78fa63ea8fae83f8b86395895a538810a7eb96ea33d8da621f96ee0358d365b78d9226a90197ebcba27d256df2fc8c1e78f96dd7d3ca062e88d217cec3d2076c1da07880497cce0222a75e930458339741cd36738ccc63645caf18d8c69727c1766fd5c8b26989c60d15c8324b8a9d71bcf663ec5c630b883495b2d6ca2585af785896cb2e18faa2a756b326488e1503c91283b532b1d58366844481728883a50c2dfca0e340db5b99af6205940e53880da4ca96e68258faa3d3830a5b88a7e29b89ee05d9002288835a22f96ca2f5902f3508d6d205d40e53880da4ca96e68258fae395902e5ba830a5b88a7e29b89ee)) (q (ReplayFast.packedGroup 6 0x36997dd8bfd7925e28da65e362fb17084f18bdc41210387158bccbd22b94f2f0fe8f2d648c53664862ef00981a187cc08687c62c78b184258bac2c200d9ac18b9d48e36b94858b8cb1e8b7c086110587b8b7988a626855e61e62df8b7991615a99218b7c56215d99ad8b6cdae5a862d70d989f58b4c1823d4c9f23d462cf2c784e28b2c07a11062a3137a2a18b1cdf239f622b14fa229370c06237062c336995198afc5a61fb62bb3238ae58add2ee4bca2b336992e9674d5425518da655259a766999d18abc6ae5c262ab2d784798a9c0be02d85d5849c51684958a306b98a18a8cb5e02f84798a2c0620e1a28917fc8ca17f4a432908a2e80b629f0938c4d8a6cda6533434f0d38d8d8a5c64235a629319b94b98a3c9e65ee55bf1d4874e1d195bd669c7da1f799a58a2ce02061447711d8699674d9d21f899ad8a1d4ce36b94d58a0d30e4c68dae4c8627f028a25d184c6e619a861189ec672113627704f850589cc0a2115626f2ee850589ac0a6897626702f8049898dfa6113625f2d28451896cbba88962570298b4211462532a88ab24c2624f3e9a185892cb8a7f46187275a185891cdae565624359e891259c623f3e78e99889e22617c623b019841988dca0634862330169eed88ac13a88a622f2cd882a01f84f588acbba17ea22723285057e8c0a62d085fa7e88451888c13a141601f1e0a01d887c83624688e1807c3de807621b01d822a872621727f8a7e3258965884cc1621088f5883cb1a01f82a182fc91682f41bb27681b92ddccba2dd8d0974ddb9a752857e7975a7f01f9d69699c5867df4b2f2c98b2e2ab4f532498f510e7c39e12c849a1329a650e7c39e12f848e69f439f0e79a6d6d5db567869d8214d9e596d5db5614e855e74d5b57755854677b5b536d49d826f885627965b536d49baa1579b556d4c57615a9d55152db5275f854a6f75b5315485466d4620b7859b7e15d9d3180ec66209fc27e18e4c2b80e8d3630a620700780360b06203123849a75261ff00f802a06861fb1ada06d87dc07a87ccb2a11056cb27596c987bcd026ef61eb3409dfd213c9d621361e70a5a0a5225c89639661e338ea1df7f28389339df2e0e5439f1299d0d0e6ca7a06083990e2c38a284839d2d5cb563394ca729f8be63298d61876c8e6875ca0e2a761d36fb8cf66f861cf022a1cb0508195871c14a06548f324e8c5223c8c457cdcd6e7cd8d6919fc3fa100867d42ad0aa3ea61b72e38c1a313430b396817629e830986cc9fa0c761a31448599295c88e01249c724088fe2718a560f45f3734d96327cd619706f81ca0126183043810201243b70eda0f130acc2a3664f5320688362998f5185bcc6e860616b0dc83c9836ca3e7c842ef0da82ee0f160af144859d44ac9d629b8e5a7d59fca2e18fa644a60a72758a7624b81762a790023ea8a223d38b8622fa1be25860a32df80f63f7cdf23f76067369979d811c0760656033369976d80bcbea35b60231448705807c1ce0f25b0b05d9b095c2c29627883565c260170b582ce526600f32e8cb654660071e0a00307383cd5bbcc223114f537ca96ee3d49ff73958cf621b5feb29d82d682b5b3b0d589f56a6cbea2ab41bb29c881a06e570b0b6a04684456ff2fa85a156ad5aa5c296fe77885766da570b14d85621579b755bfc5461529b9956ad5aa7529b3e1549d1d56ad5aa6ce856a74956b714d85661579e1d56bc5461539e5d56ac53e14e9b4553bde666ed855277e5433299a00d4cbc9ea4cb54132fa8599502cda650c53d70b3a04627d532f27789fa51e53272d68b5627351a746988f94add47e27b9825469c5ca23d519f2c582f142acf4e22f4b172c5a02d066cbea06650a70b5831d419ccb632e97753d1c76a7c748cb7e58ebd1e2c9ea400427b03688ca09e94165c4906656b94e60f793323d1971646b91b242a8d361e29fcd3d1ca6e5ae8c9a4c98f4634580e62e8905245750675c4a002419a1ae5ae5067419971642990ab3699719429cd3646b91b286e8cd258c8aae32aa02a85b506729b91ae46ca1b65c69ffe7d58fa62a78f4724996f5225dfca0e548770b39a623978cfa81ea0f109ec8ca036827a225a00250688765019636508919e5064897800941a29d8aae2f58f463ea8f4e4198a76800941a21d940658d94222ab8be62f78f463ea8b867f28fa62a0893e4f58356429a1620e388963c58d2a34c8d6a502876728f876680c50a750690aa429828619586263698ae650791272e28d1521dc8765089126467cda6326941d449c8765088a762ab8bd63d18fa63ea9f563d39ffe4f590670f792b624b8176230881a5044f472a78926504487742990aa34da1ba33496322ab96fe366878a1dc93d6312940a242a169213e022861427b80088ca036906621394e644988765c7a00256c827a33ea01521dc2968008a765be8c9a3458b722e8915e03b881a8588f7a3df8f46359a0a621d512780094e644987ee1d98da62a2829629d893e56d96d20d58d328289a61) (ReplayFast.packedGroup 6 0x23ace628768f6625f88e956fdf1256f4b7727c8b7592bc9d692b5caf3359cad8e9c9ea8e9428b2768289119c406119483b2768839830c9e28304ee32438ee186eccc686e64db279893206ba4d9938c9fe32596393dac922930a24d239c1ae3da88e5937cd4e73864db20da1d5930c92293064d720da4d332fa12e2868f81368c79e36864cf15c9b454c5d316039968970bdb060829c2d2b0cac231d64cb8658259414c0ee41464c72e58d15930e0fe7d581ae21ec3b20eb899221e64bf021a40992ececa17e619b251a19992dc32e13c64b30418ed5806c46e806635f104a35d92bca6625640d311780d192ac5ea17b915d929ddde1549b95205c1ae20564a307f9c31205c81626488e9875ce627d58f663e9a1d6238649f2488a6a2a78fa67d5a0fe9265c8329a9c81284ca122a7477f337877e367649b221887f06b887d925e0fe3e9a109876ce627d58f663e9a1d9924c24a314648f2108ff95e2c7265e2648b11b80d1921cd368fb64832fc85d591fc356844606b81aa029149cdba149804991ec72603664770a5896191cc162094646f5e187565cf646b1c9a42d919cb3625d646359e8da65a04e9b3e88e998e8c78e8e842830aa8281917c56e22f4253094826606a890a2385f131d49f11808c61e808645b125a27d1efc7be1f29cbd73ae05a73a4707104840e1c163c729fa3c5915c72a90b64530758c263fe487320d890e21c644f0318479912cd92295a0293dacf6a39a83a5911c42e868644379e85953d0cf421bc643f02d804990edbc20e56437144859590cc17620690050a0c3760a0433b04482b60ce4ac32b0900990bca7a0608395836c79e836642b0609405909c60a19664232bd8429907d3b610b93b1905c1720e560231e3a0218f5c81a8f59e3f2439e3d5acc1ae22196b20e563d78f5a415906c81a905c9de29c895985ec78e85e641385c9829903c6be1aa965d902c586064640733787963684b272c988218aeccaa8ae640330988fd2f3cbce22463ff2459f298fedec222b9bdd088ce1608863f72f588b98fcc45a80663eb2a3a3e98fbccde36463eb22181ae24591960e9898a3e18e598f9c88652563e31d4874a5dd4deb3cb80a237a63df116a3818f6c42e5bf639334da39281763d73d98f794afd3f603a92bd209c8262088b3601f8b1a13d63d3206943d2cbcb2e208603b80e86518f3cb1213d4a0f2f0852d230c406103859522ec8ba28388c18f2e3ca1d787565dd63cb5eb87625cb63c732b8ced8f0c9aa26b86998efc42e16848ef23b8a5d8eed482206946d31ecc7a1cb63b71a186398ecc2ce81863af2688a5d8eac60a19363a727789f25fd63a314485d98e7cc2607588fd7c6c7727c6639b3be86f18e5c9265ff6127177a126176483f10b883d8e4d63235b638f02f81218d7c4061935f131d287425cd55bf56fa35e57a519722181ae0e991962384e871d082ce8b59f123a1601b1e3a0198e2cb8e2e68d458e1dd5a56b9df18e0c42e139637f20389462735bb76ed89125535e7b062818e0125bb72438926559428318a82810b7dbb62559b110a0c2de0a05d4f7949d4e15e9e790d0c9aa0d040d30b980d18dec4121028699799de52799895671f635f1d0a35d525c93e5256377443911201250eb43b90ea012430f0c3886d8dcc7aa33782ea85d5133198864e3188639077c1de7c9512f44b9132012616b1e6a1697bfc79a7bf636f1d1873e54663670bd87a60f349030758c32240428b29c82898d7c73e1d195d12ddc6b22dd5fa31269fa1852ca7a85240df27680dd888c9fa8d9611714fa2215b2ca665b255af14d95ad4add32e4ad60072a5a35d1e4c3de80144231e4a1150fdc3f61085af72758a666bd608f0b8a08d8dacd428334a5718ba069211c90223f88462954467187843610c8465823c3da82348df2468836237504322190418d9ccba1ad8d093ecc92e2308fb286163630dc83c10d2c3d60b8834a3c893058d7c9462038a0633189cd816e05a1ef87c272e635b7a99bbe22b9e9d8d5cc9a2ab633b27b89e249e620b2968d6d1becda6434439f0e7a33a1be9d1a12b9a8d152c54a88263532e884f1840e1023db634f1bf8a5d781c54e7818566777454f14d854e7916327337a325494c912249925142aca6a244888642aa1853eccf563ec634b24da17d8d1e34636c8dae4ab6347491a343369924d8cfc90e84c617f204880e85f633b0e79aae755848a76b63372998ce6861633347da32f281a1558caca06251880e333a3270ba89cd213c84e0ea6323202a2158c7c1820e2631b1dd86398c5c76a1fc488f1e1a0b51a3c81a48d446b498881a4a144671a3846611a8dba355870d070c1c222388f9775de7277584961209ae68b39d8d648cbf22dc8c45409c9e240955a35b195a21d796ad645e3121fb59136459922660855e644592314e9921645d9ae645854665c63131da858d8c3c58e176630b02282a32c982a1841c92a5ef4103040a1058c1cc1a3038ae5699c14a69963035f897da)))) (q (q (q (ReplayFast.packedGroup 6 0x74191c284691be58c8d36366873a8fb96c2324a1363dc96d256d83660b6884e2428c49324ccde32496f232b91ad5bccc9233796f222380da36c91be470a0d658ca05d5bccc9233791af5c58db29694c933378cc67418bf23249af285694165bda11e5bca4965c14c9332591b246b8c917fdc6a696d4cdf3dc8cdd3d8dff63d865b70b5a5af14aa04b812a0f1337d5b284d96ce3378cc680fa0ca326873a50694f26bca2d65c48e5a0a596fa2e18289337ccde81765a722380d9337e1365b395b233796be1d5971e46e91b658c94f296a971296ba5a6223810996ccc062f465af50686b693965ab32ba0d5969d4f233796be27289aa56ca1365b3a1725c48a7622380da5199f920a183420d181160fb4e9f3318e9d968ddba12c9da50e9c3a63e989862a7656b1f99fbe7c04ee32068ee1768dd9a76a86e2768649729aa4955bce56a24996f1939c356278a4e5967c10a53c659b4728da6470659786794f1964c936900657795d91bd4b9c03e011837e866465f32b8a7e25da4665b692e6197570f884970d963d6c65af658b86a9419422ca72422658756e8da656c65830b18791876ca76876657f29e96b195ee04a42956c75b08da65b1657746d8da647165730d593d53cac7e63caa1857cdca7e34d9f3595bc912825656b24389125be656781f90a5947ca6a2a764979259e3d3f7c09e21980f63f78b813c2c08a3c24b1b2c69a59143c13e233a51e14340fb0c4805603e4fe33f89f9d958c66e113481f01b881d957c27289c655b7ea9009955c66618e623f2d080a688f407f01f96d9954c17a955654b8b6a552952655706092ed954db2215aa54f14f9cb56c8db2a14e9b21952e2da72c9b261549cbd8b6c532067500f3b48ea93d7c1da403487b3d78e5a21e56ab8b696a994fe53e0a26367073a3655c2c74a1a99709951ca760a587421c8902991cc836221a4727ca599f0508199650d9a2667866e650654334e8cf1858c296858653f3dba0fe78f519b331919991dca7691d60bf05da49a385a0bd94ec02e065653729d82960e363ff29e81768ff48571e688558d8ca7e2975d030b883d68d8434b28183496cdc81a24a9b364069d01942c1120d153070b883d63c8a50a4c156b30d5817624596b194cc5726b6647b045834585ac1ce85a55a70d595a5002cb4a2ee800988fc45288f8b798c9cbea40b60131e8a03d7b9c92686155af56a859603654e352da05d069df5e2f081a614b539f09e87fd4e6dfae042539707c8319051c14606553931d287425cc5373104840e1c6504f2a5a3250b9c2e641348ef102840e17543bf0ef88ed4d7de3e2798a6a80453334cc96b656b9de14ccdd4a761854274942fb27f8a7e0be52e700886391dec76e1de86394afcd0233e9ee5422c92a20ec81a20e50472f9904538fc3d638f4c87321862e538508733386951dcc77282d4f033c093728639396421939e3c0888e4dc50874d7908a4218da64e68c9a7c4938234593324b9819e2e8872606092be04a9a394e0ca068574a2b0dc8a293c0cf024e58dae36c939e4e68cc6846a11e2fc939224493822799e3e804dc6e2a75f132faa3553c0d39629b92e528ac79a7c8431f333a01109bc2d61ad831d06cd4b6846416f1d0888629e83562a38f1628a8f863918e6a3c08f5e0e5a0527c4a00a1bc9e3e018816e09b81b23f58dd63ac60f77f2a42d327cc9e2c48d1573ac2f60f1c3c683d83d11efdcea81687be73662f317d8ec23a3a26989dc76a14b54671c8a4794c5c9462528a46292a2f1207cb0620752bf4af931603b80e24e052bf4af94653cccbb289d481f255881e3cc8c7d607d8225f58db2607652f033847a03289cd841e1064dd652b00b801e0486527162a2cd4f8dcbe1209ca94f7d3e236993dd046c02e0078119319cc5e319865d948cc5a185651f06d8e0e3ac651b0078516110627319ba271002c452002850530cca5a0f449c71ec8c3207989c5945c75240a50a71a990a5944cb1a2e9650f29a892e84261030748936840650b08e836a0f0649b83f9f560d5a499071c2e60f581c60f0650709c829d940c88a2415ccf101840a13950ef43c90ee1d590d5724dcce72462737ea8de689c8ab618564ff13f9f9a11364cf1e087f9840c2e23c883c2098836a4c15b5b0829a5d15fc57e6d648772788a7621da10291d627b124a2792f2cbca14b64c7242884d75bccca3308ae67f4a4c574dcc1e7415ce701883860615ca37519d6e1269d11724dc8e72484c6728457f15f9ce615785626f95ce715f9bae15d9d3515fc57a15f85666e65b5b6d69ce66cf858274d5ce715ba4cd6d6dd5a6d6856a7615ccf73384b212a9ce5733dcce12e9cb993eccbe1a064f78c18c4593cdf2e842487f83f9f5621f64ef2a18a6a5b760d729f8d363584e9726288d23e1497f3e9897d059c8023a28e9636f8df205980f50d2e0d60da834993accc67d364e70a593d5876c29640a5f130d987420eb4a130ba8cce8de497f0ec83ae2618a11205e0fe7d58815) (ReplayFast.packedGroup 6 0x31b830d0e6c2c60c6876643287ae4a98d320e683d644590921c8835a2a1888629ea14a3918f1624f92050e6c7ae4a98d320b88a8644587220d6888629e964a809927a0a1893e3c58e460e68f75477c2c645350bf88591450b1d0be0b18dae25b91590b1d1de1d0836636b92520b1896e48c42c721382c60b6a0068cc51df0c690be42883661d0880a494a21636b90c2434884e80f82da1ea90ad42fcdae04b923244892520d6a1863ea9fca9158f777c4827d1ebc2e2801431b4998a9a0c682c626182d61eb91de47990be49e8f7649651df499831a0b587ae0b18dae477852a7f28faa494a185477ca9a48c8cc68df89fe59091dd0c6c31a476831a481835a4949f12825827e3ea91737f2a4550c6d266278926e19987ae1c8835a409852a0a58a7696b8c6e3939fca25786ba81e8faa345831a2e8917a45c886286147af4458dae1eb912149bc76649b911636b912274192522fca1863e9a0fe78f910149bc7220d6902696b8c6e1a986ba6409165499d26649b9206951911549be0367d58fa649b91da494a09549bc3661d09dd549ac91294752671d9880a8859146435852a7f2914e3eaa56d46dcdae44591b64815233202a2164a15207202a21649e51db202802a011803e00ca2168dd47af00a804600f803243a87ae80f510b35095b942fc9fe333a37d25cc9fe32889711d9d10a1d992327a390be202926a27b8dae36c8a6e49c926e8859252499a10a0a58faa3eb9fca81ea05242992066ba91d97a3d26a1d992327a3926e36ba0ca49c54e732894e57a3c76636c923156eca9a0dca1991d9c76649a514334d92e51d9c76649b888e45054e728095b9450cda649c47677a394e6450910a1d992060d6a32249996368cb927242f926a1d79dd70b39dd57a3d4e6450910a1d9a322499802a2b78046476863a32686560a182c283292727929269539c7668c894e60118ade18e802a326865653e82c16cfc3de8d950830f787fd1d9d10a8c892667fb927283e876649a91da6cf90be0a5a0a64209e4a45096d30f796d1792c35644a9ffd6cfd1da49aa08e45083566cf82da775d2522135bd33338a9a0bda37d0c2c3560c29fe56cfd2721d891d96becbae2c08bda7d9a2316bcc726905564728fa209300cd425914bff2ff8ab2300519f4678d6d591d64635b496729fa09a259880a2b957177908cfa7a3570f6f48d027005707092819d5c0cd027924e1b38682255bec5b21fb56f72eca1153d5cf5622d564b0ae96493cee3225bc4ddf6d89b961219b3d21cc90e20d893e29c881a3778f822668f4e3ce8f6621c4fcb853a10d2b3c3fa2d28fc9173da721259d150dbc3de2a681ce85aa01e1e485ce293836e26b89ca94b8ace2d8852e17645cf0f781ce85aa01e17385de0dba1295b4c76e1fc541f1a986aa50756cf1219e415b1cc8e9504ac391da1622c18ac1335cc6e91d463733586361a555bb0ae897156dc2b60d054f30b883d67bf53d7245a0bd4e7cf4a22f533f0b881ce0f0533b378a2314cdc0828ba487321c80d691c4e670bd8cce39951972868f35239ca7a0d58a8a2218916465a062239898a3968d7e3e152d34e780d946dca760a5875294587da93951ab05d9af9463c81a2099ba1225ca7a05d83562259ef9332e4e61f6a1d90c3c9da206890e20d830d324c6a67fa43230d5902509fd1b6324918e332933609f918e1ff83da33283220b691b646a8c9296583560f892d224ba19221351ab332827e85c91b6324a1a5332c27e46387fe0f8a17246da32e326a3567d2a15a3278cca3309fae2f78c422cb91aa2b991b3104a14d46ad15e00c91b241a91aa8aa892e2069dd5463d18e46d533786b96c546dd3d686391b65c793d632497224cf96be32f827e5b3875a56d95b20b6836646f933685c971253c9ffe3968e5e7f28b86820933a18296fa19e8cfa90655b74f5827e53ec3da93351b746e91b64e0827d4f5cc9246e91b609f80da7eda59e4e6df4e2e89d6e2f78c0e311533f324827e86b80da7eda0b22e8a59d4cec6920a1865631ba41a5be497f06ba4da930897d471c4fa8e65193332a0dd09fcc9209f80da7ed91924e694f1464c27e463c0da3248dae7ed939a53e427f863827d0c8cc9296195b509fd33a1ee87fe09e918e324919250889ee5b591c6472a0ce34e8cae19990468f196f20bc828609f97268438cba1ad8b8e81b832256ea50e0f7933d464c7ba1ff827a8338d3a32b933a46386663248da6411a3c60a1827e0af865211099025b4a59646489ee962519336987ba1ff827a324835a46495b60f797024b4533b1ee87fe09e918e324972250694f25b3835a1d682d646e91b65bca3c65c7828627e86b686c93d638e95b27f283de1a493354b4d33a4cf518f86b918d464cc92962a59a95d8da66989f563e9a19e825890a411a0ce29482f2244970d463cc92963918e46496f24b496b95bcca7e27f8c9682452d31ee89524e751bf0f887fd46bc3e24b44c939698c223244cdf0b689122134c933378db2)) (q (ReplayFast.packedGroup 6 0x43286d61be92a61d7914e1e4875a6cf91e51e4c3de432911600a80461e482c249e82961e09c591e4c9f626b87911d7c2c61b5831a1a490ca1be92a632d8d324458a7a1d988860d68a862b6803e0b39a6221d875e3968e5e3988e6a49e8f868208f66412898a363925a2fc890e32b88e26a681aa14b92651bed1162a5a0ba82d963634d914e1ce91e64b986b629fa4e649e42c71a4831a1b5876627a88aa0b186fa21e8a9682ea0b634d873a4b98a7e237891f8b59f5623448df27a891e81f926921ec6fa27a8da649a8fa67d5887a420915921ee1928b546fb22386f90b1c31a0b1888e1df42c722a8a6e27a86920c687662488a9e3e99f5636988de0b190d282e963642b90a10b1ca6e27a89222a78fae81e8faa2e18fa67d582c621e891e47292863359a99247c02a011803e00ca0ba58d9146717912d237ca6e27a89222a78fa67d586d623782c621e8a7e27d89a2247a0ba472896b32b9a99247d14245648df1b590d22a58a7e82e914122ac31a369888e44846931a491be0c6487f36992611fec3e21fe478b36991211dfcda642646930c6876600f803224e86920f691de07a877e435906244f914e05d8f521e291451dfc02a00f8196221880a1df891606b887e6c19c523e988aa05d91023fa91151dfc886424907e27a8da649a909a3e99f5683f932a237906e2fc877d1a4c93a1d9880a00f80321a4891e0e881ea280909241f8912827491f1a4895224e831a247896a435913e05d9b3525ae4ce0c6491f4189092369a0ba426469324e8766247896a1d9803e00c83a207a8a02417909229b89ea2448da62a7909a3e986927d5932a41b4a0324596e125ac76624e878a247c02a00f819649e91123c08912247478b1d9880a2808a7e25a828649b9062245878949bd4fa0c6478b47790d645381761e2526717585da111877647986b693e50af4ca90ae21e906d475de2277d855e74f51677859dea1579d31430dfca852505736a92a5339c3d60b88ce5413c1768cd49f72b78ae22b58aca27d4e972069279339c7b28004cb30f5a36525ecbea09f4693251880e280904d0c6c31a08886920c682221d9897a1d9831a2a18ade2b88ad62b28db236a925a45392a627c88360d98efe81791e626a8cb20b69efa3978f3624f927a27dccae259497b4a59152497a346279836649a8fa67d58efe7be91ed1a4c6924a5877b3dca3451a4cdb236a8f724a9464727aa49d0c6c222491876648f89ea48b891a8d18a6a5b98d3648b88367d5a0fe5038bf28fb91d24ca8f7244e422325e82210b1c35a29ba09605c872633942231d986460c689220b182221a48d322a1880a2218a6a1de90ba8428faa8859236525835a43e477b1d986460c689220b1822207b86d6152c80a00a8ada00f8aca885a3563269f12066990234587fe14b8442310854a09e431b1d982c608886461a48ade0118aca48f90ca4818c9a0c6914e1fb9f12640877a3f2431b34c81ee0c6469343492a62488692448487b0d9a3b11a4c35a8258faa7f289721a446470888766191887a25e90d242692a644889f68258fa67d59082569915925cc80a0a1829625c928527dc91a498497b223887b08882c642e923e1d990fa48b880a246a21621e464708882c6202864648f90ba43e9252885887a48b48d33e9926921ed2360a5868e6bd4647191887a00a804600f80321fb87821dd912d191c646234887a25e906225fc7821fb497b25e9082435497b1d98d3227b8cbe1d68a660b58a860d692528428fa63ea903e3638e963e0893e42f83de1e098fd234c87a4249082453487b191876686b897a21e8a6632f82ce1d7836634c8a86481893e2789a623968e5e39a8f863cd904a2348d8d21ec75e0d9887925ec75e0d991e621ec9ee27d9f562998fa64948a9d191c222415822286b90ae191908242846471d6822243283660b6880a494a21621390c1088c2221b580462b7866618e8aca7c49fae3268fc90e6c20a88a42230e68a060b1876600f8032088907a474a32a6f4913a07a83ee6284223088839a1d9802a011803e00ca32e479906e248a4ea53e91f6475912e1d7897d088c39a281802a00c887a53e82220ba8cce58e869604886460d142232b58032459847a41b91e61d9802a011803e00c81ea44b82221d7a1ba47d422306b892270d9c1e930849e124822121ec39a1d9802a011803e00c873a1dd91e641b892221e82e244b897e475487b0e6877641b91e61ce876600a804600f803280191f634c887a1e0912d21eca6a22189222a1836606b887a927897a3e151db7cc9fe542fc80a42f439b1d982c646f8399299ca664458a764814a6729b8a6647651df0d9835a435439b48b923e202a21648d893e43e835a46aa0fe93b839a78f51ab48f891a893923534ac1ae46a439b34a8d322fc9ce2493431b22183662a18a72525831a3969a62426431b0b3a3e90b1c39a47782c60c68766432926625b92a5499d20634c88860d98a8629c94963969efa4798cce82ca15a2dc925a) (ReplayFast.packedGroup 6 0x33a877a0a48da608883ae82e92250ebc292369a08e82e912243496d2442909a29fa1e64a143ab08891360ea913a0a48daa84d91590eac22286391350c7c916243907d0c2c3560eb4293152831e0a48222485914e0c292a67fb923e0ea87964799206445970a83290c90eac31e08892160a4830a46692a50d3c76232f834e7ff430b0c7869248f854a453822248582921d9920644583aa2818c9a8cba1527da91e60b687621be82860c291be42446fb0d083460f880d64f590910ead14e4458356299895243282ce8ce86fa0ea8e5a2e1a1623a592591bed14e1d890e247946930c7854a453829244586fa1a491e51bec31e152914e0a486fa46d90c91bed9a68ca46930d59ffe3969fca9159f1246e454b0c78292088876600a803e2a6854a1a4921642486fa43287ae8ca92a6479874e445819624581761e6893a6fc46fb0c7854a1a487ba0a483020fc91160c0909200a804600f920625482960b081966c246930c7923e0c782221db9215152c31e088854a48596d248f454b15282220c7a16a485454b0a4831e0f590ca445854a47986a60b592068309259152c31e0889f8e485431f0a48766152831e29a89121a486fa1d7a01249889e653c9f8e43491f6448a10a25ca5651d7c6fa80496d249346fb08887664899202244935e2fc9d051a4c7660a4854a0c782221a48a862028dae47f83de885920248389e61a38d8296088711a4c292152831e1a48dae0dc880a00a804653c879a80790ba43ea2167c892360b080da87f82960608d866c6469336b87665b4880a885922e78fa0fe46a431f0a482221d7831e44da4de456a18e1be431f1d982220a4854a494875e2a187921a4a4de0c787fa48b924e474883627982da1d88cbe49a8fa67d58f82286a1111fed25236b926247d8a6a2798a9e3e99f567c091210c7e4de0c789ee0b387fa2058dae498926a20d8fa67d5a0fe40d81aa85e48170b38dae498918a29a80ee1ae9aed1fec2ce27b830200a8aca00c922e20d8a6a49a8fa63eb9f5683f8e5640d81aa85ea3a245b812611080ee3c39aee13184ba69b431f1fe90ba0ba878e0c747fb9378dae8cb90d11a4d1fe25b86911e4c79286392011e4c9e6863926a3e99f561e490b256990f11e4c7fa1dd873a473a47e43c475f08887662fc875e4948766863880a8858bf21e4881683f8fa649aa1862799255205cbf278f8c2236b92611e4d22e48d9e3e71ba1851d7d2021a3c9e678fa0fe234454b0a4854a00c803e07a875e088876624e880a88589221a381ae7149c0a1e4920e20692011e4e18e0fb468f202802a00f90be44f881a0659c9e435454b0a4868e86385491a3c2921d9875e248880a1e48a6a885923643e89d62a78faa3d3a3fe1a3922d1e4c292202a2161d787921d9892236b9232448a1863ea8f4e11aa3fd0b4caf20b44793804854b04b82221d9875e2488792205854a47f481708886911e4c22248994fa36b91fd1d7c22241c875e1e4876f1db87ed1e4c766244880a1e49f563e9a1868858f011e4c75e08890727fb909a41890e241b9ffe417475f1d9822241c907a1d79062244880a8858f028618fa63ea9f567f2905e0d59f02915906e80890691d7c22241ca0124268dae41e46fb36b91391a4cdae48943a71ce9fe50b1c29642942930a4822248782c653c915249787660b18292088921e84d92960e983e28d143a74ab89e620d88862a1926a3e98fae7d5a0fe8879e3e06a8bf20e991ee0b68cbe465a12d0e9c02a2b58aca85ea3a24608ba61109c910b1c7660a4822248790ce4a582c6244911e8258faa3d39fca3e99f5629a888685a91520d5869247b9f020e992451a4d11e00a8aca8fca02211091c287f818290b88be15e9b1d0b1d0ce1d982924a58912447a0963e99f560b183de56991510e9c9128258fa67d59ffe1dc92ad0b1c766088921e0a4929624483ea0dc924643392964479f8e073879a47b83d20b586a626b83b627d927d0a4c222487829245483720e981aa425879a0f489ae4a582c643389f6447a1e649f43a70a4915242582c643392961d98922088921e4428a2a4478a7e470a09605da0e649f8faa0a590aa7f2856e0e2431b2858f810a4d0960b190ce4a5876624881ae0b3911e0d5829282542c7088921e1d9803e00c82c607a9152425929624881ae44783560e98bf20c683ee1a492960e98bf27c688e64ab469326189920b6a1d647b83ae9018d864ab43a729b835624881ae23a88160e9431b447909600a803e1d742c74a5822248782c684d92ad0b1c222487a08e36b9245088c2c60c682221d987921a490ce1be92ae6989f563e9929627b92691bec69243386fa4a546934a5869221d91ee58d92ae34c86920d9a17249f893e861a4ee3e948774a583661d582da213a17249f47930b18222454897e0c6475f0658d291bec9ee49a8fa67d58efe4ca91ed1a4c91a49742c70b186fa42491161a4876600a803e05d89160659092432802a00c811e24e925a0399a3d1bec31a1a482c6))) (q (q (ReplayFast.packedGroup 6 0x662806e22a847e26e899e61483460c494361c98c9a0a7945e3888d02957998e136993d015d97e65b997a1f583e2250a30a6628ea664388aa164800263189ba267999a01589562c194560c18345000cea66438a4a28ca296000430711f83e23a9990e1018cd68b384d662a998e64f8cfe895a55a31f405765e8a4a28c8d723a9990e0f8831261498f609083021648305000d8c665d8792000847e65e87ba0f88ea664384060c4985233584d613898aa64f998e19ba2563a48eee34086cd000c79211f8cb6631997609c997a1ee805664f866e1b28ee63ba9faa3798e26185a5062ad800211540571e4847e32d9976631997a65b8ea664384d6136985266380569418dda3bc8d8131ec66a1b68c7a1834cb71e48ea6643842e631997e2928a4e1c5997665e83e226e899e09f872632d866e64f84d613698520d1998e0c48e6a50e4cb73a9990e10b847e65e87ba65f996e1838de63b986ce7d18d020c4998e8b398511e4cea664383e22928a3222a8d6d0f8d0563a9990e0f8996e65f987e15a8406252894665e90621678d2a1e4849241247930f8894234aa20e662997a415901a61f997e3a9990e2938a4a26d89ba32d98c60e194ca255999a19099761c594be1b687926614cb73a9990e0f8807a32d47931e4993e1a6a29134acea664383e201e89422538d2a65b997a66384c6415987e65f89b626798c60e18d2234094d1418d96e3a9990e8b3915e131998d415c3e265b997e61f856a3a9990e26d899e10b84d6138997a6639056631838641886426668d1e33f94f5418d93e65e89b626e99761a6866e5365057663993e65e8ea664389b626e899e192863e6668d1e65d869a33f866e5b043e365b997e61f856a3a9990e0f8903710b827d0f8d87e614996e082901a1ee997e15a8ea6643894225389b62679056167843a65e84c2418864a66690366638d1e33f98f64c783e20b0503765b84c240d5063614996e65e84c265f987e15a8ea664389ba26798c60d183860c4a41d40dd96e3a9990e1018c3640d999664f9fba9165037252894640d505765b915e1309979406d97e61f901a631838665b856a3a9990e101894a251997a1f580da167842e53084c6124998e412d93e40dcb5e2fb501b3a9990e401ca4a1928a3235a4fb32928a3235c4f472bd848e2d08b7d3c3cb523c34e6b2508e693ccd81e24498313a9d97a107d97e65b855e12a841e39c8ebe3a94f0f25289462c4a0ed3a9d96e65f87d617d441f65b84aa65f855e106841e3a98b026644ea72508072019998a8c2987d3a5c59609f4e6b219901a6624d8334087e21b44d2b0b0832e63d4cb732d98f5335c076251894e050a43d32dc942253832e0b04c7363683126194bcf63583126184a6761383126304a1763283126154a03267a3ad27cce9a2fe499314e9be5156c9921569b6a1559b99156c5821569de1264dbae77c8552797498b10f865125ccbee40b4923276962d246c92a24993a112ec3f612e9ec923bcbba89f9f9a14147031c0a34d0b7c2de6e8430f29c830d23acd4a96c40d304180d1239c9e285848e31508f31237c23287348d3278a47522ac59287c487f0568bcd21ee17e08848778d2822121ccd4e912481723ba1251feca6a3ec425729c82551e5df7685247931dda2a11e2ca6e476477f11c869d1dec72a905476f01d9a451d9cd5272b46fb15f8693168827d191c7d217d454b02296d9140cbba3a9850112ecb027bb43af0eb84ba7c584c61309a8d12ec3ae6a09da61329db90ebc3ae12e84961269ac512ec3ae6a784a679043af12484a21279aad0eac3ae0ea9ca212484a275543af0eba5a212a84ba76b43af7449d0e1319d190eac48212396cd0c7cb0288c42931318b7909bcdae36c976e5da9d062fc8c1e5d589124d79745088c26e0ea822235082920c7854a0eb91b9152c2220a483aa09b831e1dc854a36991c9152cd420ebcbea5918f450c7d23e84da34109bc3aa088826e0a487660eb854a0d5818219187721a4831e42446930d589ea927877d191d23e19190790ebc3ae152d0fa1dc878a44543af0eb891224392590ebc18214ca1fe0d5880a0eb87721528a7e8e986921be927a3a590066cc82960f890c91bec1823d48da64a1469321f9259152c18229e8886350a07235b8c6e2f588be3d38faa152925a27a9269152c9f206e926a83392790ebd23e48b8f528da92350c7c1ae2218a7a0c7a49a5ac8e163d2a45e08743ab0a483aa36c90550eae136088c22248582220ea91fe36c82910eac2920889216369888e489426f08883ae48583ae1be83aa0a4869248f842244590ca152927a0a589fa479826e38e9fca28a91ba1caa31d1a4c2920eb86fa43283aa152911649e829610891e61ad83724428a6227e876609b9fea38e8c6e3d3a01e42489161a4475f00a8032047803e06590ba43e907a68a922d1bec75e0ea86fa82383ae0a4905648f475f3dc83a91bec3ae08892150ebc3ae0ea46931d9888605d8c7222f454b29f91090ebc292) (ReplayFast.packedGroup 6 0x40798f2048861110ac64214f813a13e89426539a0668299ce124842a23b99fe618829e88399f51b7c6d68c6461714f84fa115c1623a54307003830666d845613f853e04e9a06673991e89b8ece14044ff1909a09115c30613e894211584fe67f829e38c99f513fcc6e198445714f813a10acaee68199ce89b900e10a439b2cf8aee0e6442b2cf839b1318cfe2de430700383061f598d266c87d667a838601887c21f5853e04e84fa250a26e3aa8eb27d88e027398736084820a17ba23a0e6864238c985e67b99da135807a1b3439b64985be6294307003853e04e839a2d7830663b98e689b9f823ae8a66634430714f813a35d901e1b5842a89b83067e099c23ae8a6666c442b252894e115439b003839a10a86d64074457672a3b6684442b0e18d76018853e04e830667299ba89b8eb2380873616f98ad0c1cd7614f813a252894e18e86866759a1289b8eaa3ac9f827d88e023ae85027398a66649820a68386426198306685439b003853e04e894a25398ce63ba26e7e08eba10a863a0e686861b798d910ac4fa2938a4a1c4876a00398ce18784fa2938a4a1c4853e05880da56b842e11e98d216f80be62798421309fc50e6c13a14f98ee89b9f823ae8eaa7d8800e63384fa25098d21408a6662f98e619084da63c84560a7a20e637400f14f813a13e8a4e292894a251860a00386e21c5839a634864e195a35e1f58b3210a98ee89b8eaa7e08e8e3ae860e29998c26398b5e13693161158bee8b3442b00386e2293816229284fa18287160e698d28d7865614f813a10a8b3a2d48b6263998c2131866e93f442b0a88417167827d0e6c53e13e81620e194de165842e52f853e04e84fe4078eb217ba289003c00e105a3a90a8c94a2518b21003d91e10a86e60a8800e67c85c2681400f673860a26d89ba1a682a2653849219b86161ba839a374a522003827211298ea3a29f965bd439b3a48eae0e68ab284546eb185866e124840610a86e61ba853e13e81622938a46251894225389b268199f216794da45796ba4098432172940605780d30348049185c66e101894a2518b2a6818bbe2b98b3a0e68e8a7de9f968458aba185827263542a3673853e04ea26e3aa8e8e0a8860e65346c738c9959183c49219b85072d2844d0e6c49295842a304e853e89b8eb22fc842a1b9839a10f843a0a88b5e2b342a3101813a13e83fe0588a4e2918946250894e4c582a263599f267d806209c8802375809a14180490e6c39a14f915e13184c267fa2ce618439b11f84d60e69861142ce32676442b673853e04e84fa0ff81622938a46251894e10a879239b8502635806209c86c6186860e2af8aba199866e19a850a3aa8dc6026994e1028b62171847a05785c2012843264947937e084fd10ac42a68146c73748eae13f442b14f813a89b8eaa7e08eba1f88ace10a98d5140c06612a841910ac6c67d8853e04e83fe0188272183861a199866e19a8aaa2af842a371809a1e4847e14047937f18792629990a16f99252b3c53e04ea26e7e08eba1f899fe299c4c617d479314084da65345038aa994d115c7d626e899e0d184564079841115c53e08284c24fb85020c498ed0a7c3060a784561e488ae61b4793058805614f859e45784c222b99e5115c05610b83e314f827d0a7c05614f83062c1880204e840625089ba2678f0e0f8847e136842e115829e0a189560d194160c48a6661c98462d2a26e09e8eaa1a98e8e113429f136847e015853e04e829e2eea26e3ad8792610984e18f8ace31698591e4c53e04e820a1e4429f10b84da0158a4e29289b626e98ee6819966838863e1c599ca1b8829d1e4c8ee89687d6653445761799ea23b99490f8c4063c3805614f83062c1880204e8b1e0ff894a251879211598d267a808e18f8bba89b84420f899b1115c306015853e1018f0e1e4813a2f38612082845618f98d663b87d689644570c184063c380561e4853e2f38612082915e04e8a4e292871631c87d61154c732c78406252894626d89ba8969a0667286e28898baa2b98b5e1a6996619b964d184c05614f813a61c98426188bba89b863e1f5a2263aa985a07d86c61b88c5a60f86127f0986616f984d2f3c4062c7894a25184c21249842613808e2d78bee110479331b895626789ba0a1834614f813a25086561e4838635d94ca4f18bce61799ea082a26e7e19ce52f3c9421308c7212486ae6138686543479326789ba0d1894267398622f384c24fd46cf255806a015813a0e186ce7398dfe37d8e2a7e082a689b83026879fde64146cf07ba2a6048450716f815d0c1c3062faa2cd115c4063c385322c188020ff894a25198d6681863e2ee99b614183e33168eaa3f18b3a2fb430731b8fb1015cea66439006015429f19b96ad015ca4a28c8d6e0f88ea664388aa164800265f996e26d89ba65e87d6015864265d829e8b384d6663993e1a6866e3268d025d0429f6318ea66438056190997609c8a4a293871600083e2164997e65b997a1f580da250a30a)) (q (ReplayFast.packedGroup 6 0x26d8186018829210083050a4d036018c09a04d81860a4800e0158062457858a311406326c89b614c856a0c19f6e63599fe2ca842a67d80621108b6e01e85aa61898b60828fdd0a4c18604d809a00380562938a4a25089b226d82920a7853215a83067db98d667f8b2a10a99f61108b6e007807a283986216988661c3968a25584fd0a7c00e01581360a4915e1628a320a7429310b82920c1827d105c7367ec85f90c1c56a15c9a010a4c42e061809a003805626c89b626e899e10a8b6e46884d60d183060a499cd0c1c9420c1856a34099fd0c1ccea0c192d1100c42a1188b6d0c1c6c25079405061ca32061829f2928d6d061c136003805610a858a2e38c424579f6e15a99f622899f904dc00e01581860a7827204d848212499190a7c1361208492646813612499e60a78305061c1361248572679853204d8496120849211f991a87d985d04dc136061856a6534187061894238c8136100996222b9959100c186003805609cc58a09f418704d990a12a994904dc00e01581360618b5e0a8827212a84ae61799e6250a20e0c1c8ae6764273250830664aa20e09c42a3103894a25182a10c1c8a222b992e3109935061c1360c1818664c430712a84b2678427361284c2646413711f800e015840e105842a04d830609c85167db9a0222b99f50c1c136618813613099cd04dc00e01584160c1847e103856a0e1813610086422cca51a09c985a61787d631e85a6619440310a8fb109cc946253807a899413710a84c23ec838615a806219099b2100827216a829e62c99da04d809e1cd880269d442b103894a2518bc22ca8ae5105cb5e10584c213299e1105cb5e105986a131985d105c47e00380562b1807a1108946253840e02f8516012430700380560c1847e105984213098d1105c40e251894e01e80be01285169469f6e2ca84150c1c40e252894625098be12c84ae63998422d7a20e10582a32f0a13d026c09a00385ba015429315a827d026c292019809a0a8842a0c1443707d85f910ac53264698b212081f66aa84190c1c09a003805616b99490a8c3060a4c09a673809a0a499d6634800e015894215a83861f082a216e80da62c87ea07d91ae09e42a3103894a251843e8c1429300385b6015409b003805616d800e015840e026894a25182922cca3050a4c9b626e800e015809a0a4856a15c82a2111869e26787e23469a0a67c87ee33e83ab19c97410a8c40e252894616b99622caa3050a4c00e01585ae026800e0158bc6103894a25182922b9843610f8b1e0a8915d0a4c29209f800e14480550a4c00e01585b6003805616e8b522ce8ac6026840e293894a251894e26d89ba1a783d218e829210ba02a0ea9946653995619a86da5ab43ab252894e18e83aa19c95a10ead9ba67c98da19b83865364293252894e26d89ba1a7863a1958c6e0a8800e015915e10e83aa457840e251894e0a4851620b43ab252894e26d89ba1a7863a651994e655866a1b6964d0a8c492131995d0a4c9ba29383d225084523a28e927ea8dfa3bb8eba0a487ca19c85f252e965a1b28e52562429367c98da37098b9026c00e0158bc61038162253830614c866216882920a88b3a2d884ea0ea842a026913110ac64e00380561b5861e1bd842a140991e62f990a649838619c94b910ace6e39e9faa3c4844e89e99f210a98d9113d94e630842b1f583861cb409b26d89ba026441763a88ae637430700380562f1840e19885ae0a483060f8c56215a991d0a4c94a251a121026c5ae16d869d003c162003809a13e82920f8430713a83aa457429330e859d019c06601898bd061c4c6646400f003818663889422288b266374187058853e13e8415003c53e13e8162105800e104809a14f84fa26d899e3c3818667e9a1a0e1845619099de3479a221318cfe53d842e5344187003809a058853e13e821206183863a584123c399fe2ef894a2518b2a13f8ae66738aee33f8b3a1318b7a3e7a4b9061c2121048f0e2ef806214f813a25289460618dfe7d88ed20c199fe908991e2ca84fe2b999ce2bb8cfe2ce82910c1c13a018821214f81863808ec6058827e1048f0e2ef84fa2528946165843e2b98b620c199e265787d612485f10c1c30612684c665243071f78605003c09a003853e04e84fa058894a25198ce66d830666f82127398e023b1842a2ef827e165843e1018ae63c38b62670994612685f910ad9be22999c50c1c09a14f84fa0588c3a105429f2508e31026c306003853e04e809a67299b6651a26e7e08eba66c87d612485f5026c6160c1853e04e84fa25086420f8842e10e842a02698d267a994a67ba26e3aa8eb23a38e029169ce661782121b38509026c306185842a0f8842e252894e1f5809a63b996635d83861249a1240786de530409b0c1861610a87d6190853e04e84fa250a26e7e08eba299809a65a995e0a786c5026c53e0c1861610a87d604ea26e3aa8e8e0f8843a10b864213e894a2538b4a124a45a113a25a897866607b809a18e86d6) (ReplayFast.packedGroup 3 0x61daa21299e5904dc2f607383d1026ca0658e40670ee823e0fb406304d80620198186026841a39c8ebe00380560a787de1f499f216c843662d429f04d818601880660268dca10642932e382a1026c186018809a0a498be0198136003805664783860c198a6100829e16a9909100c5aa13a430707d84150a4c06206182920c143e31f894c10c1c1621a44293018818604d800e0a480550a7d93a29289b636494d61f78d868bc992616c98a50a4c2a209f991e2d7990a2ce894e1f7a262144866644c41870f88063026800e01589b2)))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,14525758253098),(2,5378642594998538279),(3,14519686682125),(4,14315832778760),(5,246989877151181639122422788),(21,55399466),(24,28358763021),(25,14388190593679),(31,62229129),(38,33484271257),(51,26757124263),(52,936820947927089672688772),(54,25814925356),(55,3665026609351700),(62,4758338403678032390),(63,7331702757995153),(64,22725862023),(66,13217269045277),(70,11565311006345),(74,22588498057),(75,66974367),(77,13081304183953),(81,20841568900),(89,713606881093841818239634436),(91,77428389052765562640192548388381),(97,8172128239112743),(100,11842739051140),(102,16305880372356),(103,45162637),(105,2310120247737564354731),(108,8988401584932002),(110,4088820295307788),(112,14321486209675),(113,10947106513543),(118,6836922119429764),(119,31998184587),(135,9575584496886286),(136,105667),(137,9575653216363016),(148,3083493675443966219334),(149,3805764097970708),(155,7471606868771382),(156,31854512684),(158,7470928281763884),(159,88108),(160,49099411),(162,45656347156),(164,16317844117161),(168,16317849118379),(171,1968078748045682224273),(172,19657938711054),(177,5047133657292880409),(178,23123008132),(180,567737355584178609475618),(183,4402419562538360844),(185,4439367835569164935),(187,25543392915),(188,17279518606498),(190,8777706860020898),(194,19662099986958),(195,7985440267849),(197,19248976242696),(198,7444104811784211478),(199,10281332988987913),(200,4087236379032089),(201,6782042341648674872),(206,22724817541),(207,17005708940430),(208,33193800340),(210,8774262013637265),(211,4476813809827357),(219,3483476473101237905),(222,6838643331773073),(226,19524392069132),(230,12674429056479793),(231,15965241806889),(233,19679414073878),(234,2290861441464468795943),(235,31182098473),(236,19662099983374),(237,1750392832129249814),(239,1182643179880373492203151),(240,11016497343630),(241,6768477522702486),(242,13078217176206),(243,13078217174158),(244,13078081645710),(248,6766951976423452),(253,20075359784997),(263,14522641568805),(264,49114783),(265,20079519484420),(272,15691170269828),(274,20210784423430),(276,20217226874374),(281,6838850032587429),(282,17483252431941),(285,8671254341561479),(286,15829951401606),(302,2697482933075846384132),(308,16661983364258),(321,20218438504487),(323,1025706676258529615366),(329,2309344500427554098308),(330,9998211568384537),(331,16105367230090),(338,62229133),(339,16225324520997),(342,16240650248237),(351,31718447149),(355,31858448013),(371,2996169743511343652),(383,20555726346256),(387,10351840919839271),(390,21043475932690),(397,16724383329942),(398,16655125669522),(401,20899189512232),(407,8530933198711956),(415,10915271776421398),(418,4456676824486320267),(419,14789418569),(443,2300843185038520583330),(446,61950092),(448,4006951489216804523),(449,49903267),(450,17135753573000),(460,191289),(471,6874168211611712),(473,32812922551),(475,11839114910345),(476,66945723),(478,5119330611738457105),(479,16936045473430),(482,1750498386051349014),(485,19730550502417),(491,17556937981593),(495,49889345),(510,3806589401178636),(517,2198664035711895280772),(519,8262059592213),(520,59877573),(521,55675561),(522,59869828),(526,2093335735418524168),(527,31186573993),(529,2198916836179791387780),(530,30924181126),(531,1750392832935080982),(533,25140472974),(540,4602343773656676002),(541,66946705),(542,66953411),(543,54105771),(547,130753),(548,31461054090),(549,2291114744494609),(554,31853726349),(558,22829382797324),(560,45434508),(562,156459),(564,23380213643801),(567,28103220877),(568,20493046666767),(569,11969020128410137),(570,17555203658922),(571,2001149307240846345),(572,16248989884559),(573,16383207118022),(574,14321487285390),(575,16383207117966),(576,17551438220433),(577,16383071587470),(582,17061789082185),(583,1750498317339213337),(584,23380215507529),(598,11970670340647492),(599,850138489812765391385),(600,11970670340647444),(601,4404043690497125026),(602,109229),(603,130809),(604,4367591989247302306),(605,16797136160916),(606,121388),(607,98975),(608,10913279717174822),(610,32809247917),(611,66968766),(612,4256331288622159372),(614,7642263195390348310),(625,34280152735),(636,20287171644494),(637,56732355),(640,17209454072986),(643,16311525660298),(644,33468270233),(645,7434091261878297),(647,1533796807164049945),(650,49109663),(656,114349),(661,34289608379),(679,24202299093072),(683,125164),(688,215649430980113407581558491593241),(709,119525),(710,61180557),(713,62236869),(715,108741),(717,101029),(725,8953906156130998),(730,24754742676520),(733,13237654550507049),(736,24755145314344),(737,213845),(740,31595798214),(743,17143950561924),(754,17273598334602),(763,8530935482505890),(767,49156775502),(768,31725287090),(778,17554119163042),(780,17274131786894),(793,33215563924),(794,17212950832818),(801,33619830459),(804,4087237056412185),(807,65395429),(809,65653461),(812,24603603601),(818,2995146723179033),(823,1750392764221898266),(825,34267280017),(827,32806906516),(828,33618519735),(837,65399016),(841,22963063393294),(849,8989294401258658),(853,8847113526539938),(857,221977),(864,10984747300048920),(867,13449173917031486),(868,34291182830),(869,66974903),(870,34291178686),(871,34290130110),(872,34290130107),(878,6838640511356036),(879,7081983121665035268),(883,7172055114212445188),(887,5851894564016652),(888,151333),(889,199475),(890,1894047872303763972),(891,203529),(892,207625),(897,199439),(899,207631),(902,10033050053517832),(903,217873),(906,203541),(907,204565),(908,55675557),(911,17548607042193),(912,23130348164),(914,65399023),(917,215881),(921,33468273311),(924,201509),(925,20149464254508),(929,4261783715721736),(931,203559),(934,188199),(935,66974395),(936,27297769120868),(948,203625),(949,14868009003144),(950,20280848437264),(951,211767),(952,1660426739394025480),(955,204601),(958,211771),(959,130743),(960,28491950096),(961,185137),(962,4511425704496552077),(965,7444245549811274778),(968,11016496292491),(970,896201130673089572912),(971,39487557129),(972,4584397127701557329),(973,7588219999861902358),(974,65383074),(976,5174429134292276250),(977,24753123380773),(979,213837),(980,4263986241245708),(981,14959691086465036),(982,4185190698962670092),(983,1792762621681474276484),(984,3092013497195602152516),(985,217935),(986,3418735867608593),(988,130719),(989,127532),(992,7444104811786046486),(993,7516303143849202714),(994,215929),(995,7570346339377648666),(996,11979542804607061),(997,199535),(998,204673),(999,208745),(1000,208751),(1005,66952849),(1006,17075643205800),(1007,208769),(1008,201581),(1010,16798200715432),(1013,20493313791503),(1015,1108698586738673324548),(1016,27022487767097),(1018,24202299085329),(1020,923491852253352173572),(1021,208749),(1022,16383070511758),(1023,11548800529486353),(1024,1750498381620848652),(1028,203637),(1029,204661),(1033,4087236378506265),(1034,1659510221278818836),(1035,61978811),(1036,4367909821395862690),(1037,44386860),(1038,4494186877094560930),(1039,211839),(1040,1985390081178635332),(1041,229),(1043,1750392832666121233),(1044,1750639125022396953),(1049,17479206497888),(1056,50675345),(1057,17136699139222),(1058,4088545415537160),(1065,9857680237408788),(1066,7434744929804),(1072,28664082478097),(1080,50689719),(1082,3283766948358286364),(1083,6873758849072668),(1097,65399015),(1098,10104591994860564),(1100,12806293366930),(1111,23129511976),(1112,2236333623835939931298),(1113,7330053738224170),(1116,28664757762586),(1123,3825008275047604236),(1124,65392344),(1127,8319554378892450),(1129,14321487285439),(1132,125091),(1135,50672273),(1137,7445971504156669466),(1141,8385584908753450),(1153,33471381588),(1164,17488218487892),(1178,47270113359),(1197,17070924280404),(1199,16798722586681),(1209,8811378325157022),(1217,3771846210603000457),(1218,1967305861525428264),(1225,8213862748890262),(1226,38401764895),(1227,28494066265),(1228,16240656545837),(1229,14591654439565),(1230,10386267629963785),(1231,11016497345169),(1244,17205419656858),(1248,33471153305),(1252,4474127646628019743),(1253,2584130318511991168525),(1254,17137232331929),(1255,14503395373126668),(1271,4584393823790316568),(1272,11428923724325),(1273,33484295896),(1274,6415121025106489),(1282,4582071238754855960),(1284,45438116),(1292,2093088959872381460),(1305,13217241003549),(1325,8989020060222626),(1336,17554933384354),(1337,33476151449),(1338,16383071587487),(1339,8596687921635373),(1340,25140474513),(1377,11839114384521),(1386,22860077101),(1389,33193800325),(1391,8949636802314815),(1420,17556680574114),(1421,66945719),(1423,25146769567),(1424,66940575),(1425,120987),(1450,8953895520862760),(1453,16240626391589),(1457,124599),(1458,7984500744212),(1462,62229124),(1463,7444245549811277338),(1466,13041439252),(1467,66967784),(1468,33476150434),(1470,50681487),(1471,45435020),(1472,16783823131184),(1473,28096676493),(1474,2995145783654937),(1475,8600948530538508),(1477,16798722609200),(1506,3465315412704778781),(1566,29973616685),(1600,65398953),(1604,29975201837),(1605,31860283021),(1608,61922921),(1616,14523743890992),(1639,16305880898180),(1641,114241),(1652,17488083451932),(1683,17131724417160),(1684,12673603213488680),(1686,59869837),(1688,19670831480345),(1689,44911245),(1695,61180553),(1698,156453),(1702,125101),(1710,4367592538999445154),(1712,23124581002),(1720,34291150495),(1723,1750639122732821512),(1724,5119330199421596689),(1726,3912961640909321),(1736,5992357174729228),(1742,19662099986969),(1748,15964967063597),(1749,15965778661421),(1750,5638853448966669),(1773,27674321436),(1776,164637),(1779,34274635417),(1803,3752000702277491721),(1815,9859950664497689),(1816,14864923570824),(1824,47270113297),(1826,26749511816),(1843,44385928),(1850,6768480745239704),(1856,12871922950798),(1857,66974446),(1869,66974415),(1875,8317002859962413),(1882,61180548),(1883,17144362927266),(1896,6274522838491174),(1921,16240628226597),(1935,44857597513),(1938,2291247343342467604),(1945,8598475693652016),(1946,6909205057666096),(1950,3500891359399975558),(1956,11635106588817),(1977,47270111817),(1979,10280714513697284),(1980,66974421),(1981,17556412662946),(1984,19662508932637),(1985,12804933321277),(1986,61188293),(1987,25028545501227),(1988,127661),(1991,17205419661978),(1993,16383070510219),(1994,11687544483514380),(1995,181021),(1997,34281456802),(1998,1792762621682012202116),(1999,181077),(2000,5522757997423781415),(2002,127720),(2003,33484788377),(2004,5174290599591316502),(2005,211743),(2006,65383060),(2007,27295045803),(2008,203557),(2010,65398935),(2011,26486067365),(2012,34291176167),(2013,147229),(2015,23128775306),(2016,199467),(2018,25549431977),(2020,1659615777616837140),(2023,25579378755641),(2024,3697732239499279),(2025,20280848439336),(2026,199463),(2027,127657),(2031,164639),(2034,213789),(2035,17557071953058),(2036,8777776389260450),(2037,65399961),(2038,8989158574228642),(2040,12004201134830612),(2041,19662099986966),(2044,174873),(2045,2995146326817305),(2046,215893),(2047,19670830431773),(2050,19662509981206),(2051,17479206497820),(2052,34290890399),(2053,12528158519831),(2054,49114759),(2055,25945781393),(2056,49114797),(2059,65648813),(2060,4583128831501838390),(2061,19662509981209),(2062,16800081865892),(2064,25550483114),(2065,19364385929),(2066,10033394724647446),(2067,9893138809500692),(2068,9998692604721684),(2069,11014615142413),(2070,25543344701),(2071,130806),(2073,7471885782919226),(2074,4602273061315110050),(2076,64075963),(2077,8777913827689634),(2078,215833),(2080,215863),(2081,5174288396266005526),(2082,64075931),(2083,25953123993),(2084,8777705787065506),(2086,64083676),(2088,496791068624948602080260),(2090,8600822928737442),(2091,31724493452),(2093,130750),(2094,66945695),(2096,2995695673160214),(2097,10032021148561456),(2099,128213),(2100,130623),(2102,34283550381),(2105,3418319381340686),(2106,17143955555490),(2108,9857472864203286),(2109,28664086673946),(2110,65386683),(2111,211791),(2112,3735817413719831185),(2113,13213492093504),(2114,24202299088921),(2118,66972910),(2119,66972879),(2123,19670830431770),(2124,7331829841433148),(2125,130747),(2126,9857679023157780),(2128,5174288396265999382),(2129,34290919640),(2130,19524392072209),(2133,65384631),(2134,33484826777),(2135,33476936866),(2137,65383099),(2139,6782050038636392504),(2140,109209),(2141,16930540704406),(2144,3500750621911618697),(2145,47270111824),(2146,8812961958819482),(2147,99003),(2148,98879),(2149,6836920374337156),(2152,31724493476),(2154,4584394785862998040),(2155,98999),(2157,60661929),(2159,60013),(2160,5138402540597583386),(2161,22989052548),(2162,19364911748),(2164,8600948530509836),(2166,2994940296313369),(2167,28664082475020),(2168,19318233638924),(2169,6677205365265),(2170,11698578946090),(2171,9636994643980),(2174,2183159165579178516),(2175,51206285),(2176,11284102795815),(2177,28494080651),(2179,31328406153),(2180,31058927306),(2181,65383108),(2182,37558921),(2184,13237654558633497),(2186,3908838338076685),(2187,31198382761),(2189,33484820633),(2191,4229353627995663),(2192,7261197359677480),(2193,5921849250959390),(2194,8777776390046882),(2196,3842183266588712),(2197,20217629527567),(2199,20218434833926),(2200,1839724165220814887),(2202,20218434833935),(2204,7009610039469810697),(2205,8246431608559242),(2207,20218434833929),(2208,8950047236444176),(2209,17477312729116),(2211,7472294064859200),(2214,11561949483036),(2215,16386416255625),(2216,31320526473),(2218,16036109831814),(2219,1533409089457764889),(2220,9912682035216),(2221,17488070850576),(2222,16867739141282),(2223,50681511),(2224,8949353721130012),(2225,18224093612548),(2226,15691170269833),(2227,31317904009),(2228,2183160955517819421),(2230,37820973),(2231,15691170269837),(2232,16034767653517),(2233,8953893373379096),(2235,23128251018),(2236,2001853407536631311),(2237,33603536538),(2238,16455143608968),(2239,8953898759389242),(2240,8953901445326912),(2241,16662251275426),(2242,31865277069),(2243,8390192623328397),(2244,16312470165133),(2245,50689696),(2247,19524396268052),(2249,57767597),(2250,17140997254809),(2251,65367705),(2253,1750392832666121228),(2255,7331829841171004),(2257,17488084303969),(2260,33464601736),(2261,127724),(2262,16244139915320),(2263,83604),(2264,8811377389573274),(2266,109243),(2267,8949346196026908),(2268,34273579673),(2270,33065617046),(2272,23264054408),(2273,8315216164053037),(2274,8989294794986146),(2275,11567324271236),(2276,34283291810),(2277,8951415976536145),(2279,27971654801),(2280,16380382239374),(2286,8951419473791512),(2287,31720821388),(2288,29173310630),(2289,109204),(2290,8949636786060831),(2291,16317296232584),(2292,3825607232395179032),(2293,4265295268322889),(2294,45437580),(2295,24607281800),(2296,8949350357302815),(2297,14680279575993882),(2299,34291178679),(2301,22846696884236),(2302,7331837231013948),(2304,27971654798),(2306,11773214268036),(2307,6415116857803321),(2308,17475315482708),(2313,32792193075),(2314,3284682693340835853),(2315,19524396268058),(2316,1588262760882907153),(2317,25144150156),(2318,11300513693053964),(2320,1792456658726997795462),(2321,31724493481),(2323,15829951401615),(2324,54365329),(2325,19525067356698),(2326,20218437193225),(2328,8950047230427176),(2329,16797136145044),(2330,19524262050330),(2331,1958820193138477399583),(2334,7611458537466001),(2336,22860602479),(2337,66968759),(2338,6979101910438023),(2339,16386294096526),(2340,16248977302157),(2342,14536653842168337),(2344,5000311534264841),(2345,5990972183830573),(2346,11842315641361),(2347,23380216818244),(2348,7612422758410375),(2349,8174410238603925),(2351,22994559117),(2353,3768428022059512854),(2354,1921961886897453207684),(2356,1952977532969702343327254),(2357,999924496880488220681059862),(2360,65383095),(2361,2994939759442457),(2363,14539542489505306),(2364,19598094147609),(2365,8530867040388258),(2366,5588936221332884502),(2368,16386830994574),(2369,9714395154229764),(2370,7611458537465989),(2372,17073763355304),(2377,16317833628297),(2378,22586398345),(2380,4256187252598905352),(2381,9998206727893516),(2382,19364384388),(2383,7570571694612),(2386,22859030573),(2387,5992346437310989),(2388,17061789063693),(2389,16655124866103),(2391,7009610039469812233),(2394,600638190021158911517),(2396,1587452352362983956),(2398,10033602097852948),(2399,5436899867153),(2404,27836097166),(2410,66967765)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s30135,get4 s30135 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s30135 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e98faa3eb8f4e3e2a222219885a0c688b1070ca622238bd686b87fe0a483de80589ee2a081c21bf94ae556958229a892632f8a9e3e98faa7d58f4e84b8a1a2888f8221488b11bfca620708b722f78be61038dd224d822221fa0761fb899e3488d161bf8d422804dd329881c22dc8d163138be61038c8233f41c337e86ae2988bde2238bd61ff83de0a4840e86b8e021ab8a622f78be686b87fe0a483de805840e0709bb62499102556899281d8c9a2af899e18584d1070ca6a2f7888e2f989ee1038dea2a78fa63ea9f562e18dd23ce81c2248911238841c327b8a82554955e24f8cbe3e088321fb81c289d4e2327b8a6a2a78faa2e18be641489225328df66408c822b34dd3223840e52b955a560911e4ca89221d8952e55c83b232281aa1da8dd1380e01627b8a82231822229a9bb649a888609f8fa63ea9f563d388be3808e2289294ae556a4d65604e2379f856a7b54e037a2856a7b74dfb10389ee0a487fe298890a24d8dea310888e86b83de8058a8249a8fa67d58dfa37f88363808f3a86394ae4ca952d380df56529a4d255d4dff5568f3a5544dfb0c39f4a5564deb55a954e3ce8a6a5588a9e7cf8921298c7fe0a489ee1aba1ae2ab8c6e30b890a24d824a09f822215f8c723118b723238c5e34f8d6e2988a7e2a78faa3eb8b863e28dda8888df692b881a37a954d37dd55255c90522e894c937ac30e8d59559376d506542830e5434c5f2ab8b321038ae62e384421fb801e89d4c2f1ab840e1ee8c4a3148dc22f185ba2c589a2096a2ce15f827a4398b573228ae5268cbc60528943863852d0ebca6e06088be288888690b8726576429330b86ae8638a0e055a01e22387ee1ff873a169899e0a4890a310824e19a83ae13c89410a4cc2e863899e1ab87ee16d87fe283803600ba1ae055a01e0bf815200f801e1639f5e22387ba096a402313a2ce0a48b563228c5e0b086610a4e2ce10381260a48b8e134884a322827a282987a273499f1ab8a0e054803e007802e1638bde2f9840e81d899e3108ba20498259267cd22345899e2688d5a35781a5280cd5e2804dd7350862e3238c6631a4dd32b98cfe1778b5e3134dcb6f59b9e1579b4930bcaae30b9046323895a312890a864866930bcc2e32b8aad30bcaae29b89ee86b8c6e30b8bc63128c462428b722a78faa3eb8b863e288d242095c6888a3565864c2f3729646223840e8078c2d372cc6e0a596ca2428c4a31cc5b61fb46af14486ad30bd61e4518da6586a24a3148c4624d8bf257e868e58243a70b388d23db87ee7d583a52f3ca72248495b1038cfd1e4cda657a46eb502942d1abcbea2aba1ae1fb87fe0f785b6312824a093893632b840e2fa8aae14687ee16d8c46088a24a5bf8b72312890a223873a31b84fa10b842a37286ae1ba8a6a2a796ca3e98faa3eb9f562e18f8a256879230ba2228f494391e4d32a4f7a2220a594ad1bac6ea1e4830e51c479331c8bcd1bad68e51a95568ab95fd1abc42a1e48dd25fd842a374982a51e961655b969a34c86ae95c80ee1ba838668d4dd329a8a9e3e99f564ca8d29372cdd2372976680c9769372c30e3724dd3541974a509866a5704dcb5d69762369975d371cdc67599dfe14d9e35371cdc6777855e7484dc7151853a7514dc33128b523144da3092a4922d48c49322ca7e34e8c8a35a4d777429d0e14e9d1535ccd72767853676a4d73157854676648ff1e5893640c88fd1e5c80e1e5822134ad61e3699619347d4ae36994b133fcc26088a305335cbea8684cb70d582ce812a53531ec03a8bb4c732348f6e7d59b3a583830e57f4bcf54a8bce55b4c2f5e8952e23494452f3d56652a957e0d99a6234c8e5a2a1a3e52c8c9261e24acf24d91612afcc9a449450b33e8cf6790850a14e9ea12aed4ee2ae9bee14f9e252aec56a14e9b8d2aacb8e0bc4a6709685ba3124a4b6dc9b7e6e39a2e6c387c26de49bb14f853a6ef9b166fb9bde68e9bda1f0ccfa1f04993294a2120bc497725d998215a988125dc53e14e9899156c55a25d89ba14f899126ec976787856a6e1497715b85721509b75253c03600881a1250d59e3699599232c9428d8479724d88f9153c796153482f28191927f49d6e856454f1539d451fac07606847d71799a551f2ca7e25d43470ba834626a86951f0c86220747977819d221509d711e4d7a681997a11ded3262e9473790b9f2e49a472f0ba90851bac3663d093291b9cda654a454f1539ddd1b7d3621b6cda64da46d722182551b3c21607f9c2d1b1c51209f469330b8cda368466b0b389ee1e246673508525185c62e31a46131e59ffd17cc2da1e245a390e87e5145e0c61de45034e495ce1cf95e5129c4a64fa8501142de0a33d9e01140c6ba1a8942d13fc2f61e99f39129c4a64fc93ea4ff44a712996521ad967d129c6a64fa9661115cd023f7444f3208c6910fc05237a443715081fe23888ca17e442b4ad932e27589e2521441b29b8fe9105c596100d5aa09f4307166933209f429f17b9e35) (ReplayFast.packedGroup 6 0x6dc405714f853a003da3a6faa45a6d9400300187fe2c58016000a2e2021822e87f8b8e13681a2053800e2ab8c36175400f10182f28ae8c8e2f78cfe2f4400309780061ff827e0f7a2ce1018b16005a1ae096855a2f78c368f183a638c81b60158976160a24a8ae8b8e1108a0a00680220bf9326000800e14e9891160caba26e8a4a15a9dfe6a59e1271e87c278541b713681b5015c55a8f18e3230d83a62f7a2ce1018b162dc841e2aea24a190a2ba28285822e3844200680220bf80561439325160ca4665099a2621a2123768a1690a450f66b8552622405701599724c9441f107850e1549dea2289de5143dba66c49b966e887c268c441f78d9aa271f9e561f09e510afc4062c5a0ce8f182be0bc8b8e1104007005800610041b72d7a44d04fccfe1744007097801686b87ba07b87fe08b824209fa1fe2c58dc60a48bde30d8c7a160841e001854615791d64599c226a488ce027805a12d86ae007803604c86ea2118b0a5a59dfa2e3a2b9001c5560019d1e7579c1269b8bba04f88ce027850e06d872638495124f28fbe1ad8db5160c5827529d8a7499d7e69c9c16130809e04f88ce18081b63838ec5160c42a16085367989aa270a809e01684b604f88ce19781b5160dde26a59c2612a809e01686023b08dee03d88626969e11107c2926448582151841e15791d64599c226a488ce027805a12d86ae04c86ea2c28b0e77e9de63568d5e3c246eb1098e6e38181b51abc4b60169ac20689c76022831277980f22c3a2c5197ce0a3849f623e884262a88aa62fe458331e85560019d1e7579c1269b8bba04f88ce027850e06d86e23828e1275090123e88bfe2fe8da62ce8aa22ad8ae631d8c62758400714e9d3e69a9c0e130809e23386023b08eba37b8e0606d81320019ac203c83127194557459853a754442b785853679543b31c996650ebdc9672d853672f43a7203881223d8221097c25e0d8c24a1ff431b09f82934cc82920c6853a15b9d390c6dd5a1559d1d0a4d3325ad857a8e1425f3108016070c55a09f40171ee86ae0d887fe2ab801640b8a7e09e81c215f86421da8c01005c3620978016070c3621ff86ae5c189a231240171ff8b721ab87ba070827a0d88aae31b83de005a1ae15fa2ce29989360e983ae0c6a3560a443af51e94720c394690e9c3a60eb9b9615b9bc90ebc58215a9e450e9de366ef85727a943631ff86ae2f78be602a840e86b87ee8c4a276007803686381c20b085b61699132110817e31084e2932431b54497660e995c90a4c6b6609957a0e9962102ac80e204822224d80a9070ca7e1ab8c8a1039f5e86b87ee1ff85b216d85a61e5904632ba0ce33ba03a0bc82be1108b8e05fcc4e09384f1005e18e05f8a7e0a4a35610a8aae323904631b801607086ae2568c4a24287fe29b87ba09e8a9e3ea9fca2e1831a0d7c35a91a431b50f892250e429305f8a7e28d8a3228b86ae86b87fe35783de863858e283802e007803605482fe0b087ee2678656282863a1a289ce2b4a592212417f05f8d6e645a18e05f8d6e1ff83de1ab888e2f58d6a00581c286b87ba0c6890a24d8a6e3268cae09e842a2a78fa63ea9f567f28f4e0eb82921ba431b1ab8d6e283802e00d803e0078d6a103a4ca049a1b62f7a2b905fc6ae1038d4234e8bca00b801e00d803e052817e134831a3108b8e049a4c90c6c17e1ff86ae3508bca34e8be62568d5a86b803618e8c4e09387ee16984f23f242934ca9ffe512417f1ab8d422f2814a00f8d3e34e8d36070817e097cc72311417f2ab840e317a24a15fa1a9005c1c20058d3e2f78bc60978c4624d8b724ef93c22ab8d6e31b8a7e0c393c5005c7fe0a48be62f5a1ae07093ba1ab888e4f48cbe42793b610383de4eb82da1d88da64f38f3a4f189d605f8016320a24a2448ace4f0429307086ae42793b609789364ef93c20a4868e2ab857e2fc8c463238c5d0a4d70605282638c5852d097c6ae31285ba30b825e098814a1fa41c386b86ae0a487fe0f78a62070831a31b888e80589ee1ee8a6a197827a214835e1bf8a9e3e99f564caa18e54c435f2f589ee1d88cbe369835e55c801624995590d7cda629a89ee103817e37f892637d8d1505fccbe1d88bde2f98bd6103801624289266ed910281d899235a8a3602a89a634640ab30988f5005c93e29a8a822a7884e3e98faa2888a260d783627d5903e3e08f4e22f83b2363883220188b205f81aa02a8bf22d188da2068ffa4418015214ca6a31b888e52c8da652b94a224990526409491197e1ae1ab82921ff83de29881c20c68c6e2238be61038a7e3ce8c8a81c9f5e283815223f865e0a18d1e214958287e9531214c9ee1d88da654b891e55a431b223840e546949a2148da60c695163ce950d214c88e5468fa67d59a6286394fd070c88e0a4840e86b81c229aa2c25458f3a543831a3ea8b8624895050c6dee654141c3298888e2f5a1ae1ff82920f7a016070a00e369831a1bfc926557431b1ad89ee2a08a6a3698a9e6bb955e)) (q (ReplayFast.packedGroup 6 0x4ca8d321c98e5e0d3827e3e28bf22fa93826a68c466098c6e5fd8b765a6842e2e3941222cc51a8ae4893220888660389368e7487f006a539216c17629e8886926939d214cb1631448330d5835a577481f28a827d040c42e040a441201cc9a8d59f12345827e0678c421c99bdd000c002142c97e14247f724997f91fac88e55d47c307482210f3ca9a284a32a0d242ef0bb81da0f3479710e96fd1c0c51a52d43430fb83411bfd7fa36997fd1bacd2a1ba932a80c46eb5da932a58646e30d69af11abd47e36c945509bc26e5cf411336b9575041df8a8f7862204481063d7465f36b961d18cc906088459740e8d15151c59636b8545165d7de36997e1160ca2a5c6455b81d8a3628ea2127f486162b9455781d89cd151d7e236c982d143c006142c3e61ff447b21f8701115c48276d442b56a859645743fb305a48d0e7c936271436f0a596e90afdfd22ab41b306c96a90a4d16a4618dae45d427b36c921906ec27a36997c206e97dd09ed7c65f881bb24981b909ae46259f41b336c8daa5a9406b35c84821228069059ca3e1c5413b81a81b1015d166015854610a40571559d7d005d41209f400746f800300580022fa859e5048aae10187fe0928da208b8c4a0f78c0e8ae40030008006015808641184421ff824a0908c4e029e2fa1fb4057029813a86b800200180560598292313827a09a839d0a4c24a7234167001836204e80a60008006015827e09e9a6e00582922f98bd66d58162313816687f8c7a309a306322968e5a190aa5a2427b0909c8d04ec0a60008016001827e6d587ba07b813a09e8242091822a1fd8c4e70385c235d849a0fe427b04e8016000827e6d580a61ee81ee69a8456000801686b8006015827e6d5813a0299a6a13282922f9827a35d836231385c282d836e0af9d2904ec016000800686b805609f9b560a48be6029827a1ee81ee14e813a69c84ca1158d7611e848f0929c9511ecc4e170a0b60db9d760afd6920af9655115c4ca3b68f2d0feceda895427b696827a14e9d7a217886675f824669c427b74b885e21991660919a69029c016000800609f82922f99b56029855e14d827a6969e12217886645982466a5427b000801686b8006015827e6d580a612c85361578af60a48be607b9a5a784807209e8c4e0fe8d720578f466a58fce08a9faa8959c250fed656170a0b60db9e0e5a482bf1d8959109ec24a72d40a70018362005a1ae0008006015827e04e806a0169b560298af60a48be607b8c4e059815e35c826b2d8847a05fc01a00b81a1059c86a2199a5a79c415f0288b42828413b09087fd029c48e12f8d7201a824209187f61708c4d01adaa21519a91015c0021ff80561fb40070058006100405713a84f6170a29d014db1268c83126e540070018b32015840600080161ee87ee32b8c8e1ff827a1568bde0148cfe05f40530fe84622b940072ab800602596d9001caae2f9805611f840600080161ee81ee057863e02387fe01484f205f82360018c8a33f40072ab8be60b0827a09a8aba33f8c56001837e2c1806a1428c7501ac802402901605983fe0af813a01a85523739daa0299c290afcde67ea9b626ea9b927d09b95059cde67ea9d9a77b9dda7d09ddd001c0060af8166180443335087150afcb062bb9ec615a9bf9014caae1ff800201587ee2f9847e10180161ee81ee13583fa1708c4e08f84620bc84d28338c5609e8aba01482be18080062a881673a88ec1014caba0df81660149a326ea9afe142841f0178fdd014c06a1549dee0149ddd059caba6e69aa27969c2a01a850a3f7415f01587ee05983fa0058aae2f9840611885be11782f21348d6a057840610c865618c80490fec80e204822224d91a5059c7fe015840600084f205f823619581660f7c8121e541671ff82362ab8be6005a1ae059a1820578d6a81c8d3a18e415f28d8a3e057416718c8cfd015df6e411844200a807a02380560598406005855a2f78c3a306a2ba160841e2ae437f7949ba21549de5015d046110808e01e8022007801a7db8002005a1ae1ee81ee3118c4e2f78936224805611e8b3a05982be0f79b126e89a326ea988a621837d0f7c0160fe850e1549aa271f9e5266a9e5a0dfc8661158aba3568d5e1ffa18e29783de0df445733d881d0fedde26a49de671d9dee21983864ef831277742bf0fe853e15a9e1a6a582be78443fb0fe853a6e09a2e0af9b790feda3a6f69be20afc8662bc84ca2df825f3c18601059c7ba1ffa3c609e40570008c4e00587fe08f85d5014da927798456708400733d800614f856a7864007874853a6e0400309f825e001a2ce1018b16005a1ae1ee81ee000864a18f808e2ab8fca30d847e2e384da2cd83a60bc82be35a82c228f803609a87166b0805601481666e99b926d89b966e69ba268c866e1b888625ca4167154814f79588a2794405377a9a927669de66da9df6028886201483fa059a27d015c6023b08eba3a38056053856a0bfda96788a45a767414f6db9a2e6d7a272) (ReplayFast.packedGroup 6 0x34c86e228d8bd24718e451cdc74e1d1972d089c7ba7eb9f1204281721caa4aa16887e60d68f26599979638782251a7c52a1ee9fae7c4810a05c872a92a81e2281a15629d82c61f3869e1a8966a1cd96911a7c52a1ee9fae7c4810a05ca4aa07b869d1f3d7365d487370d689328cd469f7c4819e6e542c75a997765eb873e1a882c5165ccfe20494ea088452b29d869e07887ba7eb9f12042872a281a15629d867e2d08dae1ca934e165931a0d686a214a469f07887ba7eb9f12042872a281a15619f93224d5936a1a885e21cf835a06085a119fc3d616645971a7936111ac0ea21542c70d685a1089c92a03a822509dca8a278893e32482d60b186a632f874e2398e3638ea07a3e088022c18ede40f8b8693e867e09d86790e2c7020e2873636b846a1f38c9a43190ca1ee96c61658a3e2b447cf326846a1cd94421d187220d68a767c49902506865a14a93f91cdc46a512948a0d6872251b89267c4a3360609421156df1264094225008b4614ac182287446b1568dae15687ce0bd846a1c8872a7c496d511accce278829629d89521ee8c9a7c4a15664096c6269810a2afa37a3458b962df835a14a895e7f2846a3ea8ae62a7890a2e496ea1cd97f12dfd6ea5e647cf3dd89e229d872a2df9ff61f3895d2dfc2960ed9735156c55a0a58a761ee8c9a7c499027c1810a8c78e4e7fe81820a297965a3835a1d186ba287c5e2168455b5eb835a1c8902631b8a1d0e2c702156838a36b90c643287ba3268b3a2ab84d24f989ae2a6438b1c0855a1ee8c9a7c48422640810a36b872a0a581820e28e4e81e9ffa0b1828a5d243b70b582c61a988e60ed8e3a228a1dd2a9df6a2a6455b0dc8d4225487ba3269f121088b3a640a0fa2aba2f60428a362f5872a156948a43484d206090aa51d8b2e8eea2126f6970673b455b1ee9f123269902042872a2ab8bde2f5904683e8a760a589e22a98b7e2a7890a06090aa0e28e4e81e82c647d855a5d84b7f0a5872a3ea9fca8c74aa75dd8aa66014a1f6408a1d2ddd72217896a52d1c6a61a89401074c1d274047c374087c20d242772d382751f3c81a5d447c733287c60e4c35629d8392393a07a278902a1f3a13911bc2e211b469f48492160d2446f1e986961a7862211b8f5d2d0c74e1d193412cecd4232141030459cce04041e320181e608881e2350879a0dc93720b8828232686660ad866201e9a4d10fc86610f4ac33e4864d186c42e90d427731689e22a28a7624f8ac231d8d2e4028d8e3798bb618682763e34b0b0dc879a7c74af707988052b4c7a673a4a1f5eb948a6018a1e5a94acf7f882892adccbe2a29ffe0b69f510b1c9e20b14aa70b586a68304a9b0dc879a0f14a8320d890e83f8d251c0cefe1c04973276a4311c0ca8225b870247a91ee8e48bea4118a36538851a23a47033dc896e2a087022758a766a68bea3088c6e312890a2a78fa63ea9f562e19f0292b881a58047032a0896e3dc8a765dc96227c08e5a7f289725ea87ea05892964a38bea81790461c0859d25cc96e4a5928e2a08a321a4a0da25c4a8325b8f7209f872a84d8a822a683562a989d61cd8a265d78fb64d44aa725b8f7209f872a84d8a822988a990d0ca4a0d048f717888f52a6d5e60d689d61cd8a265848fb64bf4a833dc896e09f97725888a630d59f02295d1723964a4b26a89ca91e4a333238a55289c92e4134a0b28288ff23f898d286cfc22f640df20d890e0374a170ada509280ca025dc4a136a6827d282cd4e7f34a035c29621271cbee91148e729da0f27fc88e526edc5673b895673f49a328d8bd1267cd9e36689ca30c471b1e883721c6485b2458859264c07694a819525dcaf288f459b25d9cd90c6c59a0c649771f89cbd196c65a50a491f3458b8a2e59fda3518cf123fcc1e088465b1a893f9010c412009804210182c219648f71a887e5236de36793867276a489390b9f767c0483f29e835e1fa827e058a3d9189c45a20f9f8a2e38b9a1898ae6146813d215c35e24a8e191abcbea6a6a16e311425300082521ab8252000a301094cf7200082521fde3021abc50236a854660a45036098dae60b425300082523c087f684d8efe1ab8856609961a140892e19a485736c96165e78e8603997f51abc6ae51e47f70948f0200094565f695f224ba0d219a425300083ea215a1363bf825251f982658685021fd8669094e1363bf826e36c947a585979e7c08e863ed8e5a39880d66039fca3d98a7a22487ea05897f620d8251215c00251597da57ca1363bf8fb691b97ca2448669201c2e221547eb0d687220e546eb1448282040434f6f0838909bc26e5d940030d3800244391121ba938255c46ff2228bd11bac34e55b8da61fa46132818c9a8d59f4a8d78e4a83a8c420e9434f863897e000834e482920e5e7888e5e98da64e097a10d3c0063c081760d3961624b888e2018d290d3c0063c08002223834e24ba1ae05d88060018f0229e86ea7d58fa63fa86fd0d3e1ae0018f0220c927649e976660a8612))) (q (q (ReplayFast.packedGroup 6 0x14543cf4818f0242396f1078c31602480fe078a1660f387ba0fc963e36b97650f3e1661ee83f236b947a1a9874e1e69cdd0c5c09203f83ce189a1720c59ef2885880a15643177bc83165eb46273c0812e60a97a629e81761fa9fca3ea8fea5ff458332885810f3c09203fa1660f345830ae94e66939a7e34543cf3c0a01260aa0120f394822bd8806160981606a85ea83943cf29ea012189409319f80fe0f3809236b854f85ca21620290c65bc409303f867e36b83ce27f89f69389fae1479f5a88580923258a7e6a6827e7dba09210396da15343cf1ee86ea09b86a236b83ce51e46a336b86a25e787221ee86ea09b86bb1d187a6399969a1ae9e991bacdae1ba927a49d834a51e46eb36b82d61a9874e32f86a25e7835a1c88d323269a9a7eb827e5a688f63c68ede3be903e93e86f2363844613e8bf207385d51a8cd420dca2f61f08c9a1ee8aa519fc0fe04b923219f86a2859a172156df5a0a18c9627f8a6e85586ea0d687228148e4e81e87021cf855a27b90a51c0cc9629f89fe47ca0911bacc9629f89fe488a0911a8d2324a086a25e986ea0d294811baca6e7c4827e5ff835e249a4f11a8d4f229b9482189c4227eb976e5a786265ff467f60aa1665eba1720c5ca7a7d682868149fca3c78e4e81e8e463b78722885809232589fe522a1565dd90a61cf86a626087e60c584962e796a50abc2e20f582ad189c926414452323e8221147c6a61ae965d11dc3d64cf443329d8acd040c5120a081010e4c116718413f2a196dd03fc0fe36b813d0c2ca3e82242d32b0865109dc5221478ae60128ce211d422732a898904fc13e089872a5c787225ea87ba28a82760fb87da1f79cb909dc22604f87225ea872a5c7a0225dc8a2a5889f02397a08228094860b680fe32f82d2144928e4a586ea5a886a219e860a10c816f28fa32504fc0fe36b813e1ee816e069c3ee166416f09d822603f813e588875287694865b1928e4a5928a4a4893e0de97aa34c81a65c79a9a2fa8caa33f8c4a24d980205b9819069c0fe34c87520d58a8a0898a7624f87360d78e467d5903e3c59fe60c2888226581aa9008d8e235981904fc22604f93a203f827610897aa1d187a679385ea0e4971d04fc2261ee827666984225ea835a5b1928e4a58cb21e994862b4902628f8a4e2968c6e3589a9a2f984d2069847204f43934a3929617b86265a8427703f8dae03f82260e497aa0d6977209d93a219f9a9a31b822629da14a3939ffa248980119fc35a08993a21d38a76254971e05c85ea14586a25a8819e46398010e4c2265dc80fe09d93a21d38d4222581765888b0a067879a6f5427703f82265dc874e2a2870229d893e1ee83925ea835a34c827658887b67c08e5a7f28f860e5835e226971e2fa9eb909dc0fe089977209d867e521473724d981a870835d0e4c2265dc80fe09d948629d94f258883567c08e5a7f2839690b81621a7971d09ddff609d40ff089870203f83921c8872a5eca0225c943931c0822660c83925ec835a1cd870208983925ec835a03f96c61e59831208c7e27a647971e59726060a336200c92660247974aa92ae2fa9a9a4118c6e33fa4f63128b7224d98220c398090e4c0fe1c0822660c842258a83560e4873728993a90e4c702089842258a92aa4ab83920de948d0edc9362fa9a9a3128dc21cd43930a5839103fc70208998322758a765de80fe4ea83b61c8872a5ec972624b8a9e3e99f567c08a2a58a43b7089870203f93aa60c89d6089870229d8a2605d892e2888a9e3ea8f4e22d881a60240ff1c082265de983227592aa4ab87ba03f87221ca97b25c98bea0ed948e071962a1d282da1e2890a6a68dc23128f321cdcc0a8ae41c70a083d60dc82e23c881c679e879601243b73248c6e6a640ff1c082265de98320ed80fe58a9f027d58fa6200983103fc2261c0977a5ec9ff6523835a4aa92ae0f580fe073890a4c1a0568cd43b71c082265de98320ed948e1cd88037b998091cdc2261c08fa67d59f0253c96290edc70208998320a583b51a7cbea82b45e305c9b99089c69e8cb885620082261c089521ee87b656f87367eb9f127d2810a2e5882229889321788dae79a974924ccdae5974737089870221595be1ee87b620087361ee9fae7c4810a89186a21789e39239c2b610e864d215c7ce1a741cb072a19679e843a90d48031c082261a787ce281a15656f87ba7eb9f12042872a85588020d5a42e3919fca7d58faa7c097767b99751200c7ba7eb9f12042872a855962658195d256786a217889263ca47cf3508c9a7f59f4a83e8b963928aae28f8bde310a2f60e9a0751f1df027ef88f51cdcdae572469f08987ba0fa87ba7c49fae042872a166452b3269f1218790463f2438b0a587c50b4c74e1d495c9089c70208983890a4cb3e20082d1089c52a0788a761a78dae7d29fd633087ba7eb9f12042a4aa281a156326873608982925cb965e11a97490a4c72a2e58a0646487ba1a8917a0a4966620b903a13482f233f835a) (ReplayFast.packedGroup 6 0x32a88362069a9a21b96be45c8f3d0a3c2da0248cba1d29f02397a0821a08f8a3969fca11a83a285c83568178cda29e8396058828e21d829a09f9a9a2fa859e23088b10a6c356915428f0248f024c68182277849a0ad827d05ac2ae0d58a8e05b83a2024929a4a893a65dd90668f886aa0b69f0211a8e5a3979fca3e2a0821a08446904893e2778a763cd9f920e58b4e02c828e0a682c611f81168e0845209f8e8a05a8dbd0b1d6a62dd849a0adc3266a642af05b80d20e896264be82ae07695e20d6a172585a05e292828610c95fd0abc0d20e8a1725858092277962605b92fa453914a01082ae578835a308a05e3ed96325bb960e3128b7224295fe3ee881a20d8caa21b9a9a3cfa0f656c416f03483a202487ba07b83ee05b82b60b187227c197ae85c979e27782ee5cb87aa81642ef0248cba1aa9f023978f8a30886ad0b1c0d21ee81ee06942b705b80d21ee81ee0fb83a202495e258982b6572a37256586be17b9cb90adc72203487ba07b83ee02486aa736416f03487ba07b83ee0e8828205b82ea1879bce1e3a01a1a592a635095b6149416f0ab82b61caa13635080925dd90668f897221aa84fa144860a05b87150ade13622597750abc0d2076429f8c9827d076e13658940d30248daa03441076a881f270a40d319683a20418f724a792a607693a60a784760da81ce0f582e23c883920ce89a6034429f07693a64a792a614c872a0ab982a29d8cb253c8b7606082c5076d2a64a782e2024829e1e9842290497ae29d86e23938e5607698063ff96a685d9f8a26a8622285a4b23d741db1e982e20ad82aa11b82ee0768f5e270832e922429f17a872a02497761aaa41229d829e5eb835a1cf85150a7c372201879a350871216a88d9041c65a0e8881e09f8746590874632c80924a792a65eb93a61c881065a986be0a747473dc80924a792a65eb90665dd87220d68bea1aa9a9a90490465918c6e32389de93d84762dc93a634290c240841071e982e204147432ee80a21cdcb4a1148e9a2fd471b87b9be1129e3d63d89e3d0e8c09236a865a12983a2522941a4f6872a0d58efe2249429129c09236a865a1c643a30248daa02487361d0874636c8d3643190ca51083a28fb8c12301a2ba6a643a31c887ba0e883ea010942a7c08e5a7f2883e12947470248db25224743196a13652247370248db24f6871b3dc9489129c4a6736446b02486aa11a470327086151bce2ba1348d61145c5ea14546eb1e88a090bbc2e21e982ed1aecb4a2fe46a70e988450e4c3d60e444a71ee84a51a8c9169264583203858119fcd4e1c646173548615113ccc2113466b08a876d04dc7a604d465f000953d196cdb2024404333a8041189cc123018c1e0888ae5168dd063018c1274d82227f442fb32582f9149c706149459734d9fcd0efca920ef455b127a55d140cdaa02444fb0b6a0867c0426f334a05d03fe57a814409313e850201080fe1ee8a6e09b80925e88f021c8835a24ba14a1518e467f29f563ea8a9e261a00a3dc9619024e172024426f024a17209b804203f8dae3bf982d09bc09285c809201080fe1ee826e156961a36b9f0260b9f563ed8fa6604926a27997f9156cce61514503024a1721568d7a01080fe140455b024a17201080fe84d982d13ec04202480fe85c9825024c042156a2e61658dae010809213e80fe09496225eaa0363969fca32b9a9a0d7827d165c4fa024855a010983258a97b21d0880219a44fb01080fe8da8251024c55a010a2e603f8042094855a8da8cae6a6827e0248dae5ec8a6e0d79fca3ea88028424093010855a60c80fe09487ba8da97aa1d1835a32b9a9a09f872a02483f24e8817217a84fa5dc87a60679b2d13ec6a629e85a1024c042156983203f82521eea36a5ea8d321d1835a4a38cae6a6827e1ca81ce0d78e463be86f213e80925dc96c61e98ad21768a5a3298cfd024c7461a982d632f8d323b78efa40f86821bc809236345832b28ade165455b34d80fe010a0ce094454f1ec8c22073899d147c96a09f434f203881218c409311184fa9204043024804227fa156147834e29ba2162029f5a0a187ba7c49fae25b810a1ca9f9236b8701147c34e7bc8f3a36b91550d3e17214787ba0fa9fae8da896e0d3a3ca1ed9cdd147e216202914a5bc404303f80921ee8c9a7c49fae042851e855a32e14a8042274883229ea4563919fca7d58faa153855a2a78dae8e5455b585947a80d979d153cc9a74d8222247451f1ee9f127eb810a147896e19783569158e467d59f0209b451f1ca96165d9969a1d287c511ac74a95a43cf08889360e9431732883150d3c51e19643177da8581078dfd2640409302480fe0c581e236b83ce0d3a1725e7a1727d28ba27c4969a5fd971292a84690d3d2060d3854e93891e25bc454f1ee979e51e826e1c886b90d3c3ce481874e156854e1a986261c89f5a0a19fae7c4827e92a81720d387e5189ca7e27f8c9a484a091156c74e5e7947a0d687221a99f127eb971292a8a7a)) (q (ReplayFast.packedGroup 6 0x2389a4911adabe70c9ea610d9dfd108de1a6b59ee210d9c45027c09e10886fa06486fa0de809f1089d4a0279aa212d9e35115c246312442302786fa108846a1159d1611bc492759445712a845511acc460bb8c49111c44669c84ca760444712c84ae6b54423027842269c84c2759442302784ae12a9abd0e8c5ce12b84826a141930909cbd027cc4a1be809e0649aa201d830605283a1064c192312437b01d8379064c09e0c186fa05281926b780760e8c246065419302786fa064824a0919a5d064c09e0c186fa052819214c819601380760229a726b684ba2eb8b0239d419309f819201d839769c85666b643932cf8b4a771438b2eb8e750dcc80e18c409f31186fa0278c4903ddeda761821601680f62188b1a7b2436b08581fe710435f08b9ca90adc22e1ff42a72c680fa0ad409f02782a60ad84310d4cb4a27ca27d0d0c40e3558bc90adc44609f856611a42a70288b1a14c80fa7529e6201684ba39b9faa89740fb14c82a603e83427139d8a0ad805a6a284b90d0e45a3a29faa39c8eba0c782b670542a77ba9d86916805a37884b903ec53203e9d7a7628afe2eba45a2868e8903ec5320c1805a12e8e6e39c9faa3afa45a19185b27af409f0278b1a0e5843203cc30605280fa75e9c16759805e03c40fb09f84220e840b70e49d15027c53202d83522c6830605283722c6814a01684ba39e8e7e38b8df20d09e5270a9e36027836a065808271f831203e881a0a943430d0835e16983890ddc31294140b70c180b616a9d1502dc5322c6830601684ba39c8ebe02d837676a446b123819d03cc09e07f87e21808ec237b80f20c49ac271a4447067824a73e44335c19cbd108c05a09f81fe1599ea67b287e22c386023b09f6210943a370a8566712439708c819d0e4ddaa1599dc90d4ddaa7459dca70683520c7438b70f9c2a70e83f66a286450dee1c60c1437719185b276f43737529d7a7599c1607f805e0ad809e3b08dee03c831271a9c96020824a065436b0929c060d79cbd0d0c05a7b29e9e7949c3e2c087e20d0435f0fd835339c8ebe0ad434307f8ff102dc5aa0c1404b02d81520128a0e0dd862a35085b21c3433b2cc8cfd0a3c0b60a342ef02f84de0bb43278338e310bdcb2a1018b550bbc07609181210b5c23223c42d39168e9a1ae42b707f85f90a3c23a04840e74b393b203994c502ccb4e02c8451076d7da20697bd072c1ca8db95321d394fd072d51e552875a540416f4ae944e03a93f1042db2a040c56272540ff22b9ec5034db5a6ca4093024930e03b936d024c0e6038966d010c65a0108efe072835604080d20248daa09f80fe5eb8a5680d40ff03481ca0b3816d010c0d20c081ca01080fe0e2825232b810a47882b5042c1ca03f9f021d28e5e81ea08204241cb19681ca34d8d960a3914a07280d20c0804257281da5789ff609482c732b82b734da05e32989aa3368cd225941db0a381ca35e81d9072c65a072828f04080d20c0809201087ba36c8daa09f872a0a382f61e98ad228f83522969ae24a792a65b182c6094902631ba09a0ad86f10b1d6c632b8ca68268ae60adcce21df428f3dc80ff040827e0248daa36c80d227e86c20c0804241997760b5816e5eb9ff61cf825229f8cae29e835e03f8e460a18ede919a42619e416f0248042040827e1ca80d21b083028da82520a5a0f2060a1e104ede361589d65042cd36034809227e86c20c0804232e82d671790a619e82520a1860a29f8ca632b87ca826880a20a802604e410319680d20c08042040838a042410304096c605b80924528daa589816b4118d3605a41cb140962505bc10203483021ee8bea5918ad105ac6268fb410302480d20c080421408db204097763dc8bea572838a05a4103034830201081027fd810b25a8251040c09203483020108db2040810a5cb8f722fa95e25c2816b96a8251042e136040c0420248db236a80d21b083025eb869e8c98a2a0588a7e5898cb609440d3196809236a83a205b816a03481023bf872a1c8809204281ca5cb9f0632e86aa7c0874a85c842e13e8e5a29e979e1828b8627782d1072c27e28c879e1c18692271861a1ef880e08890920928901042c72a01087ba0428a968178bea41189aa27289b61de96ed040c0d205a872a1c8816e0e880924a792a64e997ae5c88d420a08102072837a1449776419a3e2903828e13e844618285d61c5830a0abccaa0a6cc8e33f428f024977641986aa0b6a1427c040d305a8722034962684d95e105ac16a3bf82ae05a816e0e893a60a3811611684f213992a64a783560ba980685c982a0a68a4a0a184310a6cb8e5b184d2116869a1908aad0a3d3a602496a61af92a64a7828e5b19e362dd8bea166904633fa4f6312824a7c2a3590a3c952904416b05b83a20ab835605a828e0a6934e85c97668178a4a0a184325d2429b0e880d21eea05e29e9f920a183410a3c3a285c83560248042903828e4d391e647897662778c228178fb658c975a5bb8c4a2dc890a3ee974a) (ReplayFast.packedGroup 6 0x3618735008c0c2008804f0018191008c0c2008804e6b6805a1fb86fa0c1819e109a1c5016c6fa0c1814a01b80424c38216065819e7b68c3e03e404f030802206487ee03081920c186fa001a1c6013808a016819e109c5b603ec6fa02280f9016da720e59ace2c09eee3a08ff62f6889e2eb9ad230f9add008c3061be9aa278d81921fb87fe2ab9e5e7528b0201b8042008a1c60928315008c05a008808271f83121098e6e39e855a3bb9e321b28c621bda555064c1b22c58d367dc8ba5061c18612684966b540c3030819212184a2314824e72a44a312180c206484a201e9dca12b9b6675a88ae77044af0909ca9128c6fa74582424f84487064846f76a84ae6a1419312a80c201b8042121819212684927a89d667a9a2ce128a35611b44a314c81ee161822a77f9c3217f88e111bc74e0939cd90c5c5b631241938d581921d3824e72f40c311b84a21db9a8601e99526539daa772865a76d84c67718b1e8b385320308cea04a8122144831600c8d0e81da20e7748baa2be8bda3fb90127e78c7e31684c218f9db1030c46e128876e6a19db676a84c67718b1e01e9952653812a0488fba72a80c20ca476f12884ae76a475b7219eae2559e9d128e35611b84aa128849a1249ea201e8b1e8b38a4204a81223ee80c2673832a73644a312a84a266a99ae01e8b1e04a81223ee80c21d4c32a72f474f3708c5294486b91d2de5e795889e79444bb7979e562299b9912ac4aa12584b912adaa21279e3511bc46e76a9d1612a9db511bc48611b9d49121c4861209e35122c3a21229d491d1cb322ab47436d99bbe1279a391cfcc9a06c472b6b688a668e47237679dfe1279a951c4cc160af470f4de937e36993751b8e11a2c58fb91b0c6c21b845572e58a0615546f31b09ec61b8c86a6b346c321788626b546bf20b812909acb162aa41b306c82691aec6ba7b69be62289ec91aee3fa229889e6f6433700a83351aacc1a3098c0e1aa46af0fa9cbd1aac2220af448b1229aa1041c1066e644a379684a278d469f0809c291a6e28653046971be824613b46934488dae43e406f2ab865a0ab806d0cdc03e065432b0cd832a2734683674867b19e8db236b958119ed57a36a957d196c4061038305191cc260888c0e2d486338ae8aad18ad4d28a694d5188c622065412700b801e049460b13f8609188c076139461b18684821269d81186dd1612c9dc50cec4060ce45fb73d9caa7e89c05167dbda07d9c3d13fc2160829bdd0dac36a6b4820669244fb13e9c0501be35601b40bb72283e5027c03e0f3819501bc0ba797809e01b83776e68b360b9c8ae794406f02e9e360b98c467979e620279a668b88b1a77885327948afe2ab9f0e19286423f98fee71f9e327e08e2a01b8fd60dd9c2a8869aa10b9c09e3118c4a02e9e5e798847e13884da2cd9aa276a9e520b987fe13f824a04c42e702e809e31184da76a84e26a8847e3129e620b99e5d04cc086699819e0659de214c813223b42e72cd9e522eb82e613fc8ae6e642e76999de21d08d7a0d499d2231859a0928939051e3464a9923e36a929502ecc4602781468b38a42138807a2c7840631284fe02e824e1ff40bb0a3834e048812a1ff80c202e833624ea5022418a460b9a0761de44ff02781461388c4a01e84fe093a35602784e22c78fba846859a67444ff0a38122030893a24183e328d8a5235b41470f8800605140630189891051c09e0f88c4a2cd89361678b7205185fa2ab8c9631ba35a1f884fd17ec09e2c78fba8468622674459f0f88006051809e2cda35a1f88c4a2e383e224d83ce0278b1e2dc84062ab82f235b8c6e29f84ff54d953a0c3865d0f8c09e2cd8146070859e0f887ee17e85a64b3861a13f460f4c793223699319130ddd2770895671c43e30278b36167814607084c22cd85ee16a83e218344c3130860d188c7e28d644c38d684c21f8930d0f8c20a6d99bbe12583e1186c4c28d6460f68e9ada22b9acd167cba2167460b68e8212004459f02781460708c4a2cda35a16787ee24285fa4bb92ea3418a6a3698a9e4bc8fa61dc963682e9f564b692d64ca92c917ec5b217bc52668e81f6692459f051809e2cda35a1f88b8e2c78b72101953643e92de5518cfa0bc8d6e29f865e206908a0829bd9070c59e07045cf94c9a39149c1fe0829b01145c7d220841470518c45115dfd281d8d222698b6d051c146115814602784e22644513048812a28182e5051cc46051809e699809e3128232144a2e2175809e2c78b5e7c48ba5144c4da175414702780869028146140c19605085d5132c4ca1259dc513fda8612ec4926af44af1309db5002da966b79a8617d8ec23ae8e8e7e08009069dade6af9a861839ab5051c09e02184ae0678196051802e00d803e05084b611f809e101a2aa13f88161dd81a64b784ba0fb9a5d13ec1fe69744bb130a4a112dc4b66b584c27a844b713284c66af44af0278086902819e065802e05084ae31185da8aa87760f8846912bc42e027448f6a59ada)))) (q (q (q (ReplayFast.packedGroup 6 0x309e9203c86ad01bc00a3118b162d780638d58ba5017c05e013800a3118b1616a834e10285a630a405f013814a0028c4631282ee2428b5e01b840a0178ba20518aae467819631b8a3629f893a02085aa2419c8a0fc813203f405f3118b16013800a01b80423118c4a16a834e05282ee2d7840a067887e065851a8aa80822b9805e04c83f20ba9a4e2e9405f4dd937e2ab8c82017404f0028c462d7840a0c184da2c780620f3804e2e94063311800a0c184da0218b1e018809e2d7840a351a3ee21fa2a9018c306021a1ca311800a0c184da2c7808631282ee2d7806e010840a0d385da01881320fb87a601ce53a8aa40634dd937e013805f3699379013d19e0bc89a20af400b0179dca041805e7729daa01b8042002847e0139dc62ba828e6999d9e1508bb24c2404f01880760179dca76a806e010800a11f84e22e69d1602d8b0201381ee3fc882a01c9dc1013c00a01884e201340630179dca01881071be9b6622b8b367704063002805e6a184e60218062050835e06540630179dca76a800a11f9c1a10d9a66767405f018800601740a31e083e5017c0a2311805e0708c7201840ab17b8105028c05e07080a25be8061028c00a018805e1be87ee13881c201b804211f8b3602a85ee06486063b08e8e017800a1be80621fb81c201b80420c58c3e13880a1064c5ee1808ec23a385b606440ab7979aa21d28c3e24e80aa798418f2798b21062e38a36440fb2bc8b79018c06207b805e1be806e002847e06284e2314824e08e8b3603e818e06085f9062c00a06284f103dceda03d418b002805e01886fa2cd848630f80fa07b806e010847e1808ec23a38192028c47e2ab864206980a2916818a7ba419303d85ce15ca45a7ba40f768ea45a6fa4063017800a01880f503fc0424dd92ba3c082965b240f71be847e03f99022cc8c4607085ba2f1806e010865a06380f681d817641e40f77d380f503fcc4607085ba03f418f6f89be66c0a1ee2baa23d03fc6fa01b80422cd80fa03f859e05d815f6f89b0287b897503fd37a8d68d027b880fe6f840fb79782e66e640f70fc81c23118bc6314806e010865a24e875e1c44063017800a1be842e002805e1be84e201b847e09f806230f818224e9be668e9bea02ac8c62eb8351018c6fa138806e010865a12e860a41e826a0c986b9017c06e010800a11f81fe07b80aa14c80621618b3603d8c520b5824601784220649fa269240f700281fe02a80622cd858614c81ee01b804211f84e203d8c3e03e822e72f86063b08e8e0579cfa028818b8948451057dada6b3889e00440fb07f80aa018858600280f630f84e22cd853207b806e010847e2ab86421d2846a1818ec23ae8e8e7e0848e02884521128aa22ac866e4c29e9503dcc4a08c85d5018c1fe00282ae07f80aa14c800a07b806e010847e2c680f608a823201840f707f80aa0028306063818a14c865a0f780f60918c4a2f18b8e18c40f72c681ee01b804211f80fa30f80631d286063b09f6237b806202880f60c79d7e2279d79018c06269c40fb31280fa0a99ada0579a7103edd4a03e9aa102ac1fe02a8c52091829902ac0aa69980aa02181a20028b8e196803e05085d6303863102ac1fe00280aa0abc69631440ab07f830602a814a196800a2e38b9a253833a860827e11f80c20a982ad0cec14a0d08bc614b8ae616d8aae591a1890abc432312419306484210a6c4f2002428f13a800907fc1fe002842e06741ff01381fd082c69e79541ff1398009057cb0230f8b1a6b79ace0e283f504cc4fa72f40c30e59aa1018c3f66b3400b8d5800a3118aae19682ad013c37a1be400b19686461b8800a31280c206c80062ab8b1694a812a2e98fba2d6804e04c807a8b3864a0a38a421ff85d60ca85860184133001a0461be404f66b99aa1d4400b002804e19686a9017de5e6a89e5a7948aea219805e057404f013800a2ab8c8e0ce404f01b865a030800a2ab813201341937e98f2d04ccc720c1404f010916e7bd81b1002cc468d5800a2d48b162e9400b8d5804e001800a7738c4a7729daa6a180c201b804204c81921b8860d064cbae07f820a7069b66237a2e277085322bf930904cddca02d9afa745404f8d580c2064400b8d5800a030804d008e11a06c400b00280222c7865a016c29a2ab400b002805a030813207084261fb85b2149878618344271b881b104cc0228b885860218501002c05a00880c201b80426af800a30f80121ca806e01080868b8853216185f63ae9f82872848d002dade2d2800a07085ce8bca262692867216c9ac9002e2e214c8586002405b01680221098131121ca6607044272c780c2196800606c8aae0ddcc8e18941337978c4a0dd823269985d5016daa200880c201681321fb8c3e7959aa21729c2a0808c2218341332d4865a01b804245b81b22ab8c068ae405b0289e5e7988bae0169e4e04c81c26e685b270a81f21838d7a1cd42a71be82a631240fb7978b027988c4a08c81a270a85324cea269016cbae) (ReplayFast.packedGroup 6 0x2b99fd20078616283406b003800a01aa52631083a602c81ee0019a66096826607380f611f8ba20da40f7162827e10383ea4e0834206c40b3002806a003858a94980f602c837903dc00a003806a1628c420e9a4be03f87ba949830609f810e11f80f6060a2b5043c0b218340ff9498c420c180fe2e882d503fcc42949858a2c48bc210384420078a0e0198b8a2ce8ae501ac00a2fa806903cc21207d9c4101ac00a31083a603c806a0038bc210380fe2e396fa1fba27600b801e00d86a621280060028bc21fba276007802e09fa31261e840e2c48ae60a887fe047832e319832903fc00a31083a603c806a0038bc2103810e20b800a09f8bc22c480060c780fe61e80062e98fba94a8b5a0ca8261043c00604a40f3043806a00380f20028bc21038b1231083a62e28ae62e881327f482f21138a3e06e800a2fa8bc2103882e7da81a608d83ea0f486f6049852d06ec00a2f0840e1af410f01a800a003840e2f581463108bea69f827e0828b8e1348c8a0bb811604383921a082e601082526f69bbe076881a06e8cfa5f043930028bea39042ef103800a05184d23228bea09f831e1a082e60109bde6f6870e24b81d9082c00a2fa827e01a81b20bb820a0b99b9a6d984826d142ef06c800a2fa800e0bb831f052958503fd91e66a8562624406b0028bea003806a03f800a31080f22f0837a0c7825a05489410dec27e003800a03c87ba0de41eb07a87ed0decc422e8819e0c1833b03d81824b340f30028c422e8840e3ce81fe03c8b2659da13259b406b13980690c1c3060ce9e5613f9ad10cec20e0849aa10c7c58e8c4a31608b85dd01ac00a03f8c4201a80062fa860e09f82a618a81720c1db9a13f9a390a9c00606441eb2f0a31289d815202a406b03f84e606c40672fa819e0c7400f0199f4a002806a019800e0a98b2a10184e28b38be21ff81ea08d85d507acc420e9a0767f58129003c2a600180667d2800a01a82a6019a35222a8c420e283a61ee84062f78f3a2fa81868928e323c0827e0239e6603e800e14f81e90bfcba204841872ca8bea7eb844102bc18602b9da90b4c18203d42a70199f4a0199d06002806a2e88bea31088aa09fa2ce0e280b207f80f20039e55086c4f222a40af06180ad07add9e1249dfd02bc4ca6a1406701982a6019800602b40fb6c59bda2559bed003c6023b08e8e003853e0bf40b312a846d02bc06607a806a0c180d60b48c4e242847e0de87ba0028bea2cd827e0ce85d606a80fa3f38fda3e79faa3bb8f9a3b2860205e98966fa9b66623821a6f89bbe89780b21418e1e87b8d8202b867636d89ee26640fb03e853e7889e127869dfe0e48af269440fb6fa9bda6f8839287b80f90cedb9a7969e36340a5510c1c2d213c81e90b4c1ea11f837a01987ba002806a1388c420e28bea2cd827e05386023b08e8e8ad8182003414f0539b9907ac33a002806a175837a0198b2a2fa827e110801a007807a0c1860e18a85d21e0817207a9b9a23182d10c1c1863d6830676742d36fa9b666dd9a3a2ee82d10e2c60a6a89b9a0839e550cec00a310806a0de8bea09fa2ce0ce860e18a860a178433b0ce827d0dec00a01a81e7164819d019c00a01a840601981e60f38299079c00a01a806617584062faa11a09f963208881e60fba549019c06a00285d601981ee0d4847e0d7836a138823a313436b2fa827e1a082e601080f76e680f66d9435f2fa80860b243530028bea09f8b2a22a844206c807a0d0c2e61d0433b12a87221d0830714f9da9019c00a01a85d60c18bea09f85d20ce84e20198c4d0cec5d2002806a1758bea09f833a019c066952433b00283160c7cbea09f86820b980426e69a3a13f870d0c5c086667430700288aa06c82ef2fa827e1a082e60109b9a179870d0b9c1821a042d71c380421a0426b0918c4d01ac26a105806a175822a13942bf5ef890e5f342b708b83ad0abc00a15284d2322868201097be5f3a33e5f642a71e185d1062d4b6062426b01a84161758142188406b09a841601a82b6175429b58ca1190a3cbea002426b0028192105420b09081a74f89c9503cc1fe59e892659b406b00285d601a842a06983ce07582323138b122f78bea09f805689081fe74180f253841ff0108699069c06a10a800a064cbea06741332e2a24a82a41071869daa8809e5903fc48a0e89da901ac00a1758bea09f95aa050806a08a958501ac48a01a9d1503cd17636c917d034dfd282a40c324b892a5a340b70fc809f0349cbd01cc4b67969e361339aa1013c4467529aa212f9e59002c00a01c804e17087ed01cc04e0018071020c5be1fb4073002804e8af804e0208c4600284da070808686b8071020c00a0c1a2be013406f6a89c2a78d9e527968d02107405b81da235013c00a01385ae0c18746002804e1028059018c36a0829aa1013cc46013800a1be84da2d78b1e018405f01ea38d013c04e312805e08c824a0f3800a31182ee2c68b5e01b8aae5919a66052840a16983ca22c847e09f9ac2)) (q (ReplayFast.packedGroup 6 0x49c28e01b834e01a800e102800a2d78c42096a2ce8a884162c48bc22b98ba62f0882e89281261d98a0d062db9a12c9b4502dc41609f84427db801a01ea2aa01c80f501bc06a003800a30e825a16b8096105406b02d800e01a806e137826901bc00a0f780b601a818a13d8c4e021824a1ff818611f81ee2caa22e01b859a1808ec23b4800e102800a2f7829a11882f68ae81167b49ece7b1839a7a7418b01a828e02d83de11f81ee003840a0028b5e1368b122e88c420018b1a0538bc20628ae61698c8a04381167b39c3e7b09e527ac88ce1808d863ae8f962ff414f09f800e2d78b1a053807d057c2be24989125ed414f003840a002829a1348c8a045810f0108679042da9614d9a7101fdd7a0439e5101ac28e02d83de003800a001810a13584de313824e01f859a002827e56a8bc2003806a118811f0028be6003840a2b9804a322811d042c00a02d828e001827e0f7847e07b825a31084f62cd806e03d806a042411f04582e66f6410b0028bc22cd800e102846216982f601285160459ece7b19e9e7ac8d02041cd865fb40f701b811e03d810634087e20978109045c1da045811b5f18da65f0410b2bc8b822de88662cf9add03dc0f66f641077aa9bbe88a9dfd03ddece88a9e1102dcc2200385ae0028c3603d80b613d40f7002800e1028b620f784d23228c3a16b8bea09f80f68c2816217087ee2ef8c360128c26117847e07b8bd61359f7e021806e00d866614586820aba2fe0d6854642aa3361bc97b503dd5aa135825903cc3ea0eb40af1369f49012dfd2345400f0128c2200340972ca807a2fa8441012c00a2fa8049016c05a03c8095012c04a00387ee172804a00387ee16d800a0038c3a03d810602b807a061804a001811a2ca844209f8c362ef8c1a1fb87821ff847e00284060bda2ba38c83e6000810a92d9e6614fa5524af9dfd041c00a003827e04695aa30d810602b804a13a80060028be630e85ba03d840e09f8c362ef814e81da23604a414f183862a05c8059047de1a14f9be102bc11e002800e30e8c36012821a0e280ae13c80067d2860d047c00e0028c3613b80ae09f804a30e800604695aa6d48306103860e3ce8f022cb93121b0a131046c04a001819d030d66e5a48dae5a3404b0028bea0038c260888c1a01285ba172800a30e8c362ef827e030811a1018b2a01e8cfe11081e2322a2ba5b18e320b286820b9815e0109b666efa1d20ea411b19a8415030c27e0038c260888c1a0028bbe030811a101811d046c00a09f80c22ca800e1018c3602b8c260888c1a01285ca30e811a0bc81ee06f83267df815e05387d218082e63b09b666f89a3a3a38f2d057deb66f588a27ac4117206854607640c3002800e30d80ae01285ba30e841601584ee03082b68a0404b0028bea012800a0038bbe30e80f63068406045811f7f48e49045c04a002800e2ef8c3a03d8c1a0bd8e32101827e30d835211f811e01ea2ba1a082e604281e6253811609082c226e8251047c04a002800e0d48c3613c411b00282d60798389012c00a0038c3613a8049043c53678440f72038812148405b0169b0102dc00a2fa827e105819e027c2420eb404b003800a30d81060128c26088800a2f98bbe10381b281d8c3a30d85b63098c1a7f480d23448a3e26b8a061a683c60fa80428909cf1012c00a0038c360418bea09f8c3a0158c2607fa241003c00a003806a012409770a81fa795406b103829a263881216c8371016db9a0819bdd012c06a7d2800a003806a016804a07b8c4e1628006025847e2cd827e027824608e82e6042409f002800e01a805a01281ee001809611f9a660da40971628b2a09f88aa110807a02b811e1a6404b01a805a02d804a003800a1628b2a2f0840e1fba27600f80f6003800a162847e92f8c4e2cd87ee16c810a09f850a0028bc21fba27600f87fe16c840e92da17224e80029549f26210a2ba4af8759012c0b611f800e002805a01a840e92f804a061802a01e80964e683f20279b2a6979cf672a843e73b404b016800e002a4be02d847e01a858a09f840e0b5814613c807a2cd804a05e810b6d9815e6f640b7003800a016858a2ca84420078a0e863806a016800e002858a2ca844201e80ae00a80b5016c06a13a805903fc10a1ab405b01a81060028bea09f8be60038bc210380fe001810e069894200f805a04641a700282a600187ba2fa81ea0ce410f03f80060028bea043a18e002800e2f0a52a14b410f01a8106183800a07a800d03fc06a0418c4e0028bea09f800e10381b23ce80fe07b8936043869a0108a7a047967a59b967659c80d606089e63b8411f01082d1043cbc21038be60f3a0763138936163823235085de1bd844e1348b6e26989b226f8d12357847903fc06a041800a2f980fe043803200a8121043c00e06c806a0028bc210380f503fc06a04180b645b804243740b7002800e01a81b210381928a08be62f0a0761cf8d1228180b503dc45634540b31628b122f0840e2e88b8a81d8442) (ReplayFast.packedGroup 6 0x21e83be0d340cf03fa172033418b28185a285140df94f9922037414f5198009033cf72049800a51980ce0539a9a31b8da633a804215197c610681873ea8b862f3414f03f812600294660338bea5918f7233a84760b540cf049800a51980ce0109f126a68c6e5f0841a3ea8b8601840cf049800a519804203f81260b89f122fa9a9a491937a5f0964631b83d60f0806203381aa3db8a825f441431b6936504cd3523699355049c78203f83da1fc410b80e8b2a3f240ff25f80fe0428f720109f1204782d66a68cae8798251042c54e042813203f897e0109a9a32b8126094413303f897e01090b642e810a047839e5148bea6a690467cd8c6e32386265158c462dc830e513410b7c480ff3dc897e01080fe042a36a094811e049c2965ba8119047d45e3699461042c0fe25f80f21e68a9a1c189ae85740ff010897e03680fe00287268bf40ff03f804225f80da002872647e8f3a5e182965ba977d03fc04225f80fe036410734da0cd03fc0c650d40f729c8839020c90e020406b243806903ccae216040e31038275033c3d684040cb7eb8529031c72600240c329b809e2a79c8202fc9264db40b75f58da65f440af3dca2fd02ad116010923d029d1fa47f8349027c9d68a3409b104840e19f91f9025c8d2000408320689da20d84a501ac81a29c806901fdf5e16c890501ecc4234540773de8a223d5406f01b80e603a93bd01ccc6e2f3406f0c080e2039406b20d9041019c36654740230c88cfa00840635f08bce5f7405f4d680424b6405b4bd80424b2405757b8042528404f4db80424b8404b0d595d5008c2ce0d58a760a5a04e83c401b0818212689400f0839afd002c022003801a00285aa012841601d814208a8199012c0560028096008c00e00685c6008a48611c800a016840a0128146017404b0038022002805601288aa00685aa0168bea09f819e08b81ce1c280f1008c00a015804a22a800e00685be16a805a17180c6102a44e8aa8ac62b58b660138c2a0088f3a2faa30a09f8062030404b003801a16a85c6105804a11ca486002805a019802a0618145019c00e102800a017d6c6134404b002801a00385aa1058b2a10285be015a44e2b58c2a031a2aa01680560028bea0124057006800e00285aa015805e135841601d999d017c01a00385c616f805a017805611885aa102800a01a84f62c48c420e98c2a019406b11f800e136800a2ca801a003840a2638bea2f7831605182d609f8ae60bd817a3158e326dd9be26f69bea87b83fe2ee8291017c05e2e884f5017c0ae003405b00380820064057003801a16a8056075822216f840a002805a30a8b2a8f3405b003801a16a805602081d6088846216f85c6102800a2f98bea2f782f209f805a13d8c4e0d7832608f87be047405b003801a02085aa7eb81d6088800a2fa845a17181b60538415015c22a1358415006c00a01b800a003840a01a8056006805e0168bea01e827e06c85e605e9b99017c07a0b5401b01a800a064800e006805a01a805e033401b002801a01bc06a064401b0168056006806a02a888e01c860d016c00e015801a01a840a002806e1358bea01e827e01f87ee0b5817a06787ee0169b523729b9a30ea1ee17a81066fa407f2fa85a6067841501bc00e015801a01a840a0028bea01b807a0b5819e02a407b308834e0a6406f01b81e613d406f2f78bea02a827e118847e13d80a61fb834e16982f620980f5018c09e6d5886601f40577d2801b003800a2d78b120158ba60028c360d380562c4800e2d7806a102801a02f812a8a882fe026807a01d84162f085a62b98c621cb401b0028c42018800a30d834e0038b5e10284d25b1800e102800a30d834e2c48bde04c8a3e2fa827e01581a601b806a8aa801a03280b620b818616983f20f480fd033e2be105406f0028056003806a30d834e2c48b5e2f7840a134894a2e9840a86b8132033a2aa28b80ca1558509015c06a003840a00284de0158c363108ba20d380620a682d5015c00e13784da01a800a1fb85a61e184163108ba20188bea152827e01f805601b809e218938e3699385027c10a6a8406f246938901ac09e0f7800a01a806e22a800e102818a0498c4e091804e0a680d1049c00a01a800e2d783de01b840a2fa84d25b18125062c09e0f7800a003840a0a6809e002806a01b88aa003840a06e8c4e091854a01381be2fa8f3a09f869a06280427b3807e5a08d861699eb106fc06e027836231341bb02783de002806a01b800e069cb122d7840a2fa8bde7f484d20bca07631a817e8aa87661a1a30d034c00606c409f034800e16b8c220028c3601a806e22a8bea001827e02781b1034c00e17085ae0028c362d88bbe0f7806a01b88aa1028be62fa80061bb80d209f89ae2818a3e0f480f1027c09e013412705fa2a901bc06e0d3800e102800a0a68125062c69a010966e2069675049c00601b834e01a828e049804a09f9b527d281b20b98189012c00e102800a2ca844201e807206c8abe2f78049))) (q (q (ReplayFast.packedGroup 6 0x14c844105cc532068416314c852d034c6a2216a57e06b8e1615b821d00dc036084802609f888e18a81720344037058803200e802609f857e56a8bc232781e27f5803a009827e058857e327803206e95aa2f087ee89d803600782c23268661084c02609f803a05895aa8af802609f800a15d803a15a9d0e009827e002857615a803a058857e56a8bc200187ee751a276127a52a69b420b0829b9214e9b6d082c56a1549dd9014c052061c21215a853a68b4053014856a1548185014c05214e9b720c49b0d00ec88e00e4187777831271d403b009820a2cca2ca192897e00187fe0f99c8a002a18e1fb84420078c9a323817a00e8a0e14b85b22568c4a940893900ec006009820a2cca2de8b28cae3268642323864a10181c200e81cd05ec02609f81860ec862900ec02609f803a2d7817a084819e133a4a5067dbaa1549ded05ec56a14e9b721319b8100ec02609f819e08685e6009827e088803a7688212127817a6e542130849a31088c02609f809a1c981825ea972e1ac9b95086c02609f81428ad87261b742131549a91083c1428ad809a4c686b24d3420b0099f6e09f8aae2ca88aa1108fca007808e1f287ee00080fa1bd8a0d065d7aa1c99579061c3e606d862903ecaba0619e6603e853e71e8956784418706181960b740d3034860d07fdeda75f8566795413304c9cfa725856672f40e32f1803d00ac02a03840b300a80b107dc02a0a641eb00a83b5079c02a20b41e300aa075077c02a30a41d300a8595073c02a13441c700aa2b906fc02a4e041bb00a82f9064c02a93d418f00a8871051c02a8e440f700a846503cc02a36e40db00aa0e9030c02a52d40ab00a8d45011c02a40c403f00a8ae500cc40e10188c2100402b00a82222a48ade2518ae22b28a7e00c803e34d862623f819284d92e500cc222309834e001802a85c87fe1fb83ba0f9402b2b78ae22b280321898d36263a3ee1ce888e02a802a0108062474922e44e82da063402b00a911e36c90f900cc02a00f80f600c911e369911500cc03e026a18e009803209f403f051802b2038222914803e02a802a00f822274d924e010912100acdae00a803e44e806243e402b00a89ee00f880a36b907a885923672080da43e402b00f802a42e8042427403f009803e09f802a2b680f20f98262952402b011802a1ff4047202a2160888a928ca80aa01181ba010913a47481be4939ffe7d58fa603041bf74d822106ec0aa08890fa36b9d36448404702a87ae011402b00a87ae0f680aa011c0621a4402b1f383ee009827e00a911600cc0c6485402b202a21600082222a4a32a00a804600f8032026905e43a90d643c90ee0b6836624b884d06de17202641ab5e3804254b41a745a8042436419f8f08ed5066c19e15f419714e9b0e2559b79061c56a1549c762559de504cc132157857a7344133723856e729412f6c99b2a1579b1d009c006009412700da20644c40277c49a9a0098c8e04b90461fb8bea33f8132311812631241434bb809a4e841332fa80266a68c8e4118cfe311842e8ef8b8e50483366ae41272e98b5a24e80266a68c8e4118cfe077890616c812504bca36294a02d049cbea50481c210e8195045d71633d9701042de363409e5903dd12202692a5038c2ea18d861e810828208988e6038409731b8cae02540eb4bc809a4e940cf03a80f500ed5321b9952d009c03a0098196230409b223809a0338002275806286ba18e1fb873a04280c609f9a9a31b81160498da624b80a61e282da5d44127275892e029878a0b6974d045c11636980a658141170299601042c062042812636981165cd41275cc811724b85f1042c792579409b863809903fcc0a31240db3eba07a3ea9fca3e99f560d582960b382b24e5a535033e18e22380ce026800605040cf00089d629b80ce0019046036963682d873a031827e6a68bea31b8c8e03f932a0b68e5a1e28b86242896231282868d7862503fc0a64d240db4118006033809a00089d629b80c609f9a9a2fa87ee31b8c8e1cea1ae04c932a0b68e5a1e28b86242896231282868d78cfd033c09a01880064bf8da6223930102bcc6e28440a70619ee5026c09a027c612326a32e8d59fd67c49fae0aa8cc218e8109026c50e018c0fe85c80ae84d8062049804202b80fe029806201081265f8809a05d809e5fb8f525f140af0338126010809e02b409b01880ce04980fe0108116026819a036409b02686e9036c22201080fe0498062027811604b924a5f897d64df81c65f1a2d2036412f5fb8e3e4de411702780ce04980fe010a2fe3399359027c0fe1f3809d029caf65f5409f0338126018804204b9791018c0fe85c80a63698d7a049804202781767208faa2e181a65f78116018a1be1fe41a706987ce03f41a735e80ce04980fe01091fa47f93828bf40a704980fe0338d7a02981a653c82d5069c0fe04980ce35e87ce029c0428bf80a6017419b5e481d24df40cf0338126010819a4908da63dc9249066c0ce32691b1064c222) (ReplayFast.packedGroup 6 0x4fc94c201e958e0d5806e069800604281be06c410b0018efe0b18c2282d965259d81f61ce82da93180bd040c00601e958e530806e0698102001835606c82c659d829644a9b3a1ce81d1040c006530806e0698f3a59d836e59b404f0a5804d03ac00603a40ef00183ea04040bb25e85a22ab409b190871500ec0060fa8099009e3f62ab400f0109555001c7ee1da80ba00e8026003800606640bb1fb800e2ab802600190461ff8c8e8b6819a070864a078895a16c8c4631284e224e89061e080b903ad7be0189535039d2420109119035c03e0848dd502fcc22312405f01780424ba8e9e02f405f1ee805e002871e3dd80424ba80bf36c92ed02bd7d21a3809102ac1aa1c9871e55140a305780426ed409f22e88be22197ca20697b5026c09a027856a1549cb1027e54e72f409b6c89b25019c062197404b019835a0124067019949d025c11e516407755c80425f7406f59e8042533404f05d8a7a25c828a206807500dc1fe07c856e1579d95008c0364d692de41d937608192f6369937e0138f02008872601b86b64d196c605a406f0a580ae50c404f4dd8da6041937d004c012054401b01b801a00d804e01080ee039407f02a88ea0308d91007c01e068407b09d967900bc02e4df40732f18bbe0c64053010802e4bc403700d802e22392c500dd2ba01092b100bc02e0108dae4ba402f00b907635e82d606f8c9a7eb8f3a2ab80be04a801a0808b2e01e9ae500bc00e00ba3562ab803632b809a3c080264b093a203180964d88f7e4388d66717934d00de2b24bb402f85c809e0508da6027802635e92ea031936282390e2003802e2ab80268b6800e1be864201c40030009785004c37e14f856a784400f014803611f82a600384162ca80321ff80262f780067eb87ee954810a0028c420878b8e15a855200f8b360df9dde3228011014c00e0a9802601f805230d87ee04e819e028864a18f8aba2bb80d63169f9e4029faa3799f421708115035c20a6ee40a300980522ef807e0a9800e101a3c60008e3203e8c1a071405300982a600380ea1ff807e048819e11f87ba1fb800a0558c42042813a2cf80520618b3609381522bc8b7a3f68eee1b483020284053009819e1ee80d6056820a05b8aba19280521b48ef63e78b822198b36054416f2bb8b6a3168fe23f4415b00987ba1908aba2da8fda3bb863e01486d1055c07e04884063138b8e0558c8a07341170459b5d055c0260a9800e1fb800a01f87fe0488b360548c4e2e3821e2e8819e11f801300984062f780060738c560558aba2c18cfa1ee814200483ba0f9830231d87321b4415710181c5054c37e14e9b7903ac0ea6e2413b6e0828e6f8412300e807d045db6214e9b6503adbb214e9be901fc2a6105800f25f800d01cc0028ad80ea29e809a4d392fa7ff83563969fca2e1838e0a1865601c8291003c00a0038bc2009803a1ff80060f9a1721fb81fa054840e079888e0a98bd616d876a169821a04e821e313893a01f88420718122954856a0454123009a172000840e079812206581b6095955904ec4f23108011048c40e0878c4e0a0893a071884201f402f0608025003c88e05e8cea0a9802604e987a00187ee05b8d021dd81fa6d4802e007815205681563108d5a35788ca29782a22e3812200d820e003826105ec2a6009987a1ff80060f98bc210387ee00281fa056815605b81e63568d5e9548a5e621855e61d416f1fb81fa05681521dd80260a9800a04e87fe00183e6198832e0cc86520ae86f6169868a1398d1a00d820e05b817904ec29a04e857615a9d450a6db966ef855e6d042934e1809a4b8408f2ca808e06842830a09c0233e9bc50a0ccf65c3419f6dc9b9614e9bbd042c10a0a0856a154819e3409ddd042c10a1c6853e87a9e190a0c2826e5853a6dc42830a08d020a3c53a6ea42833409b8107ecbc207e427f30781f5036d1b2036422724386d5027c7ce02740e310380e107ec22600941cb83481c9059ca3a059406f07b801a010806d05bc5e637740935f08042556401b024816d004c00e004801a07e9a4107cc27e7a0400f07c800d04bc2820a3812e69b428f159856e69c42836ac9a7a1579ad909fc57a754412f15e9aa1040c27e04b856a040427f04b9cbe15d9c8d08cc23209c427701894c103cc0f21c5401b00686ce004426b55180625f9426360d983a297401b1b38019038cb52038421701094ce36c94d1081d37601892dd080cf02206936d07ec20607e9a3107cc20207c400f70b821600340bf841892e02f425720687f9037c8860958bd603741f31b39c2e07c9ba5044c1ae5e2954103dc112197402b187864e0d1802a03d8261066c532066402b00a827d053c5320534027009827d01fc53201f426714c9585098c5328b2425f14ca2dd094c5324cd41eb07a827d091c5320b2423b14c894d05fc53205f4237335827d08cc532283422b14c9705089c53289d42238e8827d087c5328b3421314c9ac1078c5327d741bb146827d06bc5327c141a3)) (q (ReplayFast.packedGroup 5 0x5c808a00b8036218800d016c16e04380c60574053090813100bdd4e15b9d4e1579d91001c00624381160109565008c022014802d008c05e84d80ea016812200880ca00a405b028814e062802a028811e27a80ea0538f720168efe04e82da02f40a3010905a4ba818a36c802901fc97a01f8c49001c006028409f001809d012c00601240970018095006c006006402f001802d008c006008418700187f5044c00604440b700180b505ec006072405b001805905bc0061a0416b00181d9059c0062a6415f001a2fd056c00606c415700183ed054c00643d414f0019075051c00648e414300183f104ec0064d141230019359047c0064dd411b0019539045c0065f3410b001951d040c00647e40f3001950103ac0064b740e7001924902ec00652740af00195d502ac0065fa404f24a804d029c62e03c406700180660034093001810e1a0a36a8bf814e147407f0dd8a1101dc00654980425e040278618faa3d396ea029881a0e18c6e009402b001802a01d80aa002407b25e807901dc006039897a01d807b308a11a05196ee09b8cda28d8b1600f81ba01f40770018aae31b810e5f98cae5f780a6003402b042800601d807a5f9a1368da97de27597ee551826a57d8356002856a41180ea86190023e982860a59f565179ffe5d0878e00a40770018116024804209a95f65f9810202ea1365fb811a0fa80765d0811e02b4077001804209a95f60d597e65fb87620b6884e01d40af0019e8624d80ad047cd861e39e6e092823e6e78182088411b001835629b80427329cd663e89365f4800e27988362a78ab63e9974293b878e3629cc1045c006024804209a937a0fb81766c9a2da042c6c60a78a1208d86420594103001809201097e603ac92600340bb001809201080ba30997d102ec00602480425f98bf21a3800d01de17201d4093001954601ee1360434067076881a019405708a8131003c07a001953648a800e03a805602e809227a81025ce82da36997c602fcc2282d81f61ce80be2428789040c00600380ba0248da63bf97c502ec00648a81be001944e54d800e03a805602e977e032809236997c634d8efe5ce87561ada4e683397b9032c0060538f7502ec00603a8056003944e54da1365f1811a85980ca5ee973a0a59e4901ec00e36c8dae002807a001804243f955e02495221c780b901ec0060038db236b804243f955e02485a23319046063400f001800e5ef406f001806e010869a01b896e085406f0018102) (ReplayFast.packedGroup 4 0x3801624a80360058092061816e000800e24a810e013809605d81ee009816a2cba2da6cc9bf60558af624e403f4118d422ab96463128c8e00f80e20268071009c0160028092061816e0038926009401784d800300080220168016002802a0448db2411804a1c9806201780ae07780d20148075012c00a411811236c8152077804a014e11e307827e01480c1012c00a411811236c8152077873a041865e008811a3da8f7202e40030168106005800a3ed802a0448db23bf8f7201280021c9865e046817a03c8cde02e4003016802a00280160448db23ed81060428076000a2d2003405f484827a040405b0168017005810e005807a242897a214890a25e83e22ab802a0158c8e017a21203f803d005c07a005890a411807d01ec08a01e8017101840e005408b00a897a2ab810e0158036008805e24d8dc23128c0a071405f25e8aae3239046024818600a810e0158c6e0648b72003830e02d811500dc97a2ab802a04380564118c8e064803605680920618c6e017403725e90362e38036071405f2dc80ce00340570398da6051405335286fe2228d9216c833d007c232007827100dc31a06e802f1be831a00b812e0528052099402f1be805600286fa0c6814a))))) (q (q (ReplayFast.packedGroup 3 0x1280062428036008810e0028092009816a2cb802a015816e060802e6e88012157856e6d39bfe0758bde0fe825a071a5260a0402f242802e731824208b9aa60fe886a79d803e30d8bde0738ffa071870100bd046350855e14e856e011802e74b9c9a2f7814a08b83fa035404708e817e699808678b824602980461a9404b00d8022005810e0028092009816a2cb800e02a818605b8a7a00a807a060804a013811624d9e72157853a7639a6678a404f24f80827ca80de35f8f4a0e0813d012c1820038a8a24f800a6fd9ba224d856e045809e01a82262218f4a35f83823c54037) (ReplayFast.packedGroup 2 0x4d8166058801e049400b26aa05e0008c9a7eb800e27f8b2625e8a0626b800a00e84160048166023806606b80fa01080f5005c2520978661003e35600040070008f768b680023dd9fae00c81be04a802201b814200687d5000c02a005810e015800e00d8022012800607a800e0008016)) (q (ReplayFast.packedGroup 1 0x3800227f8be625e8a067eb8c9a0058002326800e25e8a06002800603b80b234540070008c9a0c29fae0038be62f7897a28189fe26b8006) (ReplayFast.packedGroup 0 0x8c9a00180da0004007))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z150:=zu 3 0 [2,11,35] (by decide)
  have Z156:=zu 3 0 [1,11,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z251:=zu 5 0 [4,7,37] (by decide)
  have Z255:=zu 5 0 [4,13,21] (by decide)
  have Z256:=zu 5 0 [4,13,37] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z266:=zu 5 0 [1,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z460:=zu 9 0 [8,11,13] (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z470:=zu 9 0 [11,13,1] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z567:=zu 11 0 [10,9,3] (by decide)
  have Z568:=zu 11 0 [10,9,27] (by decide)
  have Z573:=zu 11 0 [10,3,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z604:=zu 11 1 [9,15,43] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z677:=zu 13 0 [12,9,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z820:=zu 15 1 [11,7,31] (by decide)
  have Z825:=zl 15 1 [14,13,11,7,47] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1015:=zl 19 0 [17,23,27,3,51] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1369:=zu 26 0 [27,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1483:=zu 28 0 [24,20,12] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1861:=zl 35 0 [34,33,43,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1892:=zu 36 0 [37,38,44] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1953:=zu 37 0 [36,53,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1961:=zu 37 0 [33,45,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z1997:=zu 38 0 [39,36,34] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2008:=zu 38 0 [36,34,54] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2015:=zu 38 0 [34,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2331:=zu 45 0 [44,47,37] (by decide)
  have Z2334:=zu 45 0 [44,41,37] (by decide)
  have Z2338:=zu 45 0 [44,37,13] (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3056:=zu 59 0 [58,57,27] (by decide)
  have Z3061:=zu 59 0 [58,51,27] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3071:=zu 59 0 [63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3201:=zu 61 1 [57,53,45] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3206:=zl 61 1 [60,63,57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3213:=zu 62 0 [63,60,54] (by decide)
  have Z3216:=zu 62 0 [63,58,54] (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3226:=zu 62 0 [60,54,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3290:=zl 63 0 [61,59,55,47,31] (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3323:=zb 0 3 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3385:=zb 6 2 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3390:=zb 6 5 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3393:=zb 7 1 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3413:=zb 9 1 (by decide)
  have Z3415:=zb 9 2 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3451:=zb 13 0 (by decide)
  have Z3452:=zb 13 1 (by decide)
  have Z3454:=zb 13 2 (by decide)
  have Z3458:=zb 13 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3503:=zb 18 3 (by decide)
  have Z3505:=zb 18 4 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3510:=zb 19 2 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3522:=zb 20 3 (by decide)
  have Z3524:=zb 20 4 (by decide)
  have Z3525:=zb 20 5 (by decide)
  have Z3545:=zb 23 0 (by decide)
  have Z3546:=zb 23 1 (by decide)
  have Z3547:=zb 23 2 (by decide)
  have Z3550:=zb 23 4 (by decide)
  have Z3551:=zb 23 5 (by decide)
  have Z3553:=zb 24 0 (by decide)
  have Z3555:=zb 24 1 (by decide)
  have Z3557:=zb 24 2 (by decide)
  have Z3559:=zb 24 3 (by decide)
  have Z3572:=zb 26 0 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3581:=zb 27 0 (by decide)
  have Z3582:=zb 27 1 (by decide)
  intro h16 h38 h64 h78 h87 h88 h90 h92 h94 h100 h102 h112 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u23 := (R u87 (m.sepC 22 (by decide)) 87)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s30135 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 54 5 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R u49 bk1.2.1.1.1.1 49),(zp true [11,19,62] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (R (zp true [35,47,59] [] 0 0 (by decide)) u100 100) u112 112),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨(R (R Z2812 u23 23) u56 56),(zp false [5,51,57] [] 0 0 (by decide)),(R (R Z2812 u23 23) u56 56),(R (R Z2812 u23 23) u56 56)⟩⟩,⟨⟨Z173,(R (R (zp true [13,35] [32] 0 1 (by decide)) u78 78) u100 100),Z173,Z173⟩,⟨(R Z1064 u23 23),(R (zp true [13,26,31] [] 0 0 (by decide)) u78 78),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z2047,(R (zp false [15,39] [40] 0 0 (by decide)) u16 16),Z2047,Z2047⟩,⟨(R u64 Z3070 64),(R (zp false [15,33,39] [] 0 0 (by decide)) u16 16),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z360,(R (zp true [28,35] [32] 0 1 (by decide)) u100 100),Z360,Z360⟩,⟨(R (R Z1226 u23 23) u56 56),(R (zp true [14,35,59] [] 0 0 (by decide)) u100 100),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨bk107.2.1.2.1.1,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3378,(R (zp false [20,27,51] [] 0 0 (by decide)) u92 92),Z3378,Z3378⟩⟩,⟨⟨Z565,(zp true [7,14,62] [] 0 0 (by decide)),Z565,Z565⟩,⟨Z1507,(R (zp true [21,35,62] [] 0 0 (by decide)) u100 100),Z1507,Z1507⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [5,6,29] [] 0 0 (by decide)) u94 94),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zb 28 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(m.conC 6 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z932,(R (zp true [11,28,47] [] 0 0 (by decide)) u112 112),Z932,Z932⟩,⟨bk107.1.1.2.2.2.2,(zp false [3,9] [40] 1 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R u120 Z2878 120),(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zp true [14,38] [32] 0 1 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1099,(R (R (zp true [13,31,47] [] 0 0 (by decide)) u78 78) u112 112),Z1099,Z1099⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [18,23] [40] 1 0 (by decide)) u88 88),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R u126 bk109.2.2.1.2.2.2 126),(R (zp false [17,23,24] [] 0 0 (by decide)) u88 88),(R u126 bk109.2.2.1.2.2.2 126),(R u126 bk109.2.2.1.2.2.2 126)⟩⟩,⟨⟨Z390,(zp true [31,59] [16] 1 0 (by decide)),Z390,Z390⟩,⟨(R u90 Z1342 90),(R (zp true [19,21,47] [] 0 0 (by decide)) u112 112),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [3,6,23] [] 0 0 (by decide)) u88 88),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3439,(R (R (zp false [23,27,51] [] 0 0 (by decide)) u88 88) u92 92),Z3439,Z3439⟩⟩,⟨⟨(R Z614 u92 92),(zp true [7,26,28] [] 0 0 (by decide)),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1575,(zp true [26,31,59] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 35 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zp true [7,38] [32] 0 1 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z990,(zp true [11,41,62] [] 0 0 (by decide)),Z990,Z990⟩,⟨Z1890,(zp false [5,20] [46] 0 1 (by decide)),Z1890,Z1890⟩,⟨(R u126 Z2973 126),(R (zp false [9,23,39] [] 0 0 (by decide)) u88 88),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R u38 Z267 38),(zp true [19,59] [32] 0 1 (by decide)),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1115,(R (zp true [13,59,62] [] 0 0 (by decide)) u78 78),Z1115,Z1115⟩,⟨bk43.2.1.1.1.1,(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨(R u64 Z3216 64),(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z455,(zp true [41,62] [16] 1 0 (by decide)),Z455,Z455⟩,⟨Z1385,(zp true [19,31,62] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3496,(R (zp false [23,39,53] [] 0 0 (by decide)) u88 88),Z3496,Z3496⟩⟩,⟨⟨Z677,(R (zp true [7,35,41] [] 0 0 (by decide)) u100 100),Z677,Z677⟩,⟨(R u87 Z1606 87),(zp true [28,31,38] [] 0 0 (by decide)),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R Z2653 u56 56),(zp false [5,20,51] [] 0 0 (by decide)),(R Z2653 u56 56),(R Z2653 u56 56)⟩,(zb 42 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zp true [11,41] [32] 0 1 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1006,(R (zp true [13,19,31] [] 0 0 (by decide)) u78 78),Z1006,Z1006⟩,⟨(R u38 Z1969 38),(zp false [9,18] [40] 1 0 (by decide)),(R u38 Z1969 38),(R u38 Z1969 38)⟩,⟨bk107.2.2.2.2.1.1,(R (R (zp false [15,23,30] [] 0 0 (by decide)) u16 16) u88 88),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨Z330,(zp true [21,59] [32] 0 1 (by decide)),Z330,Z330⟩,⟨(R u87 Z1192 87),(R (zp true [14,26,35] [] 0 0 (by decide)) u100 100),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨bk107.1.2.1.2.2.2,(zp false [24,51] [40] 1 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3320,(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),Z3320,Z3320⟩⟩,⟨⟨(R Z507 u78 78),(R (zp true [7,11,47] [] 0 0 (by decide)) u112 112),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1432,(zp true [21,26,59] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨(R u49 Z2505 49),(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3547,(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),Z3547,Z3547⟩⟩,⟨⟨Z772,(R (zp true [11,13,38] [] 0 0 (by decide)) u78 78),Z772,Z772⟩,⟨Z1627,(R (zp true [31,35,59] [] 0 0 (by decide)) u100 100),Z1627,Z1627⟩,⟨bk113.2.2.1.1.1,(R (zp false [5,27,30] [] 0 0 (by decide)) u92 92),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,(zb 48 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 57 2 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [11,21,35] [] 0 0 (by decide)) u100 100),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [38,41,59] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨(R u120 Z2818 120),(R (zp false [6,17,23] [] 0 0 (by decide)) u88 88),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z181,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),Z181,Z181⟩,⟨(R u87 Z1070 87),(R (R (zp true [13,26,47] [] 0 0 (by decide)) u78 78) u112 112),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u38 Z2051 38),(zp false [17,20] [46] 0 1 (by decide)),(R u38 Z2051 38),(R u38 Z2051 38)⟩,⟨(R Z3099 u128 128),(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z369,(R (zp true [28,47] [16] 1 0 (by decide)) u112 112),Z369,Z369⟩,⟨(R Z1276 u26 26),(zp true [14,38,59] [] 0 0 (by decide)),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨bk45.1.2.2.1.2.2,(zp false [30,54] [40] 1 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3390,(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),Z3390,Z3390⟩⟩,⟨⟨Z579,(R (zp true [7,19,35] [] 0 0 (by decide)) u100 100),Z579,Z579⟩,⟨(R Z1516 u94 94),(R (zp true [21,41,47] [] 0 0 (by decide)) u112 112),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨bk113.1.2.2.1.1,(R (zp false [5,9,23] [] 0 0 (by decide)) u88 88),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 29 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 63 5 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨(R Z959 u23 23),(zp true [11,31,38] [] 0 0 (by decide)),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1840,(zp false [3,20] [40] 1 0 (by decide)),Z1840,Z1840⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),(zp false [6,33,39] [] 0 0 (by decide)),(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zp true [14,59] [32] 0 1 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1103,(R (R (zp true [13,35,41] [] 0 0 (by decide)) u78 78) u100 100),Z1103,Z1103⟩,⟨Z2155,(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),Z2155,Z2155⟩,⟨bk109.2.2.1.2.2.1,(R (zp false [17,23,39] [] 0 0 (by decide)) u88 88),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨(R Z400 u88 88),(R (zp true [35,38] [32] 0 1 (by decide)) u100 100),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R (R (R u90 Z1355 90) u92 92) u94 94),(zp true [19,26,31] [] 0 0 (by decide)),(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R (R u90 Z1355 90) u92 92) u94 94)⟩,⟨bk109.1.2.1.2.1,(zp false [3,9,39] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3458,(R (R (zp false [23,29,33] [] 0 0 (by decide)) u88 88) u94 94),Z3458,Z3458⟩⟩,⟨⟨Z618,(zp true [7,26,59] [] 0 0 (by decide)),Z618,Z618⟩,⟨Z1582,(R (zp true [26,35,62] [] 0 0 (by decide)) u100 100),Z1582,Z1582⟩,⟨bk113.2.1.2.1.2.2,(zp false [5,17,39] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 37 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(R (zp true [7,47] [32] 0 1 (by decide)) u112 112),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z994,(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),Z994,Z994⟩,⟨(R Z1939 u102 102),(R (zp false [5,29] [40] 1 0 (by decide)) u94 94),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u126 Z2983 126),(R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u92 92),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R Z294 u78 78),(zp true [21,26] [32] 0 1 (by decide)),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1140,(R (zp true [14,19,35] [] 0 0 (by decide)) u100 100),Z1140,Z1140⟩,⟨bk43.1.2.1.2.2.1,(zp false [20,53] [40] 1 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨(R Z3258 u128 128),(zp false [17,33,53] [] 0 0 (by decide)),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z470,(R (zp true [47,59] [32] 0 0 (by decide)) u112 112),Z470,Z470⟩,⟨(R Z1408 u92 92),(R (zp true [19,35,62] [] 0 0 (by decide)) u100 100),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [3,20,23] [] 0 0 (by decide)) u88 88),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3503,(R (zp false [24,27,39] [] 0 0 (by decide)) u92 92),Z3503,Z3503⟩⟩,⟨⟨(R Z694 u16 16),(zp true [7,38,41] [] 0 0 (by decide)),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1610,(zp true [28,31,62] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨Z2663,(R (zp false [5,23,24] [] 0 0 (by decide)) u88 88),Z2663,Z2663⟩,(zb 44 0 (by decide))⟩⟩,⟨⟨⟨Z139,(zp true [11,62] [32] 0 1 (by decide)),Z139,Z139⟩,⟨Z1015,(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),Z1015,Z1015⟩,⟨Z2008,(R (zp false [9,27] [40] 1 0 (by decide)) u92 92),Z2008,Z2008⟩,⟨bk107.2.2.2.1.1,(R (R (zp false [15,23,53] [] 0 0 (by decide)) u16 16) u88 88),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨Z335,(zp true [26,31] [32] 0 1 (by decide)),Z335,Z335⟩,⟨(R (R u87 Z1196 87) u88 88),(zp true [14,26,62] [] 0 0 (by decide)),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2242,(R (R (zp false [27,29] [46] 0 1 (by decide)) u92 92) u94 94),Z2242,Z2242⟩,⟨Z3324,(R (zp false [18,29,57] [] 0 0 (by decide)) u94 94),Z3324,Z3324⟩⟩,⟨⟨bk43.1.1.1.1.2.1,(R (zp true [7,13,21] [] 0 0 (by decide)) u78 78),bk43.1.1.1.1.2.1,bk43.1.1.1.1.2.1⟩,⟨(R Z1439 u26 26),(zp true [21,28,59] [] 0 0 (by decide)),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨bk113.1.1.2.2.1,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3555,(R (zp false [29,33,57] [] 0 0 (by decide)) u94 94),Z3555,Z3555⟩⟩,⟨⟨Z776,(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),Z776,Z776⟩,⟨(R u64 Z1634 64),(zp true [31,38,59] [] 0 0 (by decide)),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨Z2731,(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),Z2731,Z2731⟩,(zb 51 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 59 1 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z906,(zp true [11,21,62] [] 0 0 (by decide)),Z906,Z906⟩,⟨(R (R Z1778 u100 100) u102 102),(zp true [38,59,62] [] 0 0 (by decide)),(R (R Z1778 u100 100) u102 102),(R (R Z1778 u100 100) u102 102)⟩,⟨(R u120 (R u87 Z2822 87) 120),(R (zp false [6,20,23] [] 0 0 (by decide)) u88 88),(R u120 (R u87 Z2822 87) 120),(R u120 (R u87 Z2822 87) 120)⟩⟩,⟨⟨(R Z190 u100 100),(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1077,(R (R (zp true [13,28,35] [] 0 0 (by decide)) u78 78) u100 100),Z1077,Z1077⟩,⟨Z2058,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),Z2058,Z2058⟩,⟨(R (R Z3103 u92 92) u128 128),(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R Z378 u16 16),(zp true [28,62] [16] 1 0 (by decide)),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u90 Z1283 90),(R (zp true [14,47,59] [] 0 0 (by decide)) u112 112),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨bk45.1.2.1.2.1,(zp false [39,57] [40] 1 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3412,(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),Z3412,Z3412⟩⟩,⟨⟨(R Z590 u16 16),(zp true [7,19,62] [] 0 0 (by decide)),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1522,(R (zp true [21,47,62] [] 0 0 (by decide)) u112 112),Z1522,Z1522⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 31 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zp true [7,14] [32] 0 1 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨(R u87 Z969 87),(zp true [11,31,62] [] 0 0 (by decide)),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1850,(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),Z1850,Z1850⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z247,(zp true [19,21] [32] 0 1 (by decide)),Z247,Z247⟩,⟨Z1107,(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),Z1107,Z1107⟩,⟨Z2178,(zp false [18,53] [40] 1 0 (by decide)),Z2178,Z2178⟩,⟨(R (R u126 Z3205 126) u128 128),(R (zp false [17,23,57] [] 0 0 (by decide)) u88 88),(R (R u126 Z3205 126) u128 128),(R (R u126 Z3205 126) u128 128)⟩⟩,⟨⟨(R Z404 u88 88),(R (zp true [35,62] [32] 0 1 (by decide)) u100 100),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R (R (R u90 Z1359 90) u92 92) u94 94),(zp true [19,26,59] [] 0 0 (by decide)),(R (R (R u90 Z1359 90) u92 92) u94 94),(R (R (R u90 Z1359 90) u92 92) u94 94)⟩,⟨Z2329,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),Z2329,Z2329⟩,⟨Z3464,(R (R (zp false [23,29,54] [] 0 0 (by decide)) u88 88) u94 94),Z3464,Z3464⟩⟩,⟨⟨bk45.1.1.1.2.2.2,(R (zp true [7,28,47] [] 0 0 (by decide)) u112 112),bk45.1.1.1.2.2.2,bk45.1.1.1.2.2.2⟩,⟨Z1591,(zp true [26,38,62] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [5,18,23] [] 0 0 (by decide)) u88 88),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(zb 38 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zp true [11,14] [32] 0 1 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z998,(R (R (zp true [13,14,35] [] 0 0 (by decide)) u78 78) u100 100),Z998,Z998⟩,⟨(R u38 Z1956 38),(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),(R u38 Z1956 38),(R u38 Z1956 38)⟩,⟨(R u90 Z2988 90),(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(zp true [21,31] [32] 0 1 (by decide)),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R (R Z1147 u88 88) u94 94),(zp true [14,21,26] [] 0 0 (by decide)),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨bk107.1.2.2.2.2.2,(R (R (zp false [23,27] [40] 1 0 (by decide)) u88 88) u92 92),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z3263,(R (zp false [18,23,24] [] 0 0 (by decide)) u88 88),Z3263,Z3263⟩⟩,⟨⟨(R Z483 u26 26),(R (zp true [47,62] [32] 0 0 (by decide)) u112 112),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1418,(R (zp true [19,47,59] [] 0 0 (by decide)) u112 112),Z1418,Z1418⟩,⟨bk49.1.1.1.1.2.2,(R (R (zp false [3,23,29] [] 0 0 (by decide)) u88 88) u94 94),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3517,(R (R (zp false [27,29,51] [] 0 0 (by decide)) u92 92) u94 94),Z3517,Z3517⟩⟩,⟨⟨Z724,(R (zp true [7,47,59] [] 0 0 (by decide)) u112 112),Z724,Z724⟩,⟨Z1614,(zp true [28,41,59] [] 0 0 (by decide)),Z1614,Z1614⟩,⟨(R u120 Z2672 120),(R (zp false [5,23,33] [] 0 0 (by decide)) u88 88),(R u120 Z2672 120),(R u120 Z2672 120)⟩,(m.conC 4 (by decide))⟩⟩,⟨⟨⟨Z158,(R (zp true [13,21] [16] 1 0 (by decide)) u78 78),Z158,Z158⟩,⟨Z1031,(R (zp true [13,21,31] [] 0 0 (by decide)) u78 78),Z1031,Z1031⟩,⟨Z2018,(zp false [9,39] [40] 1 0 (by decide)),Z2018,Z2018⟩,⟨bk107.2.2.1.2.2.1,(R (R (zp false [15,27,39] [] 0 0 (by decide)) u16 16) u92 92),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R u87 Z343 87),(R (zp true [26,47] [16] 1 0 (by decide)) u112 112),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1212,(R (zp true [14,28,47] [] 0 0 (by decide)) u112 112),Z1212,Z1212⟩,⟨bk43.2.1.2.1.1,(R (zp false [27,51] [40] 1 0 (by decide)) u92 92),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3328,(R (R (zp false [20,23,29] [] 0 0 (by decide)) u88 88) u94 94),Z3328,Z3328⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (R (zp true [7,13,35] [] 0 0 (by decide)) u78 78) u100 100),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1471,(zp true [21,31,41] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨bk113.1.1.1.1.1,(zp false [3,30,39] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨Z3575,(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),Z3575,Z3575⟩⟩,⟨⟨Z820,(zp true [11,14,62] [] 0 0 (by decide)),Z820,Z820⟩,⟨(R u64 Z1643 64),(zp true [31,41,62] [] 0 0 (by decide)),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u126 Z2769 126),(R (zp false [5,29,51] [] 0 0 (by decide)) u94 94),(R u126 Z2769 126),(R u126 Z2769 126)⟩,(zb 51 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(m.conC 0 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R u90 Z923 90),(zp true [11,26,62] [] 0 0 (by decide)),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1784,(R (zp true [47,59,62] [] 0 0 (by decide)) u112 112),Z1784,Z1784⟩,⟨(R u87 Z2833 87),(R (R (zp false [6,27,29] [] 0 0 (by decide)) u92 92) u94 94),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z194,(zp true [14,26] [32] 0 1 (by decide)),Z194,Z194⟩,⟨Z1095,(R (zp true [13,28,62] [] 0 0 (by decide)) u78 78),Z1095,Z1095⟩,⟨Z2067,(zp false [17,51] [40] 1 0 (by decide)),Z2067,Z2067⟩,⟨bk45.2.2.2.2.1.2,(zp false [17,20,39] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨Z383,(zp true [31,38] [32] 0 1 (by decide)),Z383,Z383⟩,⟨(R u90 Z1290 90),(zp true [19,21,28] [] 0 0 (by decide)),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [3,5,23] [] 0 0 (by decide)) u88 88),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3418,(R (R (zp false [23,24,29] [] 0 0 (by decide)) u88 88) u94 94),Z3418,Z3418⟩⟩,⟨⟨Z604,(zp true [7,21,41] [] 0 0 (by decide)),Z604,Z604⟩,⟨(R (R Z1541 u26 26) u62 62),(zp true [26,28,59] [] 0 0 (by decide)),(R (R Z1541 u26 26) u62 62),(R (R Z1541 u26 26) u62 62)⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 33 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zp true [7,28] [32] 0 1 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R u87 Z980 87),(R (zp true [11,38,47] [] 0 0 (by decide)) u112 112),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1859,(zp false [3,54] [40] 1 0 (by decide)),Z1859,Z1859⟩,⟨Z2949,(R (zp false [9,18,29] [] 0 0 (by decide)) u94 94),Z2949,Z2949⟩⟩,⟨⟨Z261,(R (zp true [19,35] [32] 0 1 (by decide)) u100 100),Z261,Z261⟩,⟨Z1111,(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),Z1111,Z1111⟩,⟨Z2205,(R (zp false [20,23] [46] 0 1 (by decide)) u88 88),Z2205,Z2205⟩,⟨(R u126 (R Z3209 u94 94) 126),(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),(R u126 (R Z3209 u94 94) 126),(R u126 (R Z3209 u94 94) 126)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [38,62] [32] 0 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1365,(zp true [19,31,38] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨(R u45 (R u38 Z2334 38) 45),(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,⟨Z3489,(R (zp false [23,33,39] [] 0 0 (by decide)) u88 88),Z3489,Z3489⟩⟩,⟨⟨bk109.1.1.1.1.1,(zp true [7,31,41] [] 0 0 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1602,(R (zp true [26,47,59] [] 0 0 (by decide)) u112 112),Z1602,Z1602⟩,⟨Z2628,(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),Z2628,Z2628⟩,(zb 41 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zp true [11,28] [32] 0 1 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨Z1002,(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),Z1002,Z1002⟩,⟨(R u38 Z1964 38),(R (zp false [6,27] [40] 1 0 (by decide)) u92 92),(R u38 Z1964 38),(R u38 Z1964 38)⟩,⟨Z2999,(R (R (zp false [15,20,23] [] 0 0 (by decide)) u16 16) u88 88),Z2999,Z2999⟩⟩,⟨⟨Z318,(zp true [21,41] [32] 0 1 (by decide)),Z318,Z318⟩,⟨(R u87 Z1188 87),(R (zp true [14,21,47] [] 0 0 (by decide)) u112 112),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [24,27] [40] 1 0 (by decide)) u92 92),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R u64 Z3283 64),(R (zp false [18,24,29] [] 0 0 (by decide)) u94 94),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨(R u90 Z495 90),(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1422,(zp true [21,26,31] [] 0 0 (by decide)),Z1422,Z1422⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [3,23,53] [] 0 0 (by decide)) u88 88),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3524,(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),Z3524,Z3524⟩⟩,⟨⟨(R Z749 u16 16),(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u87 Z1618 87),(zp true [28,59,62] [] 0 0 (by decide)),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [5,23,54] [] 0 0 (by decide)) u88 88),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,(zb 47 3 (by decide))⟩⟩,⟨⟨⟨Z162,(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),Z162,Z162⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R (zp true [13,21,47] [] 0 0 (by decide)) u78 78) u112 112),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2032,(zp false [9,57] [40] 1 0 (by decide)),Z2032,Z2032⟩,⟨Z3061,(R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u94 94),Z3061,Z3061⟩⟩,⟨⟨Z354,(zp true [26,62] [16] 1 0 (by decide)),Z354,Z354⟩,⟨(R Z1222 u23 23),(zp true [14,31,41] [] 0 0 (by decide)),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [29,30] [40] 1 0 (by decide)) u94 94),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3357,(R (zp false [20,23,53] [] 0 0 (by decide)) u88 88),Z3357,Z3357⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1490,(R (zp true [21,35,38] [] 0 0 (by decide)) u100 100),Z1490,Z1490⟩,⟨bk49.1.2.1.2.2.1,(zp false [3,39,54] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 27 4 (by decide))⟩,⟨⟨(R (R Z829 u78 78) u112 112),(zp true [11,19,31] [] 0 0 (by decide)),(R (R Z829 u78 78) u112 112),(R (R Z829 u78 78) u112 112)⟩,⟨(R (R (R Z1674 u92 92) u94 94) u128 128),(R (zp true [35,38,62] [] 0 0 (by decide)) u100 100),(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128)⟩,⟨Z2787,(zp false [5,30,39] [] 0 0 (by decide)),Z2787,Z2787⟩,(zb 53 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(m.conC 9 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [11,21,26] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(R (R (zp true [35,47,62] [] 0 0 (by decide)) u100 100) u112 112),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨(R u120 Z2815 120),(R (R (zp false [6,15,29] [] 0 0 (by decide)) u16 16) u94 94),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z175,(R (zp true [13,38] [16] 0 0 (by decide)) u78 78),Z175,Z175⟩,⟨(R Z1065 u23 23),(R (R (zp true [13,26,35] [] 0 0 (by decide)) u78 78) u100 100),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2048,(R (zp false [15,54] [40] 1 0 (by decide)) u16 16),Z2048,Z2048⟩,⟨(R u64 Z3071 64),(R (zp false [15,39,51] [] 0 0 (by decide)) u16 16),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z363,(zp true [28,38] [32] 0 1 (by decide)),Z363,Z363⟩,⟨(R Z1227 u56 56),(R (zp true [14,35,62] [] 0 0 (by decide)) u100 100),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨bk107.2.2.1.1.1,(R (zp false [29,54] [40] 1 0 (by decide)) u94 94),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨Z3382,(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),Z3382,Z3382⟩⟩,⟨⟨Z567,(zp true [7,19,21] [] 0 0 (by decide)),Z567,Z567⟩,⟨(R Z1513 u94 94),(zp true [21,38,41] [] 0 0 (by decide)),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨bk49.1.2.2.2.2.2,(zp false [5,6,39] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 29 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 62 4 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z936,(zp true [11,28,59] [] 0 0 (by decide)),Z936,Z936⟩,⟨bk107.1.1.2.2.2.1,(R (zp false [3,15] [40] 1 0 (by decide)) u16 16),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zp true [14,41] [32] 0 1 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1100,(R (zp true [13,31,59] [] 0 0 (by decide)) u78 78),Z1100,Z1100⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [18,24] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk109.2.2.2.2.2.2,(R (R (zp false [17,23,27] [] 0 0 (by decide)) u88 88) u92 92),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨Z392,(zp true [31,59] [32] 0 1 (by decide)),Z392,Z392⟩,⟨(R u90 Z1343 90),(zp true [19,21,59] [] 0 0 (by decide)),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [3,6,27] [] 0 0 (by decide)) u92 92),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3451,(R (R (zp false [23,27,53] [] 0 0 (by decide)) u88 88) u92 92),Z3451,Z3451⟩⟩,⟨⟨(R Z615 u92 92),(zp true [7,26,31] [] 0 0 (by decide)),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1576,(R (zp true [26,35,41] [] 0 0 (by decide)) u100 100),Z1576,Z1576⟩,⟨bk49.2.1.1.1.2.2,(R (zp false [5,17,29] [] 0 0 (by decide)) u94 94),bk49.2.1.1.1.2.2,bk49.2.1.1.1.2.2⟩,(zb 35 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zp true [7,41] [16] 1 0 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z991,(R (zp true [11,47,59] [] 0 0 (by decide)) u112 112),Z991,Z991⟩,⟨(R u45 (R u38 Z1892 38) 45),(R (zp false [5,23] [40] 1 0 (by decide)) u88 88),(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,⟨(R u90 Z2976 90),(R (R (zp false [9,27,29] [] 0 0 (by decide)) u92 92) u94 94),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z268,(zp true [19,62] [16] 1 0 (by decide)),Z268,Z268⟩,⟨Z1127,(zp true [14,19,21] [] 0 0 (by decide)),Z1127,Z1127⟩,⟨bk43.1.2.2.2.1.1,(zp false [20,30] [40] 1 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨(R u64 Z3220 64),(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z459,(zp true [41,62] [32] 0 1 (by decide)),Z459,Z459⟩,⟨Z1397,(R (zp true [19,35,38] [] 0 0 (by decide)) u100 100),Z1397,Z1397⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3498,(R (zp false [23,39,54] [] 0 0 (by decide)) u88 88),Z3498,Z3498⟩⟩,⟨⟨Z688,(R (R (zp true [7,35,47] [] 0 0 (by decide)) u100 100) u112 112),Z688,Z688⟩,⟨(R u87 Z1607 87),(zp true [28,31,41] [] 0 0 (by decide)),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R Z2654 u56 56),(zp false [5,20,53] [] 0 0 (by decide)),(R Z2654 u56 56),(R Z2654 u56 56)⟩,(zb 42 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(R (zp true [11,47] [16] 1 0 (by decide)) u112 112),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1007,(R (R (zp true [13,19,35] [] 0 0 (by decide)) u78 78) u100 100),Z1007,Z1007⟩,⟨Z1996,(zp false [9,20] [40] 1 0 (by decide)),Z1996,Z1996⟩,⟨bk107.2.2.2.2.1.2,(R (R (zp false [15,23,33] [] 0 0 (by decide)) u16 16) u88 88),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨Z331,(zp true [21,62] [16] 1 0 (by decide)),Z331,Z331⟩,⟨(R u87 Z1193 87),(zp true [14,26,41] [] 0 0 (by decide)),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨bk107.1.2.1.2.2.1,(zp false [24,53] [40] 1 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3321,(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),Z3321,Z3321⟩⟩,⟨⟨Z512,(zp true [7,11,62] [] 0 0 (by decide)),Z512,Z512⟩,⟨Z1433,(zp true [21,26,62] [] 0 0 (by decide)),Z1433,Z1433⟩,⟨bk113.1.1.1.2.1,(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3550,(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),Z3550,Z3550⟩⟩,⟨⟨Z773,(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),Z773,Z773⟩,⟨(R u64 Z1629 64),(R (zp true [31,35,62] [] 0 0 (by decide)) u100 100),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [5,27,51] [] 0 0 (by decide)) u92 92),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,(zb 48 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 57 3 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z883,(zp true [11,21,41] [] 0 0 (by decide)),Z883,Z883⟩,⟨Z1731,(zp true [38,41,62] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨(R u120 Z2819 120),(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z184,(R (R (zp true [13,47] [32] 0 1 (by decide)) u78 78) u112 112),Z184,Z184⟩,⟨(R u87 Z1071 87),(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u38 Z2053 38),(R (zp false [17,23] [46] 0 1 (by decide)) u88 88),(R u38 Z2053 38),(R u38 Z2053 38)⟩,⟨(R (R Z3100 u92 92) u128 128),(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z372,(R (zp true [28,47] [32] 0 1 (by decide)) u112 112),Z372,Z372⟩,⟨(R Z1278 u26 26),(R (zp true [14,41,47] [] 0 0 (by decide)) u112 112),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨bk45.1.2.2.1.1,(zp false [30,57] [40] 1 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3392,(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),Z3392,Z3392⟩⟩,⟨⟨(R Z586 u16 16),(zp true [7,19,41] [] 0 0 (by decide)),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1517 u94 94),(zp true [21,41,59] [] 0 0 (by decide)),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [5,9,29] [] 0 0 (by decide)) u94 94),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zp true [7,11] [32] 0 1 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z960,(zp true [11,31,41] [] 0 0 (by decide)),Z960,Z960⟩,⟨Z1841,(R (zp false [3,23] [40] 1 0 (by decide)) u88 88),Z1841,Z1841⟩,⟨Z2893,(R (R (zp false [9,15,29] [] 0 0 (by decide)) u16 16) u94 94),Z2893,Z2893⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zp true [14,62] [16] 1 0 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1104,(R (R (R (zp true [13,35,47] [] 0 0 (by decide)) u78 78) u100 100) u112 112),Z1104,Z1104⟩,⟨Z2175,(zp false [18,30] [40] 1 0 (by decide)),Z2175,Z2175⟩,⟨bk109.2.2.1.2.1,(R (zp false [17,23,51] [] 0 0 (by decide)) u88 88),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨Z401,(R (zp true [35,41] [32] 0 1 (by decide)) u100 100),Z401,Z401⟩,⟨(R (R (R u90 Z1356 90) u92 92) u94 94),(R (zp true [19,26,35] [] 0 0 (by decide)) u100 100),(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R (R u90 Z1356 90) u92 92) u94 94)⟩,⟨bk109.1.2.1.1.2,(R (R (zp false [3,15,23] [] 0 0 (by decide)) u16 16) u88 88),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3460,(R (R (zp false [23,29,39] [] 0 0 (by decide)) u88 88) u94 94),Z3460,Z3460⟩⟩,⟨⟨bk45.1.1.1.1.1,(zp true [7,26,62] [] 0 0 (by decide)),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1584,(zp true [26,38,41] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk113.2.1.2.2.1,(zp false [5,17,51] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zb 37 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zp true [7,59] [32] 0 1 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z995,(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),Z995,Z995⟩,⟨(R u38 Z1950 38),(R (zp false [5,29] [46] 0 0 (by decide)) u94 94),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u126 Z2984 126),(R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u94 94),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(zp true [21,31] [16] 0 0 (by decide)),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R (R Z1142 u88 88) u94 94),(R (zp true [14,19,47] [] 0 0 (by decide)) u112 112),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨bk43.2.1.1.2.1.2,(zp false [20,54] [40] 1 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨(R Z3260 u128 128),(zp false [17,39,53] [] 0 0 (by decide)),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z472,(R (zp true [47,59] [32] 0 1 (by decide)) u112 112),Z472,Z472⟩,⟨(R Z1409 u92 92),(R (zp true [19,38,47] [] 0 0 (by decide)) u112 112),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3505,(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),Z3505,Z3505⟩⟩,⟨⟨(R Z695 u16 16),(R (zp true [7,41,47] [] 0 0 (by decide)) u112 112),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1611,(R (R (zp true [28,35,47] [] 0 0 (by decide)) u100 100) u112 112),Z1611,Z1611⟩,⟨(R u120 Z2665 120),(R (R (zp false [5,23,27] [] 0 0 (by decide)) u88 88) u92 92),(R u120 Z2665 120),(R u120 Z2665 120)⟩,(zb 44 1 (by decide))⟩⟩,⟨⟨⟨Z141,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),Z141,Z141⟩,⟨Z1018,(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),Z1018,Z1018⟩,⟨Z2012,(R (zp false [9,29] [40] 1 0 (by decide)) u94 94),Z2012,Z2012⟩,⟨bk107.2.2.1.2.2.2,(R (R (zp false [15,23,54] [] 0 0 (by decide)) u16 16) u88 88),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R u87 Z336 87),(R (zp true [26,35] [32] 0 1 (by decide)) u100 100),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R (R u87 Z1197 87) u88 88),(zp true [14,28,31] [] 0 0 (by decide)),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [27,30] [40] 1 0 (by decide)) u92 92),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3325,(zp false [18,33,39] [] 0 0 (by decide)),Z3325,Z3325⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1466,(zp true [21,28,62] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3557,(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),Z3557,Z3557⟩⟩,⟨⟨Z808,(zp true [11,14,21] [] 0 0 (by decide)),Z808,Z808⟩,⟨Z1636,(zp true [31,38,62] [] 0 0 (by decide)),Z1636,Z1636⟩,⟨Z2734,(R (zp false [5,29,30] [] 0 0 (by decide)) u94 94),Z2734,Z2734⟩,(zb 51 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 59 2 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R Z907 u26 26),(R (zp true [11,26,35] [] 0 0 (by decide)) u100 100),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R (R Z1779 u100 100) u102 102),(R (zp true [41,47,59] [] 0 0 (by decide)) u112 112),(R (R Z1779 u100 100) u102 102),(R (R Z1779 u100 100) u102 102)⟩,⟨(R u120 (R u87 Z2823 87) 120),(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),(R u120 (R u87 Z2823 87) 120),(R u120 (R u87 Z2823 87) 120)⟩⟩,⟨⟨(R Z191 u100 100),(zp true [14,21] [16] 1 0 (by decide)),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u87 Z1082 87),(R (zp true [13,28,38] [] 0 0 (by decide)) u78 78),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u38 Z2060 38),(zp false [17,30] [40] 1 0 (by decide)),(R u38 Z2060 38),(R u38 Z2060 38)⟩,⟨(R (R Z3104 u92 92) u128 128),(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R Z379 u16 16),(zp true [28,62] [32] 0 1 (by decide)),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u90 Z1284 90),(R (zp true [14,47,62] [] 0 0 (by decide)) u112 112),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨bk45.2.1.1.2.2.2,(zp false [3,5,6] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3413,(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),Z3413,Z3413⟩⟩,⟨⟨(R Z591 u16 16),(zp true [7,21,26] [] 0 0 (by decide)),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1527,(zp true [21,59,62] [] 0 0 (by decide)),Z1527,Z1527⟩,⟨bk113.1.2.2.2.1,(R (R (zp false [5,15,23] [] 0 0 (by decide)) u16 16) u88 88),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 31 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zp true [7,21] [16] 1 0 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z970,(R (zp true [11,35,41] [] 0 0 (by decide)) u100 100),Z970,Z970⟩,⟨Z1853,(zp false [3,30] [40] 1 0 (by decide)),Z1853,Z1853⟩,⟨bk113.2.2.2.2.1.2,(zp false [9,17,20] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R u38 Z251 38),(zp true [19,26] [32] 0 1 (by decide)),(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1108,(R (R (zp true [13,38,47] [] 0 0 (by decide)) u78 78) u112 112),Z1108,Z1108⟩,⟨Z2202,(zp false [18,54] [40] 1 0 (by decide)),Z2202,Z2202⟩,⟨(R (R u126 (R Z3206 u94 94) 126) u128 128),(R (R (zp false [17,27,29] [] 0 0 (by decide)) u92 92) u94 94),(R (R u126 (R Z3206 u94 94) 126) u128 128),(R (R u126 (R Z3206 u94 94) 126) u128 128)⟩⟩,⟨⟨(R Z405 u88 88),(zp true [38,41] [32] 0 1 (by decide)),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1360,(R (zp true [19,28,47] [] 0 0 (by decide)) u112 112),Z1360,Z1360⟩,⟨bk45.2.2.1.1.2.1,(zp false [3,17,18] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3465,(R (R (zp false [23,29,57] [] 0 0 (by decide)) u88 88) u94 94),Z3465,Z3465⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [7,28,59] [] 0 0 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1599,(R (zp true [26,41,47] [] 0 0 (by decide)) u112 112),Z1599,Z1599⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [5,18,29] [] 0 0 (by decide)) u94 94),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zb 38 3 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zp true [11,21] [16] 1 0 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z999,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),Z999,Z999⟩,⟨(R u38 Z1959 38),(zp false [6,17] [40] 1 0 (by decide)),(R u38 Z1959 38),(R u38 Z1959 38)⟩,⟨(R u126 Z2989 126),(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),(R (zp true [21,35] [16] 1 0 (by decide)) u100 100),(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨(R u87 Z1185 87),(zp true [14,21,31] [] 0 0 (by decide)),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨bk107.1.2.2.2.1.2,(R (R (zp false [23,27] [46] 0 1 (by decide)) u88 88) u92 92),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨(R u64 Z3270 64),(R (R (zp false [18,23,27] [] 0 0 (by decide)) u88 88) u92 92),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R Z485 u26 26),(R (zp true [47,62] [32] 0 1 (by decide)) u112 112),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1419,(R (zp true [19,47,62] [] 0 0 (by decide)) u112 112),Z1419,Z1419⟩,⟨bk49.1.1.1.2.1,(R (zp false [3,23,33] [] 0 0 (by decide)) u88 88),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3519,(R (R (zp false [27,29,53] [] 0 0 (by decide)) u92 92) u94 94),Z3519,Z3519⟩⟩,⟨⟨(R Z746 u16 16),(R (zp true [7,47,62] [] 0 0 (by decide)) u112 112),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u87 Z1615 87),(zp true [28,41,62] [] 0 0 (by decide)),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R Z2678 u100 100),(R (zp false [5,23,39] [] 0 0 (by decide)) u88 88),(R Z2678 u100 100),(R Z2678 u100 100)⟩,(zb 47 0 (by decide))⟩⟩,⟨⟨⟨Z159,(R (zp true [13,21] [32] 0 1 (by decide)) u78 78),Z159,Z159⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R (zp true [13,21,35] [] 0 0 (by decide)) u78 78) u100 100),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z2020,(zp false [9,51] [40] 1 0 (by decide)),Z2020,Z2020⟩,⟨Z3047,(R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u92 92),Z3047,Z3047⟩⟩,⟨⟨(R u87 Z346 87),(R (zp true [26,47] [32] 0 1 (by decide)) u112 112),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1213,(zp true [14,28,59] [] 0 0 (by decide)),Z1213,Z1213⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [27,53] [40] 1 0 (by decide)) u92 92),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3339,(R (zp false [20,23,33] [] 0 0 (by decide)) u88 88),Z3339,Z3339⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [7,13,41] [] 0 0 (by decide)) u78 78),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1477,(R (zp true [21,31,47] [] 0 0 (by decide)) u112 112),Z1477,Z1477⟩,⟨(R u113 Z2521 113),(zp false [3,33,39] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3581,(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),Z3581,Z3581⟩⟩,⟨⟨(R (R Z825 u78 78) u112 112),(zp true [11,19,21] [] 0 0 (by decide)),(R (R Z825 u78 78) u112 112),(R (R Z825 u78 78) u112 112)⟩,⟨(R Z1646 u16 16),(R (zp true [31,47,59] [] 0 0 (by decide)) u112 112),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u126 (R u120 Z2771 120) 126),(R (zp false [5,29,53] [] 0 0 (by decide)) u94 94),(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩,(zb 53 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(m.conC 1 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R u90 Z924 90),(zp true [11,28,31] [] 0 0 (by decide)),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨bk43.1.1.2.1.2.2,(zp false [3,5] [40] 1 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R u120 Z2867 120),(R (zp false [6,27,30] [] 0 0 (by decide)) u92 92),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zp true [14,28] [32] 0 1 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1096,(R (R (zp true [13,31,35] [] 0 0 (by decide)) u78 78) u100 100),Z1096,Z1096⟩,⟨(R u120 Z2085 120),(zp false [17,53] [40] 1 0 (by decide)),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R u126 bk109.2.2.2.1.2.2 126),(zp false [17,20,51] [] 0 0 (by decide)),(R u126 bk109.2.2.2.1.2.2 126),(R u126 bk109.2.2.2.1.2.2 126)⟩⟩,⟨⟨Z384,(zp true [31,41] [32] 0 1 (by decide)),Z384,Z384⟩,⟨Z1293,(zp true [19,21,31] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨bk109.1.2.2.2.1,(R (zp false [3,5,27] [] 0 0 (by decide)) u92 92),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3432,(R (R (R (zp false [23,27,29] [] 0 0 (by decide)) u88 88) u92 92) u94 94),Z3432,Z3432⟩⟩,⟨⟨Z609,(R (zp true [7,21,47] [] 0 0 (by decide)) u112 112),Z609,Z609⟩,⟨(R (R Z1545 u26 26) u62 62),(zp true [26,28,62] [] 0 0 (by decide)),(R (R Z1545 u26 26) u62 62),(R (R Z1545 u26 26) u62 62)⟩,⟨bk113.1.2.1.2.1,(R (zp false [5,15,39] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 34 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zp true [7,31] [16] 1 0 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z982,(zp true [11,38,62] [] 0 0 (by decide)),Z982,Z982⟩,⟨Z1861,(zp false [5,17] [40] 1 0 (by decide)),Z1861,Z1861⟩,⟨(R (R Z2968 u26 26) u62 62),(R (zp false [9,20,23] [] 0 0 (by decide)) u88 88),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨(R u38 Z262 38),(R (zp true [19,47] [16] 1 0 (by decide)) u112 112),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1112,(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),Z1112,Z1112⟩,⟨Z2206,(zp false [20,24] [40] 1 0 (by decide)),Z2206,Z2206⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨bk1.2.2.2.2.1.1,(R (zp true [41,47] [16] 1 0 (by decide)) u112 112),bk1.2.2.2.2.1.1,bk1.2.2.2.2.1.1⟩,⟨Z1369,(zp true [19,31,41] [] 0 0 (by decide)),Z1369,Z1369⟩,⟨bk45.2.1.2.1.2.2,(zp false [3,17,51] [] 0 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,⟨Z3491,(R (zp false [23,33,51] [] 0 0 (by decide)) u88 88),Z3491,Z3491⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [7,31,47] [] 0 0 (by decide)) u112 112),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R u87 Z1603 87),(R (zp true [26,47,62] [] 0 0 (by decide)) u112 112),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨Z2648,(R (zp false [5,20,29] [] 0 0 (by decide)) u94 94),Z2648,Z2648⟩,(zb 41 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zp true [11,31] [16] 1 0 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1003,(R (zp true [13,19,21] [] 0 0 (by decide)) u78 78),Z1003,Z1003⟩,⟨(R u38 Z1965 38),(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),(R u38 Z1965 38),(R u38 Z1965 38)⟩,⟨bk43.2.2.2.2.1.2,(R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u94 94),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R Z323 u23 23),(R (zp true [21,47] [16] 1 0 (by decide)) u112 112),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1189 87),(zp true [14,21,59] [] 0 0 (by decide)),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [24,29] [40] 1 0 (by decide)) u94 94),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R u64 (R (R Z3290 u56 56) u62 62) 64),(R (R (zp false [18,27,29] [] 0 0 (by decide)) u92 92) u94 94),(R u64 (R (R Z3290 u56 56) u62 62) 64),(R u64 (R (R Z3290 u56 56) u62 62) 64)⟩⟩,⟨⟨(R u90 Z499 90),(zp true [7,11,21] [] 0 0 (by decide)),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1423,(R (zp true [21,26,35] [] 0 0 (by decide)) u100 100),Z1423,Z1423⟩,⟨bk49.1.1.2.1.2.2,(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3525,(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),Z3525,Z3525⟩⟩,⟨⟨Z755,(R (zp true [11,13,21] [] 0 0 (by decide)) u78 78),Z755,Z755⟩,⟨Z1621,(R (zp true [31,35,38] [] 0 0 (by decide)) u100 100),Z1621,Z1621⟩,⟨bk49.2.2.1.2.2.1,(R (zp false [5,23,57] [] 0 0 (by decide)) u88 88),bk49.2.2.1.2.2.1,bk49.2.2.1.2.2.1⟩,(zb 47 4 (by decide))⟩⟩,⟨⟨⟨Z164,(R (zp true [13,31] [16] 1 0 (by decide)) u78 78),Z164,Z164⟩,⟨(R (R Z1041 u88 88) u92 92),(R (zp true [13,21,59] [] 0 0 (by decide)) u78 78),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2043,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),Z2043,Z2043⟩,⟨(R u64 Z3063 64),(R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u94 94),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z356,(zp true [26,62] [32] 0 1 (by decide)),Z356,Z356⟩,⟨(R (R Z1223 u23 23) u56 56),(zp true [14,31,59] [] 0 0 (by decide)),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3372,(R (zp false [20,23,54] [] 0 0 (by decide)) u88 88),Z3372,Z3372⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [7,14,31] [] 0 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1503,(R (zp true [21,35,41] [] 0 0 (by decide)) u100 100),Z1503,Z1503⟩,⟨bk49.1.2.1.2.1,(zp false [3,39,57] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 27 5 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [11,19,41] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R (R (R Z1675 u88 88) u94 94) u128 128),(R (R (zp true [35,41,47] [] 0 0 (by decide)) u100 100) u112 112),(R (R (R Z1675 u88 88) u94 94) u128 128),(R (R (R Z1675 u88 88) u94 94) u128 128)⟩,⟨(R (R Z2809 u23 23) u56 56),(zp false [5,33,39] [] 0 0 (by decide)),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩,(zb 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 57 0 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [11,21,28] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [35,59,62] [] 0 0 (by decide)) u100 100),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨(R u120 Z2816 120),(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z178,(R (zp true [13,38] [32] 0 1 (by decide)) u78 78),Z178,Z178⟩,⟨Z1067,(R (zp true [13,26,38] [] 0 0 (by decide)) u78 78),Z1067,Z1067⟩,⟨Z2049,(zp false [17,18] [40] 1 0 (by decide)),Z2049,Z2049⟩,⟨Z3076,(zp false [17,18,20] [] 0 0 (by decide)),Z3076,Z3076⟩⟩,⟨⟨Z365,(zp true [28,41] [16] 1 0 (by decide)),Z365,Z365⟩,⟨Z1254,(zp true [14,38,41] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨(R (R Z2294 u100 100) u112 112),(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),(R (R Z2294 u100 100) u112 112),(R (R Z2294 u100 100) u112 112)⟩,⟨Z3385,(R (zp false [20,27,57] [] 0 0 (by decide)) u92 92),Z3385,Z3385⟩⟩,⟨⟨Z568,(zp true [7,19,26] [] 0 0 (by decide)),Z568,Z568⟩,⟨(R Z1514 u94 94),(R (zp true [21,38,47] [] 0 0 (by decide)) u112 112),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zb 29 1 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 62 5 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z957 u23 23),(zp true [11,28,62] [] 0 0 (by decide)),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R Z1833 u100 100),(zp false [3,17] [40] 1 0 (by decide)),(R Z1833 u100 100),(R Z1833 u100 100)⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(R (zp true [14,47] [16] 1 0 (by decide)) u112 112),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1101,(R (zp true [13,31,62] [] 0 0 (by decide)) u78 78),Z1101,Z1101⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [18,27] [40] 1 0 (by decide)) u92 92),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk109.2.2.2.2.2.1,(R (R (zp false [17,23,29] [] 0 0 (by decide)) u88 88) u94 94),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨Z394,(zp true [31,62] [16] 1 0 (by decide)),Z394,Z394⟩,⟨(R u90 Z1353 90),(zp true [19,21,62] [] 0 0 (by decide)),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨bk109.1.2.2.1.1,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3452,(R (R (zp false [23,27,57] [] 0 0 (by decide)) u88 88) u92 92),Z3452,Z3452⟩⟩,⟨⟨(R Z616 u92 92),(R (zp true [7,26,35] [] 0 0 (by decide)) u100 100),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1578,(R (R (zp true [26,35,47] [] 0 0 (by decide)) u100 100) u112 112),Z1578,Z1578⟩,⟨bk49.2.1.1.1.2.1,(zp false [5,17,30] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 37 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zp true [7,41] [32] 0 1 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z992,(R (zp true [11,47,62] [] 0 0 (by decide)) u112 112),Z992,Z992⟩,⟨bk109.1.1.2.2.2.2,(R (zp false [5,23] [46] 0 1 (by decide)) u88 88),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R u126 Z2978 126),(R (zp false [9,27,39] [] 0 0 (by decide)) u92 92),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z276,(zp true [19,62] [32] 0 1 (by decide)),Z276,Z276⟩,⟨Z1128,(zp true [14,19,26] [] 0 0 (by decide)),Z1128,Z1128⟩,⟨bk43.1.2.2.1.2.1,(zp false [20,33] [40] 1 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨Z3226,(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),Z3226,Z3226⟩⟩,⟨⟨Z460,(R (zp true [47,59] [16] 0 0 (by decide)) u112 112),Z460,Z460⟩,⟨Z1399,(R (zp true [19,35,41] [] 0 0 (by decide)) u100 100),Z1399,Z1399⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [3,18,39] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3500,(R (zp false [23,39,57] [] 0 0 (by decide)) u88 88),Z3500,Z3500⟩⟩,⟨⟨(R Z692 u16 16),(R (zp true [7,35,59] [] 0 0 (by decide)) u100 100),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1608,(R (zp true [28,31,47] [] 0 0 (by decide)) u112 112),Z1608,Z1608⟩,⟨(R u120 Z2659 120),(zp false [5,20,54] [] 0 0 (by decide)),(R u120 Z2659 120),(R u120 Z2659 120)⟩,(zb 42 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(R (zp true [11,47] [32] 0 1 (by decide)) u112 112),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1008,(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),Z1008,Z1008⟩,⟨Z1997,(R (zp false [9,23] [40] 1 0 (by decide)) u88 88),Z1997,Z1997⟩,⟨bk107.2.2.2.1.2.2,(R (R (zp false [15,23,39] [] 0 0 (by decide)) u16 16) u88 88),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨(R u87 Z332 87),(zp true [21,62] [32] 0 1 (by decide)),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1194 87),(R (zp true [14,26,47] [] 0 0 (by decide)) u112 112),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨bk107.2.1.1.2.1.2,(zp false [24,54] [40] 1 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3322,(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),Z3322,Z3322⟩⟩,⟨⟨bk43.1.1.1.2.1.1,(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),bk43.1.1.1.2.1.1,bk43.1.1.1.2.1.1⟩,⟨(R Z1434 u26 26),(zp true [21,28,31] [] 0 0 (by decide)),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3551,(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),Z3551,Z3551⟩⟩,⟨⟨Z774,(R (R (zp true [11,13,47] [] 0 0 (by decide)) u78 78) u112 112),Z774,Z774⟩,⟨Z1630,(zp true [31,38,41] [] 0 0 (by decide)),Z1630,Z1630⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩,(zb 48 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 57 5 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R Z904 u26 26),(R (zp true [11,21,47] [] 0 0 (by decide)) u112 112),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R u38 Z1742 38),(R (zp true [38,47,59] [] 0 0 (by decide)) u112 112),(R u38 Z1742 38),(R u38 Z1742 38)⟩,⟨(R u120 (R u87 Z2820 87) 120),(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩⟩,⟨⟨Z188,(R (zp true [13,59] [16] 1 0 (by decide)) u78 78),Z188,Z188⟩,⟨(R u87 Z1072 87),(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2054,(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),Z2054,Z2054⟩,⟨(R (R Z3101 u92 92) u128 128),(zp false [17,18,51] [] 0 0 (by decide)),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R Z375 u16 16),(zp true [28,59] [16] 1 0 (by decide)),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R Z1279 u26 26),(zp true [14,41,59] [] 0 0 (by decide)),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨bk45.1.2.1.2.2.2,(zp false [39,51] [40] 1 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨Z3393,(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),Z3393,Z3393⟩⟩,⟨⟨(R Z587 u16 16),(R (zp true [7,19,47] [] 0 0 (by decide)) u112 112),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1518,(zp true [21,41,62] [] 0 0 (by decide)),Z1518,Z1518⟩,⟨bk113.1.2.1.2.2.2,(zp false [5,9,30] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 31 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(R (zp true [7,13] [16] 1 0 (by decide)) u78 78),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R u87 Z967 87),(R (zp true [11,31,47] [] 0 0 (by decide)) u112 112),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1847,(zp false [3,24] [40] 1 0 (by decide)),Z1847,Z1847⟩,⟨bk49.2.2.2.1.1,(R (zp false [9,15,30] [] 0 0 (by decide)) u16 16),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(zp true [14,62] [32] 0 1 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1105,(R (R (zp true [13,35,59] [] 0 0 (by decide)) u78 78) u100 100),Z1105,Z1105⟩,⟨Z2176,(zp false [18,33] [40] 1 0 (by decide)),Z2176,Z2176⟩,⟨(R u126 Z3189 126),(R (zp false [17,23,53] [] 0 0 (by decide)) u88 88),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨(R Z402 u88 88),(R (R (zp true [35,47] [32] 0 1 (by decide)) u100 100) u112 112),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R (R u90 Z1357 90) u92 92),(zp true [19,26,41] [] 0 0 (by decide)),(R (R u90 Z1357 90) u92 92),(R (R u90 Z1357 90) u92 92)⟩,⟨bk109.2.1.2.1.1,(R (R (zp false [3,15,27] [] 0 0 (by decide)) u16 16) u92 92),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3462,(R (R (zp false [23,29,51] [] 0 0 (by decide)) u88 88) u94 94),Z3462,Z3462⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(zp true [7,28,31] [] 0 0 (by decide)),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1585,(R (zp true [26,38,47] [] 0 0 (by decide)) u112 112),Z1585,Z1585⟩,⟨bk113.2.1.2.1.2.1,(zp false [5,17,53] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zb 38 0 (by decide))⟩⟩,⟨⟨⟨Z88,(zp true [7,62] [32] 0 1 (by decide)),Z88,Z88⟩,⟨Z996,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),Z996,Z996⟩,⟨(R u38 Z1953 38),(R (zp false [5,29] [46] 0 1 (by decide)) u94 94),(R u38 Z1953 38),(R u38 Z1953 38)⟩,⟨(R u126 (R u90 Z2985 90) 126),(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),(R u126 (R u90 Z2985 90) 126),(R u126 (R u90 Z2985 90) 126)⟩⟩,⟨⟨(R Z296 u102 102),(zp true [21,31] [16] 1 0 (by decide)),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R Z1143 u88 88) u94 94),(zp true [14,19,59] [] 0 0 (by decide)),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R u43 Z2225 43),(zp false [20,57] [40] 1 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z3261 u128 128),(R (zp false [18,20,23] [] 0 0 (by decide)) u88 88),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z477,(R (zp true [47,62] [16] 0 0 (by decide)) u112 112),Z477,Z477⟩,⟨(R Z1410 u92 92),(R (zp true [19,41,47] [] 0 0 (by decide)) u112 112),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [3,20,39] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3506,(R (R (zp false [27,29,30] [] 0 0 (by decide)) u92 92) u94 94),Z3506,Z3506⟩⟩,⟨⟨Z696,(zp true [7,41,59] [] 0 0 (by decide)),Z696,Z696⟩,⟨(R u87 Z1612 87),(R (zp true [28,35,62] [] 0 0 (by decide)) u100 100),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u120 Z2667 120),(R (R (zp false [5,23,29] [] 0 0 (by decide)) u88 88) u94 94),(R u120 Z2667 120),(R u120 Z2667 120)⟩,(zb 44 2 (by decide))⟩⟩,⟨⟨⟨Z150,(R (zp true [13,19] [16] 1 0 (by decide)) u78 78),Z150,Z150⟩,⟨Z1019,(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),Z1019,Z1019⟩,⟨Z2015,(zp false [9,30] [40] 1 0 (by decide)),Z2015,Z2015⟩,⟨bk107.2.2.2.2.2.2,(R (R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u92 92) u94 94),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R u87 Z340 87),(zp true [26,38] [32] 0 1 (by decide)),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R u87 Z1198 87) u88 88),(zp true [14,28,38] [] 0 0 (by decide)),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [27,33] [40] 1 0 (by decide)) u92 92),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3326,(R (zp false [20,23,24] [] 0 0 (by decide)) u88 88),Z3326,Z3326⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1467,(R (zp true [21,31,35] [] 0 0 (by decide)) u100 100),Z1467,Z1467⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3559,(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),Z3559,Z3559⟩⟩,⟨⟨Z809,(R (zp true [11,14,47] [] 0 0 (by decide)) u112 112),Z809,Z809⟩,⟨(R u64 Z1638 64),(R (zp true [31,41,47] [] 0 0 (by decide)) u112 112),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R (R Z2756 u56 56) u62 62),(R (zp false [5,29,33] [] 0 0 (by decide)) u94 94),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩,(zb 51 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(m.conC 8 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R Z908 u26 26),(R (zp true [11,26,47] [] 0 0 (by decide)) u112 112),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R (R Z1780 u100 100) u102 102),(R (zp true [41,47,62] [] 0 0 (by decide)) u112 112),(R (R Z1780 u100 100) u102 102),(R (R Z1780 u100 100) u102 102)⟩,⟨(R u87 Z2828 87),(R (R (zp false [6,23,29] [] 0 0 (by decide)) u88 88) u94 94),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R Z192 u100 100),(zp true [14,21] [32] 0 1 (by decide)),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R u87 Z1083 87),(R (R (zp true [13,28,47] [] 0 0 (by decide)) u78 78) u112 112),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u38 Z2062 38),(zp false [17,33] [40] 1 0 (by decide)),(R u38 Z2062 38),(R u38 Z2062 38)⟩,⟨Z3105,(zp false [17,20,30] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨Z380,(R (zp true [31,35] [16] 1 0 (by decide)) u100 100),Z380,Z380⟩,⟨(R u90 Z1286 90),(zp true [14,59,62] [] 0 0 (by decide)),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u45 Z2312 45),(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3415,(zp false [20,33,39] [] 0 0 (by decide)),Z3415,Z3415⟩⟩,⟨⟨Z596,(zp true [7,21,31] [] 0 0 (by decide)),Z596,Z596⟩,⟨Z1533,(R (zp true [26,28,35] [] 0 0 (by decide)) u100 100),Z1533,Z1533⟩,⟨bk113.1.2.2.1.2.2,(R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u94 94),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 31 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zp true [7,21] [32] 0 1 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z971,(R (R (zp true [11,35,47] [] 0 0 (by decide)) u100 100) u112 112),Z971,Z971⟩,⟨Z1856,(zp false [3,51] [40] 1 0 (by decide)),Z1856,Z1856⟩,⟨Z2942,(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),Z2942,Z2942⟩⟩,⟨⟨Z255,(zp true [19,31] [16] 1 0 (by decide)),Z255,Z255⟩,⟨Z1109,(R (zp true [13,38,59] [] 0 0 (by decide)) u78 78),Z1109,Z1109⟩,⟨Z2203,(zp false [18,57] [40] 1 0 (by decide)),Z2203,Z2203⟩,⟨(R (R u126 (R Z3207 u94 94) 126) u128 128),(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),(R (R u126 (R Z3207 u94 94) 126) u128 128),(R (R u126 (R Z3207 u94 94) 126) u128 128)⟩⟩,⟨⟨Z406,(R (zp true [38,47] [32] 0 1 (by decide)) u112 112),Z406,Z406⟩,⟨Z1361,(zp true [19,28,62] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨(R u45 (R u38 Z2331 38) 45),(zp false [3,17,20] [] 0 0 (by decide)),(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,⟨Z3467,(R (zp false [23,30,33] [] 0 0 (by decide)) u88 88),Z3467,Z3467⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [7,28,62] [] 0 0 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u87 Z1600 87),(zp true [26,41,59] [] 0 0 (by decide)),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [5,20,23] [] 0 0 (by decide)) u88 88),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 38 5 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.1,(zp true [11,21] [32] 0 1 (by decide)),bk1.2.1.1.2.2.1,bk1.2.1.1.2.2.1⟩,⟨Z1000,(R (R (zp true [13,14,47] [] 0 0 (by decide)) u78 78) u112 112),Z1000,Z1000⟩,⟨(R u38 Z1961 38),(zp false [6,20] [40] 1 0 (by decide)),(R u38 Z1961 38),(R u38 Z1961 38)⟩,⟨(R u126 (R u90 Z2990 90) 126),(R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u94 94),(R u126 (R u90 Z2990 90) 126),(R u126 (R u90 Z2990 90) 126)⟩⟩,⟨⟨Z300,(R (zp true [21,35] [32] 0 1 (by decide)) u100 100),Z300,Z300⟩,⟨(R u87 Z1186 87),(R (zp true [14,21,35] [] 0 0 (by decide)) u100 100),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨bk107.2.1.1.1.1,(R (R (zp false [23,29] [40] 1 0 (by decide)) u88 88) u94 94),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R u64 Z3271 64),(R (R (zp false [18,23,29] [] 0 0 (by decide)) u88 88) u94 94),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨(R u90 Z488 90),(zp true [59,62] [16] 1 0 (by decide)),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1420,(zp true [19,59,62] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨bk49.1.1.1.2.2.1,(R (zp false [3,23,39] [] 0 0 (by decide)) u88 88),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,⟨Z3521,(R (R (zp false [27,29,54] [] 0 0 (by decide)) u92 92) u94 94),Z3521,Z3521⟩⟩,⟨⟨(R Z747 u16 16),(zp true [7,59,62] [] 0 0 (by decide)),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u87 Z1616 87),(R (zp true [28,47,59] [] 0 0 (by decide)) u112 112),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨Z2681,(R (zp false [5,23,51] [] 0 0 (by decide)) u88 88),Z2681,Z2681⟩,(zb 47 1 (by decide))⟩⟩,⟨⟨⟨Z160,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),Z160,Z160⟩,⟨(R (R Z1037 u88 88) u92 92),(R (zp true [13,21,38] [] 0 0 (by decide)) u78 78),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z2021,(zp false [9,53] [40] 1 0 (by decide)),Z2021,Z2021⟩,⟨Z3052,(R (R (zp false [15,29,30] [] 0 0 (by decide)) u16 16) u94 94),Z3052,Z3052⟩⟩,⟨⟨Z348,(zp true [26,59] [16] 1 0 (by decide)),Z348,Z348⟩,⟨Z1215,(zp true [14,28,62] [] 0 0 (by decide)),Z1215,Z1215⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [27,54] [40] 1 0 (by decide)) u92 92),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z3351,(R (zp false [20,23,39] [] 0 0 (by decide)) u88 88),Z3351,Z3351⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (zp true [7,13,47] [] 0 0 (by decide)) u78 78) u112 112),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1483,(zp true [21,31,59] [] 0 0 (by decide)),Z1483,Z1483⟩,⟨bk49.1.2.1.2.2.2,(zp false [3,39,51] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3582,(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),Z3582,Z3582⟩⟩,⟨⟨(R (R Z826 u78 78) u112 112),(zp true [11,19,26] [] 0 0 (by decide)),(R (R Z826 u78 78) u112 112),(R (R Z826 u78 78) u112 112)⟩,⟨(R (R (R Z1672 u88 88) u92 92) u94 94),(R (zp true [31,47,62] [] 0 0 (by decide)) u112 112),(R (R (R Z1672 u88 88) u92 92) u94 94),(R (R (R Z1672 u88 88) u92 92) u94 94)⟩,⟨(R u126 (R u120 Z2775 120) 126),(R (zp false [5,29,54] [] 0 0 (by decide)) u94 94),(R u126 (R u120 Z2775 120) 126),(R u126 (R u120 Z2775 120) 126)⟩,(zb 53 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(m.conC 7 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R u90 Z926 90),(R (zp true [11,28,35] [] 0 0 (by decide)) u100 100),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨bk43.1.1.2.2.1.1,(zp false [3,5] [46] 0 1 (by decide)),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨(R u120 Z2869 120),(R (zp false [6,29,30] [] 0 0 (by decide)) u94 94),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zp true [14,31] [32] 0 1 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1097,(R (zp true [13,31,38] [] 0 0 (by decide)) u78 78),Z1097,Z1097⟩,⟨(R (R (R Z2097 u100 100) u102 102) u112 112),(zp false [17,54] [40] 1 0 (by decide)),(R (R (R Z2097 u100 100) u102 102) u112 112),(R (R (R Z2097 u100 100) u102 102) u112 112)⟩,⟨(R u126 bk109.2.2.2.1.2.1 126),(zp false [17,20,53] [] 0 0 (by decide)),(R u126 bk109.2.2.2.1.2.1 126),(R u126 bk109.2.2.2.1.2.1 126)⟩⟩,⟨⟨Z386,(R (zp true [31,47] [16] 1 0 (by decide)) u112 112),Z386,Z386⟩,⟨Z1306,(R (zp true [19,21,35] [] 0 0 (by decide)) u100 100),Z1306,Z1306⟩,⟨bk109.2.1.1.1.1,(R (zp false [3,5,29] [] 0 0 (by decide)) u94 94),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3433,(R (R (zp false [23,27,30] [] 0 0 (by decide)) u88 88) u92 92),Z3433,Z3433⟩⟩,⟨⟨(R Z612 u92 92),(zp true [7,21,59] [] 0 0 (by decide)),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1572,(R (zp true [26,31,35] [] 0 0 (by decide)) u100 100),Z1572,Z1572⟩,⟨Z2575,(zp false [5,17,20] [] 0 0 (by decide)),Z2575,Z2575⟩,(zb 35 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zp true [7,31] [32] 0 1 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z986,(R (zp true [11,41,47] [] 0 0 (by decide)) u112 112),Z986,Z986⟩,⟨Z1862,(zp false [5,17] [46] 0 1 (by decide)),Z1862,Z1862⟩,⟨(R (R Z2971 u26 26) u62 62),(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨(R u38 Z263 38),(R (zp true [19,47] [32] 0 1 (by decide)) u112 112),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1113,(R (R (zp true [13,47,59] [] 0 0 (by decide)) u78 78) u112 112),Z1113,Z1113⟩,⟨bk43.1.2.2.2.2.1,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,⟨Z3211,(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),Z3211,Z3211⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (zp true [41,47] [32] 0 1 (by decide)) u112 112),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1383,(R (zp true [19,31,47] [] 0 0 (by decide)) u112 112),Z1383,Z1383⟩,⟨(R u45 (R u38 Z2338 38) 45),(zp false [3,17,53] [] 0 0 (by decide)),(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩,⟨Z3493,(R (zp false [23,33,53] [] 0 0 (by decide)) u88 88),Z3493,Z3493⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [7,31,59] [] 0 0 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1604,(zp true [26,59,62] [] 0 0 (by decide)),Z1604,Z1604⟩,⟨(R Z2650 u56 56),(zp false [5,20,33] [] 0 0 (by decide)),(R Z2650 u56 56),(R Z2650 u56 56)⟩,(zb 41 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zp true [11,31] [32] 0 1 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1004,(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),Z1004,Z1004⟩,⟨(R u38 Z1966 38),(zp false [6,30] [40] 1 0 (by decide)),(R u38 Z1966 38),(R u38 Z1966 38)⟩,⟨bk43.2.2.2.1.2.1,(R (R (R (zp false [15,23,27] [] 0 0 (by decide)) u16 16) u88 88) u92 92),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨Z328,(R (zp true [21,47] [32] 0 1 (by decide)) u112 112),Z328,Z328⟩,⟨(R u87 Z1190 87),(zp true [14,21,62] [] 0 0 (by decide)),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨bk107.1.2.2.1.1,(zp false [24,30] [40] 1 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3318,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),Z3318,Z3318⟩⟩,⟨⟨(R u90 Z501 90),(zp true [7,11,31] [] 0 0 (by decide)),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1430,(zp true [21,26,41] [] 0 0 (by decide)),Z1430,Z1430⟩,⟨bk49.1.1.2.2.2.2,(zp false [3,24,39] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3545,(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),Z3545,Z3545⟩⟩,⟨⟨Z758,(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),Z758,Z758⟩,⟨Z1625,(R (zp true [31,35,41] [] 0 0 (by decide)) u100 100),Z1625,Z1625⟩,⟨bk49.2.2.1.2.1,(R (zp false [5,24,29] [] 0 0 (by decide)) u94 94),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,(m.conC 10 (by decide))⟩⟩,⟨⟨⟨Z165,(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),Z165,Z165⟩,⟨Z1042,(R (zp true [13,21,62] [] 0 0 (by decide)) u78 78),Z1042,Z1042⟩,⟨Z2044,(R (R (zp false [15,23] [40] 0 0 (by decide)) u16 16) u88 88),Z2044,Z2044⟩,⟨(R u64 Z3065 64),(R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u94 94),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z357,(zp true [28,31] [16] 1 0 (by decide)),Z357,Z357⟩,⟨(R (R Z1224 u23 23) u56 56),(R (zp true [14,35,41] [] 0 0 (by decide)) u100 100),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨bk43.2.2.1.1.1,(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3373,(R (zp false [20,23,57] [] 0 0 (by decide)) u88 88),Z3373,Z3373⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [7,14,47] [] 0 0 (by decide)) u112 112),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1504,(R (R (zp true [21,35,47] [] 0 0 (by decide)) u100 100) u112 112),Z1504,Z1504⟩,⟨bk49.1.2.2.2.1,(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,(zb 28 0 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [11,19,47] [] 0 0 (by decide)) u112 112),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),(R (zp true [35,41,59] [] 0 0 (by decide)) u100 100),(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,⟨(R (R Z2810 u23 23) u56 56),(zp false [5,33,51] [] 0 0 (by decide)),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩,(zb 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 57 1 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [11,21,31] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [38,41,47] [] 0 0 (by decide)) u112 112),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨(R u120 (R u87 Z2817 87) 120),(zp false [6,17,20] [] 0 0 (by decide)),(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩⟩,⟨⟨Z179,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),Z179,Z179⟩,⟨(R Z1068 u23 23),(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u38 Z2050 38),(zp false [17,20] [40] 1 0 (by decide)),(R u38 Z2050 38),(R u38 Z2050 38)⟩,⟨Z3080,(R (zp false [17,18,23] [] 0 0 (by decide)) u88 88),Z3080,Z3080⟩⟩,⟨⟨Z366,(zp true [28,41] [32] 0 1 (by decide)),Z366,Z366⟩,⟨(R Z1275 u26 26),(R (zp true [14,38,47] [] 0 0 (by decide)) u112 112),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨bk45.1.2.2.2.1,(zp false [30,51] [40] 1 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3388,(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),Z3388,Z3388⟩⟩,⟨⟨Z573,(zp true [7,19,31] [] 0 0 (by decide)),Z573,Z573⟩,⟨(R Z1515 u94 94),(zp true [21,38,59] [] 0 0 (by decide)),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨bk49.1.2.1.1.2.2,(zp false [5,9,20] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 29 2 (by decide))⟩⟩,⟨⟨⟨Z35,(zb 63 3 (by decide)),Z35,Z35⟩,⟨(R Z958 u23 23),(R (zp true [11,31,35] [] 0 0 (by decide)) u100 100),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1838,(zp false [3,18] [40] 1 0 (by decide)),Z1838,Z1838⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(R (zp true [14,47] [32] 0 1 (by decide)) u112 112),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1102,(R (R (zp true [13,35,38] [] 0 0 (by decide)) u78 78) u100 100),Z1102,Z1102⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨bk109.2.2.2.2.1,(R (zp false [17,23,33] [] 0 0 (by decide)) u88 88),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨Z397,(zp true [31,62] [32] 0 1 (by decide)),Z397,Z397⟩,⟨(R (R (R u90 Z1354 90) u92 92) u94 94),(zp true [19,26,28] [] 0 0 (by decide)),(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R (R u90 Z1354 90) u92 92) u94 94)⟩,⟨bk109.1.2.1.2.2.1,(zp false [3,6,39] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3454,(R (R (zp false [23,29,30] [] 0 0 (by decide)) u88 88) u94 94),Z3454,Z3454⟩⟩,⟨⟨(R Z617 u92 92),(R (zp true [7,26,47] [] 0 0 (by decide)) u112 112),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1579,(R (zp true [26,35,59] [] 0 0 (by decide)) u100 100),Z1579,Z1579⟩,⟨bk49.2.1.1.1.1,(zp false [5,17,33] [] 0 0 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,(zb 37 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(R (zp true [7,47] [16] 1 0 (by decide)) u112 112),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z993,(zp true [11,59,62] [] 0 0 (by decide)),Z993,Z993⟩,⟨bk109.1.1.2.2.2.1,(R (zp false [5,29] [40] 0 0 (by decide)) u94 94),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R u126 (R u90 Z2979 90) 126),(R (R (zp false [15,17,23] [] 0 0 (by decide)) u16 16) u88 88),(R u126 (R u90 Z2979 90) 126),(R u126 (R u90 Z2979 90) 126)⟩⟩,⟨⟨Z285,(zp true [21,26] [16] 1 0 (by decide)),Z285,Z285⟩,⟨Z1131,(zp true [14,19,31] [] 0 0 (by decide)),Z1131,Z1131⟩,⟨bk43.1.2.2.1.1,(zp false [20,51] [40] 1 0 (by decide)),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,⟨Z3237,(zp false [17,33,39] [] 0 0 (by decide)),Z3237,Z3237⟩⟩,⟨⟨Z466,(R (zp true [47,59] [16] 1 0 (by decide)) u112 112),Z466,Z466⟩,⟨(R Z1407 u92 92),(R (R (zp true [19,35,47] [] 0 0 (by decide)) u100 100) u112 112),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [3,18,51] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3501,(R (zp false [23,51,57] [] 0 0 (by decide)) u88 88),Z3501,Z3501⟩⟩,⟨⟨(R Z693 u16 16),(R (zp true [7,35,62] [] 0 0 (by decide)) u100 100),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u87 Z1609 87),(zp true [28,31,59] [] 0 0 (by decide)),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u120 Z2661 120),(zp false [5,20,57] [] 0 0 (by decide)),(R u120 Z2661 120),(R u120 Z2661 120)⟩,(zb 42 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zp true [11,59] [32] 0 1 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1009,(R (R (zp true [13,19,47] [] 0 0 (by decide)) u78 78) u112 112),Z1009,Z1009⟩,⟨Z2006,(zp false [9,24] [40] 1 0 (by decide)),Z2006,Z2006⟩,⟨bk107.2.2.2.1.2.1,(R (R (zp false [15,23,51] [] 0 0 (by decide)) u16 16) u88 88),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨(R u87 Z334 87),(zp true [26,28] [32] 0 1 (by decide)),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R (R u87 Z1195 87) u88 88),(zp true [14,26,59] [] 0 0 (by decide)),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R u107 Z2241 107),(R (R (zp false [27,29] [40] 1 0 (by decide)) u92 92) u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3323,(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),Z3323,Z3323⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R Z1435 u26 26),(R (zp true [21,28,47] [] 0 0 (by decide)) u112 112),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3553,(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),Z3553,Z3553⟩⟩,⟨⟨Z775,(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),Z775,Z775⟩,⟨(R u64 Z1632 64),(R (zp true [31,38,47] [] 0 0 (by decide)) u112 112),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [5,27,54] [] 0 0 (by decide)) u92 92),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,(zb 51 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(m.conC 2 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R Z905 u26 26),(zp true [11,21,59] [] 0 0 (by decide)),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1755,(R (zp true [38,47,62] [] 0 0 (by decide)) u112 112),Z1755,Z1755⟩,⟨(R u120 Z2821 120),(zp false [6,18,30] [] 0 0 (by decide)),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R Z189 u100 100),(R (zp true [13,59] [32] 0 1 (by decide)) u78 78),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1076,(R (zp true [13,28,31] [] 0 0 (by decide)) u78 78),Z1076,Z1076⟩,⟨Z2056,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),Z2056,Z2056⟩,⟨(R Z3102 u92 92),(R (zp false [17,20,23] [] 0 0 (by decide)) u88 88),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R Z377 u16 16),(zp true [28,59] [32] 0 1 (by decide)),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u90 Z1281 90),(zp true [14,41,62] [] 0 0 (by decide)),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨bk45.1.2.1.2.2.1,(zp false [39,54] [40] 1 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3395,(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),Z3395,Z3395⟩⟩,⟨⟨(R Z588 u16 16),(zp true [7,19,59] [] 0 0 (by decide)),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1521,(R (zp true [21,47,59] [] 0 0 (by decide)) u112 112),Z1521,Z1521⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 31 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R u87 Z968 87),(zp true [11,31,59] [] 0 0 (by decide)),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1849,(R (zp false [3,27] [40] 1 0 (by decide)) u92 92),Z1849,Z1849⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [9,15,39] [] 0 0 (by decide)) u16 16),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨Z244,(zp true [19,21] [16] 1 0 (by decide)),Z244,Z244⟩,⟨Z1106,(R (R (zp true [13,35,62] [] 0 0 (by decide)) u78 78) u100 100),Z1106,Z1106⟩,⟨Z2177,(zp false [18,51] [40] 1 0 (by decide)),Z2177,Z2177⟩,⟨(R u126 Z3201 126),(R (zp false [17,23,54] [] 0 0 (by decide)) u88 88),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z403 u88 88),(R (zp true [35,59] [32] 0 1 (by decide)) u100 100),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R (R u90 Z1358 90) u94 94),(R (zp true [19,26,47] [] 0 0 (by decide)) u112 112),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u109 Z2328 109),(R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3463,(R (R (zp false [23,29,53] [] 0 0 (by decide)) u88 88) u94 94),Z3463,Z3463⟩⟩,⟨⟨bk45.1.1.2.1.1,(zp true [7,28,41] [] 0 0 (by decide)),bk45.1.1.2.1.1,bk45.1.1.2.1.1⟩,⟨Z1588,(zp true [26,38,59] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨bk113.2.1.2.1.1,(zp false [5,18,20] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 38 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z997,(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),Z997,Z997⟩,⟨(R u38 Z1955 38),(zp false [6,9] [40] 1 0 (by decide)),(R u38 Z1955 38),(R u38 Z1955 38)⟩,⟨(R u90 Z2987 90),(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(zp true [21,31] [32] 0 0 (by decide)),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R (R Z1145 u88 88) u94 94),(zp true [14,19,62] [] 0 0 (by decide)),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [23,24] [40] 1 0 (by decide)) u88 88),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R Z3262 u128 128),(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R Z480 u26 26),(R (zp true [47,62] [16] 1 0 (by decide)) u112 112),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R Z1411 u92 92),(zp true [19,41,62] [] 0 0 (by decide)),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R Z2457 u16 16),(R (R (zp false [3,23,27] [] 0 0 (by decide)) u88 88) u92 92),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3510,(R (R (zp false [27,29,33] [] 0 0 (by decide)) u92 92) u94 94),Z3510,Z3510⟩⟩,⟨⟨(R Z697 u16 16),(zp true [7,41,62] [] 0 0 (by decide)),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u87 Z1613 87),(R (zp true [28,41,47] [] 0 0 (by decide)) u112 112),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨Z2669,(R (zp false [5,23,30] [] 0 0 (by decide)) u88 88),Z2669,Z2669⟩,(zb 44 5 (by decide))⟩⟩,⟨⟨⟨Z156,(R (zp true [13,19] [32] 0 1 (by decide)) u78 78),Z156,Z156⟩,⟨Z1025,(R (zp true [13,21,28] [] 0 0 (by decide)) u78 78),Z1025,Z1025⟩,⟨Z2017,(zp false [9,33] [40] 1 0 (by decide)),Z2017,Z2017⟩,⟨bk107.2.2.2.2.2.1,(R (R (zp false [15,27,30] [] 0 0 (by decide)) u16 16) u92 92),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨(R u87 Z342 87),(zp true [26,41] [32] 0 1 (by decide)),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R (R u87 Z1199 87) u88 88),(zp true [14,28,41] [] 0 0 (by decide)),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [27,39] [40] 1 0 (by decide)) u92 92),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3327,(R (R (zp false [20,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z3327,Z3327⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [7,13,31] [] 0 0 (by decide)) u78 78),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1468,(zp true [21,31,38] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3572,(R (zp false [29,39,57] [] 0 0 (by decide)) u94 94),Z3572,Z3572⟩⟩,⟨⟨Z811,(zp true [11,14,59] [] 0 0 (by decide)),Z811,Z811⟩,⟨(R u64 Z1640 64),(zp true [31,41,59] [] 0 0 (by decide)),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u126 (R u120 Z2762 120) 126),(R (zp false [5,29,39] [] 0 0 (by decide)) u94 94),(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩,(zb 51 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 59 4 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R u90 Z920 90),(zp true [11,26,59] [] 0 0 (by decide)),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨(R Z1782 u102 102),(zp true [41,59,62] [] 0 0 (by decide)),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u87 Z2831 87),(R (zp false [6,23,39] [] 0 0 (by decide)) u88 88),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R Z193 u100 100),(zp true [14,26] [16] 1 0 (by decide)),(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z1093,(R (zp true [13,28,59] [] 0 0 (by decide)) u78 78),Z1093,Z1093⟩,⟨(R u38 Z2064 38),(zp false [17,39] [40] 1 0 (by decide)),(R u38 Z2064 38),(R u38 Z2064 38)⟩,⟨bk45.2.2.2.2.2.1,(zp false [17,20,33] [] 0 0 (by decide)),bk45.2.2.2.2.2.1,bk45.2.2.2.2.2.1⟩⟩,⟨⟨Z381,(R (zp true [31,35] [32] 0 1 (by decide)) u100 100),Z381,Z381⟩,⟨(R u90 Z1287 90),(zp true [19,21,26] [] 0 0 (by decide)),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨bk109.1.2.2.2.2.2,(zp false [3,5,20] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3417,(zp false [20,33,53] [] 0 0 (by decide)),Z3417,Z3417⟩⟩,⟨⟨Z602,(R (zp true [7,21,35] [] 0 0 (by decide)) u100 100),Z602,Z602⟩,⟨(R Z1540 u26 26),(R (zp true [26,28,47] [] 0 0 (by decide)) u112 112),(R Z1540 u26 26),(R Z1540 u26 26)⟩,⟨bk113.2.1.1.1.1,(R (zp false [5,15,30] [] 0 0 (by decide)) u16 16),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(m.conC 11 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zp true [7,26] [32] 0 1 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R u87 Z979 87),(R (zp true [11,35,62] [] 0 0 (by decide)) u100 100),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1858,(zp false [3,53] [40] 1 0 (by decide)),Z1858,Z1858⟩,⟨Z2946,(zp false [9,17,39] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨(R u38 Z256 38),(zp true [19,31] [32] 0 1 (by decide)),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1110,(R (R (zp true [13,41,47] [] 0 0 (by decide)) u78 78) u112 112),Z1110,Z1110⟩,⟨Z2204,(R (zp false [20,23] [40] 1 0 (by decide)) u88 88),Z2204,Z2204⟩,⟨(R (R u126 (R Z3208 u94 94) 126) u128 128),(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),(R (R u126 (R Z3208 u94 94) 126) u128 128),(R (R u126 (R Z3208 u94 94) 126) u128 128)⟩⟩,⟨⟨bk1.2.2.2.2.2.1,(zp true [38,59] [32] 0 1 (by decide)),bk1.2.2.2.2.2.1,bk1.2.2.2.2.2.1⟩,⟨Z1362,(R (zp true [19,31,35] [] 0 0 (by decide)) u100 100),Z1362,Z1362⟩,⟨bk45.2.1.2.2.2.2,(R (zp false [3,17,23] [] 0 0 (by decide)) u88 88),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,⟨Z3488,(R (zp false [23,30,39] [] 0 0 (by decide)) u88 88),Z3488,Z3488⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [7,31,35] [] 0 0 (by decide)) u100 100),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1601,(zp true [26,41,62] [] 0 0 (by decide)),Z1601,Z1601⟩,⟨Z2626,(zp false [5,20,24] [] 0 0 (by decide)),Z2626,Z2626⟩,(zb 41 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.1,(zp true [11,26] [32] 0 1 (by decide)),bk1.2.1.1.1.2.1,bk1.2.1.1.1.2.1⟩,⟨Z1001,(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),Z1001,Z1001⟩,⟨(R u38 Z1962 38),(zp false [6,24] [40] 1 0 (by decide)),(R u38 Z1962 38),(R u38 Z1962 38)⟩,⟨(R u126 (R u90 Z2991 90) 126),(R (zp false [15,18,39] [] 0 0 (by decide)) u16 16),(R u126 (R u90 Z2991 90) 126),(R u126 (R u90 Z2991 90) 126)⟩⟩,⟨⟨Z309,(zp true [21,41] [16] 1 0 (by decide)),Z309,Z309⟩,⟨(R u87 Z1187 87),(zp true [14,21,41] [] 0 0 (by decide)),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨bk107.1.2.2.2.1.1,(R (R (zp false [23,29] [46] 0 1 (by decide)) u88 88) u94 94),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R u64 Z3274 64),(R (zp false [18,23,51] [] 0 0 (by decide)) u88 88),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨Z489,(zp true [59,62] [32] 0 1 (by decide)),Z489,Z489⟩,⟨Z1421,(zp true [21,26,28] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨bk49.1.1.1.1.1,(R (zp false [3,23,51] [] 0 0 (by decide)) u88 88),bk49.1.1.1.1.1,bk49.1.1.1.1.1⟩,⟨Z3522,(R (R (zp false [27,29,57] [] 0 0 (by decide)) u92 92) u94 94),Z3522,Z3522⟩⟩,⟨⟨(R Z748 u16 16),(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1617,(R (zp true [28,47,62] [] 0 0 (by decide)) u112 112),Z1617,Z1617⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [5,23,53] [] 0 0 (by decide)) u88 88),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,(zb 47 2 (by decide))⟩⟩,⟨⟨⟨Z161,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),Z161,Z161⟩,⟨(R Z1038 u88 88),(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2026,(zp false [9,54] [40] 1 0 (by decide)),Z2026,Z2026⟩,⟨Z3056,(R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u94 94),Z3056,Z3056⟩⟩,⟨⟨Z353,(zp true [26,59] [32] 0 1 (by decide)),Z353,Z353⟩,⟨Z1218,(R (zp true [14,31,35] [] 0 0 (by decide)) u100 100),Z1218,Z1218⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [27,57] [40] 1 0 (by decide)) u92 92),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3353,(R (zp false [20,23,51] [] 0 0 (by decide)) u88 88),Z3353,Z3353⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [7,13,59] [] 0 0 (by decide)) u78 78),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1489,(zp true [21,31,62] [] 0 0 (by decide)),Z1489,Z1489⟩,⟨bk49.1.2.2.1.1,(zp false [3,39,53] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zb 27 3 (by decide))⟩,⟨⟨(R (R Z827 u78 78) u112 112),(zp true [11,19,28] [] 0 0 (by decide)),(R (R Z827 u78 78) u112 112),(R (R Z827 u78 78) u112 112)⟩,⟨(R (R (R (R Z1673 u88 88) u92 92) u94 94) u128 128),(zp true [31,59,62] [] 0 0 (by decide)),(R (R (R (R Z1673 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1673 u88 88) u92 92) u94 94) u128 128)⟩,⟨(R u126 Z2778 126),(R (zp false [5,29,57] [] 0 0 (by decide)) u94 94),(R u126 Z2778 126),(R u126 Z2778 126)⟩,(zb 53 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 62 0 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R u90 Z927 90),(zp true [11,28,41] [] 0 0 (by decide)),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1807,(zp false [3,6] [40] 1 0 (by decide)),Z1807,Z1807⟩,⟨(R u120 Z2872 120),(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(R (zp true [14,35] [32] 0 1 (by decide)) u100 100),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1098,(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),Z1098,Z1098⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [18,20] [40] 1 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R u126 bk109.2.2.2.1.1 126),(zp false [17,20,54] [] 0 0 (by decide)),(R u126 bk109.2.2.2.1.1 126),(R u126 bk109.2.2.2.1.1 126)⟩⟩,⟨⟨Z388,(R (zp true [31,47] [32] 0 1 (by decide)) u112 112),Z388,Z388⟩,⟨(R u90 Z1341 90),(zp true [19,21,41] [] 0 0 (by decide)),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨bk109.1.2.2.1.2,(zp false [3,5,39] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3434,(R (R (zp false [23,27,39] [] 0 0 (by decide)) u88 88) u92 92),Z3434,Z3434⟩⟩,⟨⟨Z613,(zp true [7,21,62] [] 0 0 (by decide)),Z613,Z613⟩,⟨Z1573,(zp true [26,31,41] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [5,17,23] [] 0 0 (by decide)) u88 88),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 35 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(R (zp true [7,35] [32] 0 1 (by decide)) u100 100),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z989,(zp true [11,41,59] [] 0 0 (by decide)),Z989,Z989⟩,⟨Z1863,(zp false [5,20] [40] 1 0 (by decide)),Z1863,Z1863⟩,⟨(R (R Z2972 u26 26) u62 62),(R (R (zp false [9,23,29] [] 0 0 (by decide)) u88 88) u94 94),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨(R u38 Z266 38),(zp true [19,59] [16] 1 0 (by decide)),(R u38 Z266 38),(R u38 Z266 38)⟩,⟨Z1114,(R (R (zp true [13,47,62] [] 0 0 (by decide)) u78 78) u112 112),Z1114,Z1114⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R u64 Z3213 64),(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [41,59] [32] 0 1 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1384,(zp true [19,31,59] [] 0 0 (by decide)),Z1384,Z1384⟩,⟨(R u126 bk109.2.1.2.2.2.1 126),(R (zp false [3,18,23] [] 0 0 (by decide)) u88 88),(R u126 bk109.2.1.2.2.2.1 126),(R u126 bk109.2.1.2.2.2.1 126)⟩,⟨Z3495,(R (zp false [23,39,51] [] 0 0 (by decide)) u88 88),Z3495,Z3495⟩⟩,⟨⟨(R Z665 u78 78),(zp true [7,31,62] [] 0 0 (by decide)),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1605,(R (zp true [28,31,35] [] 0 0 (by decide)) u100 100),Z1605,Z1605⟩,⟨(R Z2651 u56 56),(zp false [5,20,39] [] 0 0 (by decide)),(R Z2651 u56 56),(R Z2651 u56 56)⟩,(zb 41 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zp true [11,38] [32] 0 1 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1005,(R (zp true [13,19,28] [] 0 0 (by decide)) u78 78),Z1005,Z1005⟩,⟨(R u38 Z1967 38),(zp false [9,17] [40] 1 0 (by decide)),(R u38 Z1967 38),(R u38 Z1967 38)⟩,⟨bk43.2.2.2.2.2.1,(R (R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u88 88) u94 94),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R u87 Z329 87),(zp true [21,59] [16] 1 0 (by decide)),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1191 87),(zp true [14,26,28] [] 0 0 (by decide)),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨bk107.2.1.1.1.2.2,(zp false [24,39] [40] 1 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z3319,(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),Z3319,Z3319⟩⟩,⟨⟨(R u90 Z505 90),(zp true [7,11,41] [] 0 0 (by decide)),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1431,(R (zp true [21,26,47] [] 0 0 (by decide)) u112 112),Z1431,Z1431⟩,⟨bk49.1.2.1.1.2.1,(R (R (zp false [3,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk49.1.2.1.1.2.1,bk49.1.2.1.1.2.1⟩,⟨Z3546,(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),Z3546,Z3546⟩⟩,⟨⟨Z764,(R (R (zp true [11,13,35] [] 0 0 (by decide)) u78 78) u100 100),Z764,Z764⟩,⟨Z1626,(R (R (zp true [31,35,47] [] 0 0 (by decide)) u100 100) u112 112),Z1626,Z1626⟩,⟨bk113.2.2.1.2.1,(R (R (zp false [5,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,(zb 48 0 (by decide))⟩⟩,⟨⟨⟨Z172,(R (R (zp true [13,35] [16] 1 0 (by decide)) u78 78) u100 100),Z172,Z172⟩,⟨(R Z1063 u23 23),(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z2046,(R (zp false [15,30] [40] 0 0 (by decide)) u16 16),Z2046,Z2046⟩,⟨Z3067,(R (R (zp false [15,29,57] [] 0 0 (by decide)) u16 16) u94 94),Z3067,Z3067⟩⟩,⟨⟨Z359,(zp true [28,31] [32] 0 1 (by decide)),Z359,Z359⟩,⟨(R (R Z1225 u23 23) u56 56),(R (R (zp true [14,35,47] [] 0 0 (by decide)) u100 100) u112 112),(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z3375,(R (R (zp false [20,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z3375,Z3375⟩⟩,⟨⟨Z559,(zp true [7,14,59] [] 0 0 (by decide)),Z559,Z559⟩,⟨Z1506,(R (zp true [21,35,59] [] 0 0 (by decide)) u100 100),Z1506,Z1506⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [5,6,23] [] 0 0 (by decide)) u88 88),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 28 1 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [11,19,59] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R (R (R (R Z1677 u88 88) u92 92) u94 94) u128 128),(R (zp true [35,41,62] [] 0 0 (by decide)) u100 100),(R (R (R (R Z1677 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1677 u88 88) u92 92) u94 94) u128 128)⟩,⟨(R (R Z2811 u23 23) u56 56),(zp false [5,33,53] [] 0 0 (by decide)),(R (R Z2811 u23 23) u56 56),(R (R Z2811 u23 23) u56 56)⟩,(m.conC 3 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
