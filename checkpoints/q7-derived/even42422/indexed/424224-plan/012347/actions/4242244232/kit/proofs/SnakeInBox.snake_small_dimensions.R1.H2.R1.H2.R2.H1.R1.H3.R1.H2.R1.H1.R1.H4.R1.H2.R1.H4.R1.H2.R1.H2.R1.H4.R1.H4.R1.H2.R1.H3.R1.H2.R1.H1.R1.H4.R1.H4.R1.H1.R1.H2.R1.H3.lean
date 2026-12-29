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
private def s25088 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 13421544225816) (lf 3589) (lf 3589)) (node (lf 10280713976038404) (lf 8951420279105566) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 102023) (lf 9776970865676) (lf 102023) (lf 102023)) (lf 62511312)) (node (node (lf 20573393541) (lf 14594749278262) (lf 20573393541) (lf 20573393541)) (node (lf 61699755) (lf 8951423500331062) (lf 61699755) (lf 61699755)) (node (lf 108179) (lf 8599299261767692) (lf 108179) (lf 108179)) (lf 65918651)) (node (node (lf 9575649051678728) (lf 8737288508952592) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 63796915) (lf 14523737596942) (lf 63796915) (lf 63796915)) (node (lf 25475669) (lf 16377276031012) (lf 25475669) (lf 25475669)) (lf 210207)) (node (node (lf 14864921996436) (lf 17475986537500) (lf 14864921996436) (lf 14864921996436)) (node (lf 21723960603692) (lf 16246163167282) (lf 21723960603692) (lf 21723960603692)) (node (lf 27037223) (lf 16244131530812) (lf 27037223) (lf 27037223)) (lf 210267))) (node (node (node (lf 99979) (lf 26217568284) (lf 99979) (lf 99979)) (node (lf 24606232199) (lf 8738253802859560) (lf 24606232199) (lf 24606232199)) (node (lf 15971964259464) (lf 14315162738700) (lf 15971964259464) (lf 15971964259464)) (lf 64349909)) (node (node (lf 53287563) (lf 17480968371258) (lf 53287563) (lf 53287563)) (node (lf 8200149517) (lf 7473268886903872) (lf 8200149517) (lf 8200149517)) (node (lf 60951) (lf 16236883769358) (lf 60951) (lf 60951)) (lf 17556546632894)) (node (node (lf 14313150027912) (lf 7894512839983120) (lf 14313150027912) (lf 14313150027912)) (node (lf 5588619149531696150) (lf 16383594257428) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 114335) (lf 22295900198) (lf 114335) (lf 114335)) (lf 208167)) (node (node (lf 8194894349) (lf 17477865592860) (lf 8194894349) (lf 8194894349)) (node (lf 34276212411) (lf 31999188028) (lf 34276212411) (lf 34276212411)) (lf 61197993) (lf 199017))) (node (node (node (lf 43324037) (lf 13426109218846) (lf 43324037) (lf 43324037)) (node (lf 14103629321) (lf 7471616935095340) (lf 14103629321) (lf 14103629321)) (node (lf 106063) (lf 11701116228620) (lf 106063) (lf 106063)) (lf 65400503)) (node (node (lf 19364385924) (lf 17070935568468) (lf 19364385924) (lf 19364385924)) (node (lf 44912271) (lf 8952252160589908) (lf 44912271) (lf 44912271)) (node (lf 31765077) (lf 22858987562) (lf 31765077) (lf 31765077)) (lf 209815)) (node (node (lf 9716662896962052) (lf 6063277284020248) (lf 9716662896962052) (lf 9716662896962052)) (node (lf 16255315497) (lf 16246159497252) (lf 16255315497) (lf 16255315497)) (node (lf 6381115388755739682) (lf 16790399770666) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 210231)) (node (node (lf 7821947101064334) (lf 15421642156060) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 66944671) (lf 7328125834763272) (lf 66944671) (lf 66944671)) (lf 61707947) (lf 205173))) (node (node (node (lf 39654023) (lf 13424770706476) (lf 39654023) (lf 39654023)) (node (lf 31182900388) (lf 8740315924047916) (lf 31182900388) (lf 31182900388)) (node (lf 25469519) (lf 16374054805516) (lf 25469519) (lf 25469519)) (lf 33484826840)) (node (node (lf 41754251) (lf 11564209944592) (lf 41754251) (lf 41754251)) (node (lf 8737018385) (lf 16383591111688) (lf 8737018385) (lf 8737018385)) (node (lf 47643) (lf 11429459545124) (lf 47643) (lf 47643)) (lf 220433)) (node (node (lf 48050839) (lf 6768201681630232) (lf 48050839) (lf 48050839)) (node (lf 8471209515) (lf 28364535850) (lf 8471209515) (lf 8471209515)) (node (lf 30722597) (lf 31165806640) (lf 30722597) (lf 30722597)) (lf 204101)) (node (node (lf 15414813339792) (lf 8948671500015646) (lf 15414813339792) (lf 15414813339792)) (node (lf 50691232) (lf 18269368328) (lf 50691232) (lf 50691232)) (lf 62772943) (lf 13420736819216)))) (node (node (node (node (lf 9739) (lf 13425302336536) (lf 9739) (lf 9739)) (node (lf 60117669) (lf 6415398032922664) (lf 60117669) (lf 60117669)) (node (lf 54890121) (lf 5780426305054732) (lf 54890121) (lf 54890121)) (lf 30729779)) (node (node (lf 22722978441) (lf 17068650459190) (lf 22722978441) (lf 22722978441)) (node (lf 8200149547) (lf 7261199774810170) (lf 8200149547) (lf 8200149547)) (node (lf 6128983214411523092) (lf 11289068849166) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 65661164)) (node (node (lf 19499129481) (lf 7893138450438160) (lf 19499129481) (lf 19499129481)) (node (lf 64317093) (lf 16383592684558) (lf 64317093) (lf 64317093)) (node (lf 24422941) (lf 16239836557348) (lf 24422941) (lf 24422941)) (lf 218399)) (node (node (lf 79387) (lf 13216704909340) (lf 79387) (lf 79387)) (node (lf 8740697631) (lf 28369779768) (lf 8740697631) (lf 8740697631)) (node (lf 62770887) (lf 16386939738172) (lf 62770887) (lf 62770887)) (lf 207763))) (node (node (node (lf 3412485) (lf 25812566044) (lf 3412485) (lf 3412485)) (node (lf 31052353159) (lf 7261197358891048) (lf 31052353159) (lf 31052353159)) (node (lf 61710027) (lf 11288799365132) (lf 61710027) (lf 61710027)) (lf 127733)) (node (node (lf 7118946179815563) (lf 15419385626688) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 14645746213) (lf 7895893671979072) (lf 14645746213) (lf 14645746213)) (node (lf 111303) (lf 14315164835860) (lf 111303) (lf 111303)) (lf 33342017)) (node (node (lf 13380115) (lf 8740312165951504) (lf 13380115) (lf 13380115)) (node (lf 33201942195) (lf 31999213678) (lf 33201942195) (lf 33201942195)) (node (lf 15491736383696) (lf 14315952306214) (lf 15491736383696) (lf 15491736383696)) (lf 204075)) (node (node (lf 9998691925767180) (lf 15417615608860) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 50691743) (lf 16795922131006) (lf 50691743) (lf 50691743)) (lf 127721) (lf 207209))) (node (node (node (lf 51714693) (lf 15419376713758) (lf 51714693) (lf 51714693)) (node (lf 7661177353) (lf 6768204365984812) (lf 7661177353) (lf 7661177353)) (node (lf 14918915599) (lf 8174475453420556) (lf 14918915599) (lf 14918915599)) (lf 66973367)) (node (node (lf 23123270276) (lf 17484844941347) (lf 23123270276) (lf 23123270276)) (node (lf 62740111) (lf 14519709476872) (lf 62740111) (lf 62740111)) (node (lf 31765017) (lf 27959271472) (lf 31765017) (lf 31765017)) (lf 206089)) (node (node (lf 40184453) (lf 7470652178059288) (lf 40184453) (lf 40184453)) (node (lf 16257413657) (lf 28363485222) (lf 16257413657) (lf 16257413657)) (node (lf 120515) (lf 15965762910250) (lf 120515) (lf 120515)) (lf 205113)) (node (node (lf 7824008685366414) (lf 17484844941340) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 8740698673) (lf 5992631513925640) (lf 8740698673) (lf 8740698673)) (lf 121579) (lf 214393))) (node (node (node (lf 52252295) (lf 13426112888876) (lf 52252295) (lf 52252295)) (node (lf 87595) (lf 8953896059334700) (lf 87595) (lf 87595)) (node (lf 107215) (lf 13075507343372) (lf 107215) (lf 107215)) (lf 128635)) (node (node (lf 74257) (lf 15412515321872) (lf 74257) (lf 74257)) (node (lf 20899323729936) (lf 15346491738124) (lf 20899323729936) (lf 20899323729936)) (node (lf 113363) (lf 11704337454116) (lf 113363) (lf 113363)) (lf 202005)) (node (node (lf 48049799) (lf 8738938850148376) (lf 48049799) (lf 48049799)) (node (lf 25684698779) (lf 15971283161130) (lf 25684698779) (lf 25684698779)) (node (lf 61196997) (lf 14319173532720) (lf 61196997) (lf 61196997)) (lf 215373)) (node (node (lf 18979) (lf 6768202486936606) (lf 18979) (lf 18979)) (node (lf 35395) (lf 14311925774344) (lf 35395) (lf 35395)) (lf 122599) (lf 11841665259536)))) (node (node (node (node (lf 75397) (lf 14594741413912) (lf 75397) (lf 75397)) (node (lf 85543) (lf 7470929203451944) (lf 85543) (lf 85543)) (node (lf 61180553) (lf 7328538688497676) (lf 61180553) (lf 61180553)) (lf 8813030826419378)) (node (node (lf 5921439234722948) (lf 13426116558906) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 6051088909) (lf 8950049647657018) (lf 6051088909) (lf 6051088909)) (node (lf 8600134121530516) (lf 11701385712654) (lf 8600134121530516) (lf 8600134121530516)) (lf 64084188)) (node (node (lf 28089589385) (lf 7893825645210640) (lf 28089589385) (lf 28089589385)) (node (lf 64054420) (lf 14523739169812) (lf 64054420) (lf 64054420)) (node (lf 113365) (lf 16239836559396) (lf 113365) (lf 113365)) (lf 202021)) (node (node (lf 15481371) (lf 17477328719900) (lf 15481371) (lf 15481371)) (node (lf 17062723103) (lf 31730751544) (lf 17062723103) (lf 17062723103)) (lf 8671741968485542) (lf 217441))) (node (node (node (lf 5511685) (lf 28505319452) (lf 5511685) (lf 5511685)) (node (lf 7661178405) (lf 8950047231737896) (lf 7661178405) (lf 7661178405)) (node (lf 28615237) (lf 8174063136557068) (lf 28615237) (lf 28615237)) (lf 125669)) (node (node (lf 6047408653) (lf 17480969944128) (lf 6047408653) (lf 6047408653)) (node (lf 31855040165) (lf 8952249476235328) (lf 31855040165) (lf 31855040165)) (node (lf 126675) (lf 11427313110036) (lf 126675) (lf 126675)) (lf 199555)) (node (node (lf 47000211) (lf 8953892301238288) (lf 47000211) (lf 47000211)) (node (lf 16930540709030) (lf 29973569572) (lf 16930540709030) (lf 16930540709030)) (node (lf 52837) (lf 12254897004586) (lf 52837) (lf 52837)) (lf 201009)) (node (node (lf 10069194215795726) (lf 15418152481820) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 25684700831) (lf 5850244757067784) (lf 25684700831) (lf 25684700831)) (lf 120427) (lf 203117))) (node (node (node (lf 69127) (lf 17480961031198) (lf 69127) (lf 69127)) (node (lf 14107828777) (lf 7261197895761964) (lf 14107828777) (lf 14107828777)) (node (lf 6020685853485730830) (lf 12250870472716) (lf 6020685853485730830) (lf 6020685853485730830)) (lf 16271600185)) (node (node (lf 9505142734590982) (lf 17488075881592) (lf 9505142734590982) (lf 9505142734590982)) (node (lf 62750351) (lf 14522662278152) (lf 62750351) (lf 62750351)) (node (lf 56994457) (lf 25543343164) (lf 56994457) (lf 56994457)) (lf 206093)) (node (node (lf 77335) (lf 6767239608948760) (lf 77335) (lf 77335)) (node (lf 10985779033821208) (lf 15971282112550) (lf 10985779033821208) (lf 10985779033821208)) (node (lf 28627557) (lf 23906509872) (lf 28627557) (lf 28627557)) (lf 198973)) (node (node (lf 25946308241) (lf 6766965536346142) (lf 25946308241) (lf 25946308241)) (node (lf 17071665) (lf 11425702497288) (lf 17071665) (lf 17071665)) (lf 121517) (lf 201607))) (node (node (node (lf 4757210232804084740) (lf 15419380383788) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 5372024290913567754) (lf 7472305472045110) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 115409) (lf 13075507345420) (lf 115409) (lf 115409)) (lf 130811)) (node (node (lf 6581132809) (lf 7892176377756688) (lf 6581132809) (lf 6581132809)) (node (lf 10770410849977362) (lf 18812270604) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 128735) (lf 8315216164049956) (lf 128735) (lf 128735)) (lf 213273)) (node (node (lf 9857674860046344) (lf 8740313239693336) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 17205419660442) (lf 58486832) (lf 17205419660442) (lf 17205419660442)) (node (lf 62245541) (lf 31165806648) (lf 62245541) (lf 62245541)) (lf 221519)) (node (node (lf 84643) (lf 8949633572697118) (lf 84643) (lf 84643)) (node (lf 100933) (lf 7331424369671176) (lf 100933) (lf 100933)) (lf 66969323) (lf 13216054804496)))) (node (node (node (node (lf 75399) (lf 17068642594840) (lf 75399) (lf 75399)) (node (lf 5299825683971458054) (lf 6556822717099048) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 15971964259524) (lf 12253578421260) (lf 15971964259524) (lf 15971964259524)) (lf 25579378755668)) (node (node (lf 11279883) (lf 15418170064954) (lf 11279883) (lf 11279883)) (node (lf 14641550861) (lf 8951424037201978) (lf 14641550861) (lf 14641550861)) (node (lf 45639) (lf 13075775778830) (lf 45639) (lf 45639)) (lf 6885977045520137278)) (node (node (lf 28093784717) (lf 7894100523119632) (lf 28093784717) (lf 28093784717)) (node (lf 7664854567) (lf 14526155098132) (lf 7664854567) (lf 7664854567)) (node (lf 48671) (lf 12254360133670) (lf 48671) (lf 48671)) (lf 197927)) (node (node (lf 49102491) (lf 14179318126620) (lf 49102491) (lf 49102491)) (node (lf 17062194719) (lf 28371355708) (lf 17062194719) (lf 17062194719)) (lf 24755145329704) (lf 197987))) (node (node (node (lf 18098693) (lf 34142485532) (lf 18098693) (lf 18098693)) (node (lf 6587436553) (lf 8952246255009832) (lf 6587436553) (lf 6587436553)) (node (lf 11687544482203660) (lf 11426239368204) (lf 11687544482203660) (lf 11687544482203660)) (lf 33353271)) (node (node (lf 4829408839209325572) (lf 17482447125582) (lf 4829408839209325572) (lf 4829408839209325572)) (node (lf 31720821924) (lf 8741145121177678) (lf 31720821924) (lf 31720821924)) (node (lf 126615) (lf 22053675044) (lf 126615) (lf 126615)) (lf 203659)) (node (node (lf 11416121877) (lf 15413589063704) (lf 11416121877) (lf 11416121877)) (node (lf 8739122729) (lf 14525353983012) (lf 8739122729) (lf 8739122729)) (node (lf 54887) (lf 14316489170986) (lf 54887) (lf 54887)) (lf 197939)) (node (node (lf 5155429569463331854) (lf 14594320924700) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 34275686047) (lf 7327988395808776) (lf 34275686047) (lf 34275686047)) (lf 29152811) (lf 218023))) (node (node (node (lf 10231303) (lf 15419379335208) (lf 10231303) (lf 10231303)) (node (lf 31317118629) (lf 8950047768608812) (lf 31317118629) (lf 31317118629)) (node (lf 8389164252632206) (lf 13487825772556) (lf 8389164252632206) (lf 8389164252632206)) (lf 31773241)) (node (node (lf 38084231) (lf 6765864145661968) (lf 38084231) (lf 38084231)) (node (lf 31993711758) (lf 14525346642952) (lf 31993711758) (lf 31993711758)) (node (lf 127705) (lf 31717382204) (lf 127705) (lf 127705)) (lf 206095)) (node (node (lf 14433815) (lf 8948670694709272) (lf 14433815) (lf 14433815)) (node (lf 16525326907) (lf 28364529706) (lf 16525326907) (lf 16525326907)) (node (lf 30726757) (lf 31703724080) (lf 30726757) (lf 30726757)) (lf 209815)) (node (node (lf 30241272465) (lf 6767240414255134) (lf 30241272465) (lf 30241272465)) (node (lf 17068593) (lf 7330049980126216) (lf 17068593) (lf 17068593)) (lf 25166254492750) (lf 219519))) (node (node (node (lf 22720877191) (lf 17480964701228) (lf 22720877191) (lf 22720877191)) (node (lf 61692587) (lf 8739904949361718) (lf 61692587) (lf 61692587)) (node (lf 43603) (lf 16236615333900) (lf 43603) (lf 43603)) (lf 66975475)) (node (node (lf 10876099081) (lf 6415119933788176) (lf 10876099081) (lf 10876099081)) (node (lf 49114803) (lf 14519711049742) (lf 49114803) (lf 49114803)) (node (lf 128715) (lf 22027460644) (lf 128715) (lf 128715)) (lf 212253)) (node (node (lf 21649238665) (lf 11840967949340) (lf 21649238665) (lf 21649238665)) (node (lf 8740173341) (lf 28366633010) (lf 8740173341) (lf 8740173341)) (node (lf 118375) (lf 14319173532732) (lf 118375) (lf 118375)) (lf 221525)) (node (node (lf 84517) (lf 8950045889560606) (lf 84517) (lf 84517)) (node (lf 15696546595972) (lf 8388192490790920) (lf 15696546595972) (lf 15696546595972)) (lf 62773969) (lf 15419373043728))))) (node (node (node (node (node (lf 5637) (lf 11841667356696) (lf 5637) (lf 5637)) (node (lf 10280714512909316) (lf 8741138678726686) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 60661447) (lf 9776971914252) (lf 60661447) (lf 60661447)) (lf 62509264)) (node (node (lf 22720877189) (lf 15417633194038) (lf 22720877189) (lf 22720877189)) (node (lf 8245948021818506) (lf 8741141899952182) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 109141) (lf 21512091662) (lf 109141) (lf 109141)) (lf 65923821)) (node (node (lf 9575653213215756) (lf 8948394743058448) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 32664022707) (lf 28357193742) (lf 32664022707) (lf 32664022707)) (node (lf 49757) (lf 16789594464292) (lf 49757) (lf 49757)) (lf 213279)) (node (node (lf 14863981684872) (lf 11842310131740) (lf 14863981684872) (lf 14863981684872)) (node (lf 21723960596508) (lf 16383602121778) (lf 21723960596508) (lf 21723960596508)) (node (lf 62771943) (lf 16245742149692) (lf 62771943) (lf 62771943)) (lf 212315))) (node (node (node (lf 99987) (lf 24470383644) (lf 99987) (lf 99987)) (node (lf 31052354215) (lf 6768203829113896) (lf 31052354215) (lf 31052354215)) (node (lf 15971964258440) (lf 15964430192652) (lf 15971964258440) (lf 15971964258440)) (lf 125683)) (node (node (lf 44899979) (lf 14182435036224) (lf 44899979) (lf 44899979)) (node (lf 14645748269) (lf 7895481355115584) (lf 14645748269) (lf 14645748269)) (node (lf 6165082517612825622) (lf 16374323247118) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 8989227831901374)) (node (node (lf 14315164081292) (lf 8738937776406544) (lf 14315164081292) (lf 14315164081292)) (node (lf 5588619561984085014) (lf 16795911120916) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 115297) (lf 15965226037286) (lf 115297) (lf 115297)) (lf 197931)) (node (node (lf 9996488740972556) (lf 12806265531420) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 50691767) (lf 32804497468) (lf 50691767) (lf 50691767)) (lf 65393381) (lf 201065))) (node (node (node (lf 51712645) (lf 14182426123294) (lf 51712645) (lf 51712645)) (node (lf 7663276581) (lf 7893829403307052) (lf 7663276581) (lf 7663276581)) (node (lf 10892383815) (lf 11701117277196) (lf 10892383815) (lf 10892383815)) (lf 66973427)) (node (node (lf 11839114384516) (lf 17483252431956) (lf 11839114384516) (lf 11839114384516)) (node (lf 62740135) (lf 8953901428043860) (lf 62740135) (lf 62740135)) (node (lf 23374361) (lf 41971760) (lf 23374361) (lf 23374361)) (lf 222127)) (node (node (lf 40184467) (lf 6415121007530008) (lf 40184467) (lf 40184467)) (node (lf 16255315481) (lf 16383598451748) (lf 16255315481) (lf 16255315481)) (node (lf 118501) (lf 22832771114) (lf 118501) (lf 118501)) (lf 214327)) (node (node (lf 7824008820896918) (lf 17070915889180) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 8950050334534814) (lf 7328538151626760) (lf 8950050334534814) (lf 8950050334534814)) (lf 8812479994762410) (lf 203659))) (node (node (node (lf 43848327) (lf 13217241782307) (lf 43848327) (lf 43848327)) (node (lf 15965644998792) (lf 8951422158153772) (lf 15965644998792) (lf 15965644998792)) (node (lf 21274129) (lf 16786373238796) (lf 21274129) (lf 21274129)) (lf 17144231350488)) (node (node (lf 41754247) (lf 11839088900112) (lf 41754247) (lf 41754247)) (node (lf 10700453749739536) (lf 21511579148) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 38427) (lf 11429460593700) (lf 38427) (lf 38427)) (lf 210195)) (node (node (lf 41758355) (lf 7894101596861464) (lf 41758355) (lf 41758355)) (node (lf 7932237339) (lf 29975148586) (lf 7932237339) (lf 7932237339)) (node (lf 26511909) (lf 31703726128) (lf 26511909) (lf 26511909)) (lf 209221)) (node (node (lf 15418974878872) (lf 7893827524258846) (lf 15418974878872) (lf 15418974878872)) (node (lf 50691232) (lf 14311925772296) (lf 50691232) (lf 50691232)) (lf 122603) (lf 21915252752)))) (node (node (node (node (lf 4650039322884967428) (lf 13216056901656) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 45435525) (lf 6556135522326568) (lf 45435525) (lf 45435525)) (node (lf 61181577) (lf 5991532539160588) (lf 61181577) (lf 61181577)) (lf 64875251)) (node (node (lf 40182409) (lf 17479217511478) (lf 40182409) (lf 40182409)) (node (lf 6588487181) (lf 7472306008916026) (lf 6588487181) (lf 6588487181)) (node (lf 32939281045) (lf 11426507803662) (lf 32939281045) (lf 32939281045)) (lf 65661148)) (node (node (lf 21647138445) (lf 8737563386861584) (lf 21647138445) (lf 21647138445)) (node (lf 64309909) (lf 14521860114452) (lf 64309909) (lf 64309909)) (node (lf 47645) (lf 13491047004196) (lf 47645) (lf 47645)) (lf 220447)) (node (node (lf 8141339) (lf 14591099686940) (lf 8141339) (lf 8141339)) (node (lf 17062723131) (lf 28371355704) (lf 17062723131) (lf 17062723131)) (lf 62770855) (lf 211297))) (node (node (node (lf 5509637) (lf 26222821404) (lf 5509637) (lf 5509637)) (node (lf 8104935117636742) (lf 7472303592996904) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 54367883) (lf 11288800413708) (lf 54367883) (lf 54367883)) (lf 65399525)) (node (node (lf 72205) (lf 17068242825280) (lf 72205) (lf 72205)) (node (lf 14641547789) (lf 8740318608402496) (lf 14641547789) (lf 14641547789)) (node (lf 126681) (lf 16789066016788) (lf 126681) (lf 126681)) (lf 31769153)) (node (node (lf 13383187) (lf 8951418400057360) (lf 13383187) (lf 13383187)) (node (lf 25683644055) (lf 14522132745252) (lf 25683644055) (lf 25683644055)) (node (lf 15491736383648) (lf 15965226039334) (lf 15491736383648) (lf 15491736383648)) (lf 207147)) (node (node (lf 5119330265992800268) (lf 17479207775260) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 66945727) (lf 15971293122640) (lf 66945727) (lf 66945727)) (lf 65393321) (lf 209257))) (node (node (node (lf 43330181) (lf 17064349200414) (lf 43330181) (lf 43330181)) (node (lf 14107824677) (lf 7894104281216044) (lf 14107824677) (lf 14107824677)) (node (lf 6020685853485732934) (lf 8315212942824460) (lf 6020685853485732934) (lf 6020685853485732934)) (lf 64868023)) (node (node (lf 73231) (lf 17484854656096) (lf 73231) (lf 73231)) (node (lf 50155151) (lf 28361953288) (lf 50155151) (lf 50155151)) (node (lf 59093717) (lf 41973816) (lf 59093717) (lf 59093717)) (lf 198925)) (node (node (lf 55915157) (lf 8737289582694424) (lf 55915157) (lf 55915157)) (node (lf 16255308313) (lf 28363487270) (lf 16255308313) (lf 16255308313)) (node (lf 124611) (lf 16240641865770) (lf 124611) (lf 124611)) (lf 207161)) (node (node (lf 21650813585) (lf 17488066179100) (lf 21650813585) (lf 21650813585)) (node (lf 17071677) (lf 11288260397064) (lf 17071677) (lf 17071677)) (lf 62248621) (lf 215971))) (node (node (node (lf 6977933276680327) (lf 14591657289772) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 10488934528992266) (lf 7894105623393334) (lf 10488934528992266) (lf 10488934528992266)) (node (lf 54894225) (lf 14312462643212) (lf 54894225) (lf 54894225)) (lf 33355371)) (node (node (lf 2285640201) (lf 17061789054992) (lf 2285640201) (lf 2285640201)) (node (lf 20899323727888) (lf 14522663326732) (lf 20899323727888) (lf 20899323727888)) (node (lf 113355) (lf 11704338502692) (lf 113355) (lf 113355)) (lf 206101)) (node (node (lf 6414433838244998) (lf 8950045084254232) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 13081846043802) (lf 16246161070122) (lf 13081846043802) (lf 13081846043802)) (node (lf 61196965) (lf 16383181627440) (lf 61196965) (lf 61196965)) (lf 210255)) (node (node (lf 20003) (lf 7471889933956126) (lf 20003) (lf 20003)) (node (lf 101059) (lf 15961199507464) (lf 101059) (lf 101059)) (lf 66969295) (lf 13423421184016)))) (node (node (node (node (lf 83589) (lf 15415080173592) (lf 83589) (lf 83589)) (node (lf 10347921624810502) (lf 7893141671663656) (lf 10347921624810502) (lf 10347921624810502)) (node (lf 61190865) (lf 11291505739788) (lf 61190865) (lf 61190865)) (lf 125557)) (node (node (lf 71179) (lf 14182433463354) (lf 71179) (lf 71179)) (node (lf 14641550885) (lf 8739905486232634) (lf 14641550885) (lf 14641550885)) (node (lf 8599858840176788) (lf 19074670606) (lf 8599858840176788) (lf 8599858840176788)) (lf 130687)) (node (node (lf 28093784719) (lf 8738250581634064) (lf 28093784719) (lf 28093784719)) (node (lf 64047252) (lf 28358766612) (lf 64047252) (lf 64047252)) (node (lf 49759) (lf 16377276037156) (lf 49759) (lf 49759)) (lf 204069)) (node (node (lf 15482395) (lf 12530044393500) (lf 15482395) (lf 15482395)) (node (lf 8471211551) (lf 31999188024) (lf 8471211551) (lf 8471211551)) (lf 119401) (lf 218465))) (node (node (node (lf 9705989) (lf 30115938332) (lf 9705989) (lf 9705989)) (node (lf 5513169417) (lf 7895478133890088) (lf 5513169417) (lf 5513169417)) (node (lf 21269005) (lf 8314800625960972) (lf 21269005) (lf 21269005)) (lf 125653)) (node (node (lf 7610893) (lf 14596229081166) (lf 7610893) (lf 7610893)) (node (lf 31855040141) (lf 8953898743689280) (lf 31855040141) (lf 31855040141)) (node (lf 108183) (lf 11702187873300) (lf 108183) (lf 108183)) (lf 199939)) (node (node (lf 7400970914441363) (lf 11565283686424) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 16930540709014) (lf 28362960932) (lf 16930540709014) (lf 16930540709014)) (node (lf 54885) (lf 22831718442) (lf 54885) (lf 54885)) (lf 203057)) (node (node (lf 10069198377858070) (lf 17067426214940) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 34275686071) (lf 5990982246471688) (lf 34275686071) (lf 34275686071)) (lf 29153899) (lf 209261))) (node (node (node (lf 3936775) (lf 13424769657896) (lf 3936775) (lf 3936775)) (node (lf 14105727497) (lf 7472304129867820) (lf 14105727497) (lf 14105727497)) (node (lf 28105873039) (lf 18805186572) (lf 28105873039) (lf 28105873039)) (lf 31779433)) (node (node (lf 21378702987) (lf 17488084270200) (lf 21378702987) (lf 21378702987)) (node (lf 31993713830) (lf 14523736024072) (lf 31993713830) (lf 31993713830)) (node (lf 115417) (lf 26348652604) (lf 115417) (lf 115417)) (lf 208141)) (node (node (lf 6565395) (lf 7470927055968280) (lf 6565395) (lf 6565395)) (node (lf 95803) (lf 16246160021542) (lf 95803) (lf 95803)) (node (lf 30724709) (lf 15757360) (lf 30724709) (lf 30724709)) (lf 199997)) (node (node (lf 30241275537) (lf 7892865451577374) (lf 30241275537) (lf 30241275537)) (node (lf 8740172337) (lf 7329775102217224) (lf 8740172337) (lf 8740172337)) (lf 62245549) (lf 213919))) (node (node (node (lf 9291425160367108) (lf 17065558470700) (lf 9291425160367108) (lf 9291425160367108)) (node (lf 10492234942923786) (lf 7894517940256822) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 59089553) (lf 13487825778700) (lf 59089553) (lf 59089553)) (lf 128755)) (node (node (lf 10876100105) (lf 8736601314180112) (lf 10876100105) (lf 10876100105)) (node (lf 10774259678340642) (lf 28356671500) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 108235) (lf 8385584908751908) (lf 108235) (lf 108235)) (lf 214297)) (node (node (lf 9857679021583380) (lf 8741137873420312) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 17205014647962) (lf 55343152) (lf 17205014647962) (lf 17205014647962)) (node (lf 64342725) (lf 31703726136) (lf 64342725) (lf 64342725)) (lf 211285)) (node (node (lf 85667) (lf 7472302250819614) (lf 85667) (lf 85667)) (node (lf 26520133) (lf 7331836686534664) (lf 26520133) (lf 26520133)) (lf 66969319) (lf 13426105548816)))) (node (node (node (node (lf 99975) (lf 17480959458328) (lf 99975) (lf 99975)) (node (lf 48059047) (lf 6767928951204904) (lf 48059047) (lf 48059047)) (node (lf 14871376267400) (lf 21511565324) (lf 14871376267400) (lf 14871376267400)) (lf 25579782195284)) (node (node (lf 37558923) (lf 15419384053818) (lf 37558923) (lf 37558923)) (node (lf 8200149541) (lf 8741142436823098) (lf 8200149541) (lf 8200149541)) (node (lf 45591) (lf 13075775780878) (lf 45591) (lf 45591)) (lf 17557085609182)) (node (node (lf 28093784713) (lf 8738525459543056) (lf 28093784713) (lf 28093784713)) (node (lf 8470687271) (lf 14527765717012) (lf 8470687271) (lf 8470687271)) (node (lf 115423) (lf 22294847526) (lf 115423) (lf 115423)) (lf 200999)) (node (node (lf 49100435) (lf 14591636559900) (lf 49100435) (lf 49100435)) (node (lf 25954186935) (lf 28374507580) (lf 25954186935) (lf 25954186935)) (lf 24755145328680) (lf 200035))) (node (node (node (lf 18106885) (lf 12528863702046) (lf 18106885) (lf 18106885)) (node (lf 14105727527) (lf 8953895522463784) (lf 14105727527) (lf 14105727527)) (node (lf 11688643993831436) (lf 8174200575511564) (lf 11688643993831436) (lf 11688643993831436)) (lf 65400563)) (node (node (lf 23257750155) (lf 15421659725908) (lf 23257750155) (lf 23257750155)) (node (lf 31720821900) (lf 8952251355283534) (lf 31720821900) (lf 31720821900)) (node (lf 8670640303869078) (lf 22053681188) (lf 8670640303869078) (lf 8670640303869078)) (lf 205711)) (node (node (lf 11416119813) (lf 6062590089247768) (lf 11416119813) (lf 11416119813)) (node (lf 8739122713) (lf 14526159292452) (lf 8739122713) (lf 8739122713)) (node (lf 58983) (lf 15965762904106) (lf 58983) (lf 58983)) (lf 199987)) (node (node (lf 21650812559) (lf 15418957791260) (lf 21650812559) (lf 21650812559)) (node (lf 50163359) (lf 8172413332232200) (lf 50163359) (lf 50163359)) (lf 62773995) (lf 199029))) (node (node (node (lf 10235399) (lf 17065021599784) (lf 10235399) (lf 10235399)) (node (lf 31317118601) (lf 7895478670761004) (lf 31317118601) (lf 31317118601)) (node (lf 8389164252630158) (lf 14312462639116) (lf 8389164252630158) (lf 8389164252630158)) (lf 6777679273082794040)) (node (node (lf 41755279) (lf 7891764060893200) (lf 41755279) (lf 41755279)) (node (lf 8737020457) (lf 14527762571272) (lf 8737020457) (lf 8737020457)) (node (lf 111257) (lf 32791128124) (lf 111257) (lf 111257)) (lf 208143)) (node (node (lf 40185491) (lf 6767926803721240) (lf 40185491) (lf 40185491)) (node (lf 8202774059) (lf 29975142442) (lf 8202774059) (lf 8202774059)) (node (lf 28625477) (lf 25517652016) (lf 28625477) (lf 28625477)) (lf 211265)) (node (node (lf 30249665177) (lf 7259821627168798) (lf 30249665177) (lf 30249665177)) (node (lf 11263474171670576) (lf 18269364232) (lf 11263474171670576) (lf 11263474171670576)) (lf 25168269071438) (lf 221567))) (node (node (node (lf 22722974343) (lf 13425310200886) (lf 22722974343) (lf 22722974343)) (node (lf 25144153739) (lf 8951011183467574) (lf 25144153739) (lf 25144153739)) (node (lf 109267) (lf 16374054811660) (lf 109267) (lf 109267)) (lf 66975467)) (node (node (lf 10884489741) (lf 6766963657297936) (lf 10884489741) (lf 10884489741)) (node (lf 48064147) (lf 29972569102) (lf 48064147) (lf 48064147)) (node (lf 128667) (lf 14315683864612) (lf 128667) (lf 128667)) (lf 215325)) (node (node (lf 29167530645) (lf 13215362726940) (lf 29167530645) (lf 29167530645)) (node (lf 8202770973) (lf 14525357653042) (lf 8202770973) (lf 8202770973)) (node (lf 29151847) (lf 16243326221372) (lf 29151847) (lf 29151847)) (lf 210263)) (node (node (lf 10276865685341188) (lf 8739901728136222) (lf 10276865685341188) (lf 10276865685341188)) (node (lf 101959) (lf 8599298724896776) (lf 101959) (lf 101959)) (lf 62771921) (lf 17068640497680))))) (node (node (node (node (node (lf 5639) (lf 13423423281176) (lf 5639) (lf 5639)) (node (lf 45437605) (lf 8952244912832542) (lf 45437605) (lf 45437605)) (node (lf 54365831) (lf 7328126371634188) (lf 54365831) (lf 54365831)) (lf 61984976)) (node (node (lf 22722974341) (lf 15419383005238) (lf 22722974341) (lf 22722974341)) (node (lf 88621) (lf 8952248134058038) (lf 88621) (lf 88621)) (node (lf 15725791765) (lf 5992632319232014) (lf 15725791765) (lf 15725791765)) (lf 64346845)) (node (node (lf 9575653213215752) (lf 6415394811697168) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 8527424342803602) (lf 28357195790) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 25475613) (lf 22027464740) (lf 25475613) (lf 25475613)) (lf 215327)) (node (node (lf 14864921996424) (lf 12529507520540) (lf 14864921996424) (lf 14864921996424)) (node (lf 97855) (lf 55343160) (lf 97855) (lf 97855)) (node (lf 64869095) (lf 16248963387452) (lf 64869095) (lf 64869095)) (lf 215387))) (node (node (node (lf 6836920372497540) (lf 26220194844) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 48057991) (lf 7894103744345128) (lf 48057991) (lf 48057991)) (node (lf 104011) (lf 5992632050796556) (lf 104011) (lf 104011)) (lf 65399525)) (node (node (lf 44906123) (lf 14594751899712) (lf 44906123) (lf 44906123)) (node (lf 14642600461) (lf 8739906291539008) (lf 14642600461) (lf 14642600461)) (node (lf 111315) (lf 21513664532) (lf 111315) (lf 111315)) (lf 33354337)) (node (node (lf 14315164081288) (lf 8950044010512400) (lf 14315164081288) (lf 14315164081288)) (node (lf 25683650215) (lf 28364587050) (lf 25683650215) (lf 25683650215)) (node (lf 12391577405141072) (lf 13078997006374) (lf 12391577405141072) (lf 12391577405141072)) (lf 199979)) (node (node (lf 9998687764228108) (lf 13218583964700) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 25954184863) (lf 15971288404030) (lf 25954184863) (lf 25954184863)) (lf 119525) (lf 202089))) (node (node (node (lf 39131781) (lf 14594742986782) (lf 39131781) (lf 39131781)) (node (lf 6587435529) (lf 8738254339730476) (lf 6587435529) (lf 6587435529)) (node (lf 14919441935) (lf 6907838048785420) (lf 14919441935) (lf 14919441935)) (lf 64874167)) (node (node (lf 23123270282) (lf 17072537792608) (lf 23123270282) (lf 23123270282)) (node (lf 50157199) (lf 8953903038656608) (lf 50157199) (lf 50157199)) (node (lf 31769177) (lf 41973808) (lf 31769177) (lf 31769177)) (lf 198921)) (node (node (lf 28628560531) (lf 6555858496933912) (lf 28628560531) (lf 28628560531)) (node (lf 8739115545) (lf 14522670142502) (lf 8739115545) (lf 8739115545)) (node (lf 117443) (lf 13491852310570) (lf 117443) (lf 117443)) (lf 198969)) (node (node (lf 7824008820896910) (lf 17483234322460) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 98881) (lf 21510518792) (lf 98881) (lf 98881)) (lf 121453) (lf 211321))) (node (node (node (lf 43851399) (lf 13217267744812) (lf 43851399) (lf 43851399)) (node (lf 31182900360) (lf 8741140557774892) (lf 31182900360) (lf 31182900360)) (node (lf 13040393745) (lf 12250873095180) (lf 13040393745) (lf 13040393745)) (lf 33484820696)) (node (node (lf 54345359) (lf 12801165244432) (lf 54345359) (lf 54345359)) (node (lf 20899323729960) (lf 29972568076) (lf 20899323729960) (lf 20899323729960)) (node (lf 6237280849675981850) (lf 8174203796737060) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 198933)) (node (node (lf 41758343) (lf 7472301445513240) (lf 41758343) (lf 41758343)) (node (lf 5660817894048289818) (lf 14525355555882) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 62247653) (lf 31972685872) (lf 62247653) (lf 62247653)) (lf 211277)) (node (node (lf 15418974878864) (lf 8738252460682270) (lf 15418974878864) (lf 15418974878864)) (node (lf 50691232) (lf 13074970474504) (lf 50691232) (lf 50691232)) (lf 66969319) (lf 13421542128656)))) (node (node (node (node (lf 69253) (lf 13426107645976) (lf 69253) (lf 69253)) (node (lf 60119717) (lf 6767241756432424) (lf 60119717) (lf 60119717)) (node (lf 61186757) (lf 10189285632012) (lf 61186757) (lf 61186757)) (lf 64349875)) (node (node (lf 44376713) (lf 17480967322678) (lf 44376713) (lf 44376713)) (node (lf 14642600491) (lf 7894518477127738) (lf 14642600491) (lf 14642600491)) (node (lf 8600134121530564) (lf 6696457205206030) (lf 8600134121530564) (lf 8600134121530564)) (lf 65657052)) (node (node (lf 28089589389) (lf 8948669620967440) (lf 28089589389) (lf 28089589389)) (node (lf 46745748) (lf 14522128550932) (lf 46745748) (lf 46745748)) (node (lf 59095765) (lf 14315683870756) (lf 59095765) (lf 59095765)) (lf 198949)) (node (node (lf 7616019) (lf 15415736553500) (lf 7616019) (lf 7616019)) (node (lf 8740695583) (lf 28374507576) (lf 8740695583) (lf 8740695583)) (lf 64868007) (lf 213345))) (node (node (node (lf 9703941) (lf 27700010012) (lf 9703941) (lf 9703941)) (node (lf 86569) (lf 7894516061208616) (lf 86569) (lf 86569)) (node (lf 19696141) (lf 6696319497816076) (lf 19696141) (lf 19696141)) (lf 65399509)) (node (node (lf 6047406603) (lf 17068653080640) (lf 6047406603) (lf 6047406603)) (node (lf 14645746189) (lf 8951424842508352) (lf 14645746189) (lf 14645746189)) (node (lf 111255) (lf 5992633124538388) (lf 111255) (lf 111255)) (lf 51571114048)) (node (node (lf 4938833749578622995) (lf 8741136799678480) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 33201942183) (lf 14522669618212) (lf 33201942183) (lf 33201942183)) (node (lf 15491736379552) (lf 16240104994854) (lf 15491736379552) (lf 15491736379552)) (lf 208171)) (node (node (lf 9998691925764108) (lf 13219120837660) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 34276212383) (lf 16795926849616) (lf 34276212383) (lf 34276212383)) (lf 119465) (lf 199021))) (node (node (node (lf 51718789) (lf 17068644167710) (lf 51718789) (lf 51718789)) (node (lf 14103628297) (lf 8738529217639468) (lf 14103628297) (lf 14103628297)) (node (lf 6020121941324106766) (lf 8385581687526412) (lf 6020121941324106766) (lf 6020121941324106766)) (lf 8953906156129462)) (node (node (lf 10607664647) (lf 17484844941379) (lf 10607664647) (lf 10607664647)) (node (lf 62750375) (lf 14521856968712) (lf 62750375) (lf 62750375)) (node (lf 111317) (lf 25543343160) (lf 111317) (lf 111317)) (lf 199949)) (node (node (lf 55913093) (lf 6415395885439000) (lf 55913093) (lf 55913093)) (node (lf 10981929802813464) (lf 14525354507302) (lf 10981929802813464) (lf 10981929802813464)) (node (lf 100003) (lf 16378081343530) (lf 100003) (lf 100003)) (lf 208185)) (node (node (lf 25946308249) (lf 6063278089326622) (lf 25946308249) (lf 25946308249)) (node (lf 8740696625) (lf 11288263542792) (lf 8740696625) (lf 8740696625)) (lf 121573) (lf 219513))) (node (node (node (lf 70153) (lf 14594746656812) (lf 70153) (lf 70153)) (node (lf 10492234943190562) (lf 8738530559816758) (lf 10492234943190562) (lf 10492234943190562)) (node (lf 59089615) (lf 16236615331852) (lf 59089615) (lf 59089615)) (lf 33355323)) (node (node (lf 6581132813) (lf 17474107488272) (lf 6581132813) (lf 6581132813)) (node (lf 10700453749739536) (lf 28356665356) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 128733) (lf 7330053738222628) (lf 128733) (lf 128733)) (lf 208149)) (node (node (lf 78361) (lf 8739900922829848) (lf 78361) (lf 78361)) (node (lf 17205419664554) (lf 16383600024618) (lf 17205419664554) (lf 17205419664554)) (node (lf 64346853) (lf 26324531256) (lf 64346853) (lf 64346853)) (lf 213327)) (node (node (lf 22051) (lf 7894102402167838) (lf 22051) (lf 22051)) (node (lf 102083) (lf 16236078462984) (lf 102083) (lf 102083)) (lf 130799) (lf 12528860032016)))) (node (node (node (node (lf 99973) (lf 15419375140888) (lf 99973) (lf 99973)) (node (lf 10351222039006754) (lf 8737566608087080) (lf 10351222039006754) (lf 10351222039006754)) (node (lf 61186697) (lf 11703822603276) (lf 61186697) (lf 61186697)) (lf 16271074901)) (node (node (lf 3938827) (lf 14593536337978) (lf 3938827) (lf 3938827)) (node (lf 8199099917) (lf 7895892866672698) (lf 8199099917) (lf 8199099917)) (node (lf 8600133718083732) (lf 14312731074574) (lf 8600133718083732) (lf 8600133718083732)) (lf 33355375)) (node (node (lf 21647137417) (lf 8949356815739920) (lf 21647137417) (lf 21647137417)) (node (lf 93751) (lf 28358768660) (lf 93751) (lf 93751)) (node (lf 48719) (lf 11704603792422) (lf 48719) (lf 48719)) (lf 207141)) (node (node (lf 41760403) (lf 12804923349020) (lf 41760403) (lf 41760403)) (node (lf 17062196791) (lf 32804497464) (lf 17062196791) (lf 17062196791)) (lf 12674634408839208) (lf 220075))) (node (node (node (lf 18094597) (lf 33328787484) (lf 18094597) (lf 18094597)) (node (lf 14103629349) (lf 7895890450753576) (lf 14103629349) (lf 14103629349)) (node (lf 28615181) (lf 5992769489751052) (lf 28615181) (lf 28615181)) (lf 33354359)) (node (node (lf 11805197) (lf 15420862808142) (lf 11805197) (lf 11805197)) (node (lf 31855037069) (lf 7895895551027278) (lf 31855037069) (lf 31855037069)) (node (lf 126663) (lf 11702191019028) (lf 126663) (lf 126663)) (lf 201607)) (node (node (lf 76309) (lf 11840162641944) (lf 76309) (lf 76309)) (node (lf 16929599868054) (lf 28362962980) (lf 16929599868054) (lf 16929599868054)) (node (lf 58981) (lf 22832767018) (lf 58981) (lf 58981)) (lf 207153)) (node (node (lf 10069198377858062) (lf 17479744648220) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 50165407) (lf 9638992943112) (lf 50165407) (lf 50165407)) (lf 28628523) (lf 205711))) (node (node (node (lf 10228231) (lf 13426111840296) (lf 10228231) (lf 10228231)) (node (lf 14107824649) (lf 7894516598079532) (lf 14107824649) (lf 14107824649)) (node (lf 8389164252632262) (lf 18806235148) (lf 8389164252632262) (lf 8389164252632262)) (lf 31779385)) (node (node (lf 38084235) (lf 10464695169040) (lf 38084235) (lf 38084235)) (node (lf 31988468878) (lf 28355620872) (lf 31988468878) (lf 31988468878)) (node (lf 65389273) (lf 27959271484) (lf 65389273) (lf 65389273)) (lf 197903)) (node (node (lf 8139287) (lf 7893139524179992) (lf 8139287) (lf 8139287)) (node (lf 8471737907) (lf 16383598976038) (lf 8471737907) (lf 8471737907)) (node (lf 27576901) (lf 25517649968) (lf 27576901) (lf 27576901)) (lf 203069)) (node (node (lf 30249665183) (lf 8948396622106654) (lf 30249665183) (lf 30249665183)) (node (lf 17070649) (lf 11700577260552) (lf 17070649) (lf 17070649)) (lf 122479) (lf 210303))) (node (node (node (lf 9291426234108932) (lf 17068647837740) (lf 9291426234108932) (lf 9291426234108932)) (node (lf 49109675) (lf 8738942876680246) (lf 49109675) (lf 49109675)) (node (lf 107153) (lf 14312462645260) (lf 107153) (lf 107153)) (lf 128747)) (node (node (lf 10884489743) (lf 8947707548285968) (lf 10884489743) (lf 10884489743)) (node (lf 10774259140674578) (lf 18815416332) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 128723) (lf 12254091698212) (lf 128723) (lf 128723)) (lf 220441)) (node (node (lf 9857679021583368) (lf 8952244107526168) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 8809174868251802) (lf 58488880) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 64342693) (lf 31972685880) (lf 64342693) (lf 64342693)) (lf 212309)) (node (node (lf 87715) (lf 7894514719031326) (lf 87715) (lf 87715)) (node (lf 22317573) (lf 8177086256685064) (lf 22317573) (lf 22317573)) (lf 66969295) (lf 14590444349456)))) (node (node (node (node (lf 75403) (lf 26213891100) (lf 75403) (lf 75403)) (node (lf 44387975) (lf 7471616398224424) (lf 44387975) (lf 44387975)) (node (lf 15970887895176) (lf 21511567372) (lf 15970887895176) (lf 15970887895176)) (lf 65399539)) (node (node (lf 40704651) (lf 17067437518906) (lf 40704651) (lf 40704651)) (node (lf 6588484109) (lf 8952248670928954) (lf 6588484109) (lf 6588484109)) (node (lf 42567) (lf 13488094214158) (lf 42567) (lf 42567)) (lf 17557085600958)) (node (node (lf 11014615144584) (lf 8949631693648912) (lf 11014615144584) (lf 11014615144584)) (node (lf 15986880039) (lf 15971277393940) (lf 15986880039) (lf 15986880039)) (node (lf 114383) (lf 22295896102) (lf 114383) (lf 114383)) (lf 202023)) (node (node (lf 49100427) (lf 15416273426460) (lf 49100427) (lf 49100427)) (node (lf 50691771) (lf 31193878588) (lf 50691771) (lf 50691771)) (lf 65393383) (lf 202083))) (node (node (node (lf 37032581) (lf 13424767036446) (lf 37032581) (lf 37032581)) (node (lf 7661178377) (lf 6556823253969964) (lf 7661178377) (lf 7661178377)) (node (lf 11688645606020108) (lf 11701114131468) (lf 11688645606020108) (lf 11688645606020108)) (lf 66974455)) (node (node (lf 23257750149) (lf 15421668114516) (lf 23257750149) (lf 23257750149)) (node (lf 31720818828) (lf 8953900622737486) (lf 31720818828) (lf 31720818828)) (node (lf 111193) (lf 22322116646) (lf 111193) (lf 111193)) (lf 206083)) (node (node (lf 9712814068605956) (lf 7892177451498520) (lf 9712814068605956) (lf 9712814068605956)) (node (lf 16257413687) (lf 14527769911332) (lf 16257413687) (lf 16257413687)) (node (lf 58987) (lf 16240641859626) (lf 58987) (lf 58987)) (lf 202035)) (node (node (lf 25677872783) (lf 17068231524380) (lf 25677872783) (lf 25677872783)) (node (lf 66944695) (lf 9776431897608) (lf 66944695) (lf 66944695)) (lf 62248619) (lf 200053))) (node (node (node (lf 18632199) (lf 17068646789160) (lf 18632199) (lf 18632199)) (node (lf 31317117577) (lf 8739903607184428) (lf 31317117577) (lf 31317117577)) (node (lf 8389164117101710) (lf 15961736372236) (lf 8389164117101710) (lf 8389164117101710)) (lf 17144231350488)) (node (node (lf 27824824975) (lf 8947295231422480) (lf 27824824975) (lf 27824824975)) (node (lf 6588486161) (lf 15971274248200) (lf 6588486161) (lf 6588486161)) (node (lf 65385113) (lf 5992772710976548) (lf 65385113) (lf 65385113)) (lf 211217)) (node (node (lf 41759383) (lf 7893826718952472) (lf 41759383) (lf 41759383)) (node (lf 8202774043) (lf 14523744937002) (lf 8202774043) (lf 8202774043)) (node (lf 28625445) (lf 26324531248) (lf 28625445) (lf 28625445)) (lf 213313)) (node (node (lf 30249665169) (lf 7893140329486366) (lf 30249665169) (lf 30249665169)) (node (lf 50691232) (lf 14311925768200) (lf 50691232) (lf 50691232)) (lf 25168269069390) (lf 205185))) (node (node (node (lf 40178311) (lf 13426115510326) (lf 40178311) (lf 40178311)) (node (lf 31590275755) (lf 7895892329801782) (lf 31590275755) (lf 31590275755)) (node (lf 108227) (lf 16786373244940) (lf 108227) (lf 108227)) (lf 66975419)) (node (node (lf 10884489737) (lf 7259544870211600) (lf 10884489737) (lf 10884489737)) (node (lf 63794867) (lf 14521858541582) (lf 63794867) (lf 63794867)) (node (lf 8811378329097370) (lf 15964957597732) (lf 8811378329097370) (lf 8811378329097370)) (lf 217373)) (node (node (lf 11015690987656) (lf 15414394371100) (lf 11015690987656) (lf 11015690987656)) (node (lf 8740166173) (lf 14527773581362) (lf 8740166173) (lf 8740166173)) (node (lf 27577895) (lf 16380765699132) (lf 27577895) (lf 27577895)) (lf 214359)) (node (node (lf 10280714513697314) (lf 7895889108576286) (lf 10280714513697314) (lf 10280714513697314)) (node (lf 106183) (lf 11014211902476) (lf 106183) (lf 106183)) (lf 62247633) (lf 17480957361168))))) (node (node (node (node (node (lf 9735) (lf 13424765463576) (lf 9735) (lf 9735)) (node (lf 44386949) (lf 8953894180286494) (lf 44386949) (lf 44386949)) (node (lf 61186759) (lf 11015017211916) (lf 61186759) (lf 61186759)) (lf 124531)) (node (node (lf 40178309) (lf 17066900647990) (lf 40178309) (lf 40178309)) (node (lf 6588487205) (lf 8953897401511990) (lf 6588487205) (lf 6588487205)) (node (lf 6128138514200037396) (lf 11289065703438) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 33618516188)) (node (node (lf 9575653213214728) (lf 6767238535206928) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 47008405) (lf 14525348215822) (lf 47008405) (lf 47008405)) (node (lf 47701) (lf 15964957601828) (lf 47701) (lf 47701)) (lf 217375)) (node (node (lf 14864921995400) (lf 12804386476060) (lf 14864921995400) (lf 14864921995400)) (node (lf 8740697655) (lf 58488888) (lf 8740697655) (lf 8740697655)) (node (lf 61197991) (lf 16798721298492) (lf 61197991) (lf 61197991)) (lf 221531))) (node (node (node (lf 68101) (lf 26221245468) (lf 68101) (lf 68101)) (node (lf 60649127) (lf 8738528680768552) (lf 60649127) (lf 60649127)) (node (lf 40523) (lf 11288797267980) (lf 40523) (lf 40523)) (lf 65399509)) (node (node (lf 53302923) (lf 15418975371328) (lf 53302923) (lf 53302923)) (node (lf 8199096845) (lf 8951012525644864) (lf 8199096845) (lf 8199096845)) (node (lf 114393) (lf 13078214245396) (lf 114393) (lf 114393)) (lf 33354305)) (node (node (lf 14315164080264) (lf 7895887229528080) (lf 14315164080264) (lf 14315164080264)) (node (lf 25683650199) (lf 25543353918) (lf 25683650199) (lf 25683650199)) (node (lf 30257029793) (lf 13491315439654) (lf 30257029793) (lf 30257029793)) (lf 203051)) (node (node (lf 9998691925767188) (lf 14592978742300) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 34276212407) (lf 16383605267518) (lf 34276212407) (lf 34276212407)) (lf 61196969) (lf 204137))) (node (node (node (lf 43326085) (lf 15415081746462) (lf 43326085) (lf 43326085)) (node (lf 14105727525) (lf 8949360573836332) (lf 14105727525) (lf 14105727525)) (node (lf 14918915655) (lf 7330050516997132) (lf 14918915655) (lf 14918915655)) (lf 66973415)) (node (node (lf 23122482308) (lf 17072546181216) (lf 23122482308) (lf 23122482308)) (node (lf 62750379) (lf 14518904167432) (lf 62750379) (lf 62750379)) (node (lf 25473561) (lf 25543343152) (lf 25473561) (lf 25473561)) (lf 201993)) (node (node (lf 55913107) (lf 6766964731039768) (lf 55913107) (lf 55913107)) (node (lf 16257413673) (lf 14523743888422) (lf 16257413673) (lf 16257413673)) (node (lf 118467) (lf 14316489177130) (lf 118467) (lf 118467)) (lf 201017)) (node (node (lf 7824008820894862) (lf 17072526508060) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 8740698681) (lf 14315161690120) (lf 8740698681) (lf 8740698681)) (lf 25028547102764) (lf 213369))) (node (node (node (lf 43855495) (lf 13217242578988) (lf 43855495) (lf 43855495)) (node (lf 31182899336) (lf 8952246791880748) (lf 31182899336) (lf 31182899336)) (node (lf 25469457) (lf 18806239244) (lf 25469457) (lf 25469457)) (lf 33484296408)) (node (node (lf 7258857692533894) (lf 13213483677712) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 20897309151248) (lf 14521858017292) (lf 20897309151248) (lf 20897309151248)) (node (lf 114397) (lf 11704335356964) (lf 114397) (lf 114397)) (lf 199957)) (node (node (lf 48053911) (lf 7894513913724952) (lf 48053911) (lf 48053911)) (node (lf 25684698795) (lf 14526160865322) (lf 25684698795) (lf 25684698795)) (node (lf 64344805) (lf 32779565104) (lf 64344805) (lf 64344805)) (lf 212301)) (node (node (lf 15418974875792) (lf 8949358694788126) (lf 15418974875792) (lf 15418974875792)) (node (lf 98976) (lf 13487288907784) (lf 98976) (lf 98976)) (lf 62770895) (lf 13422884311056)))) (node (node (node (node (lf 71301) (lf 14182424550424) (lf 71301) (lf 71301)) (node (lf 8033879178167428) (lf 7259822969346088) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 54889097) (lf 10189288777740) (lf 54889097) (lf 54889097)) (lf 64874163)) (node (node (lf 44380809) (lf 13219146793018) (lf 44380809) (lf 44380809)) (node (lf 8199099941) (lf 8738943413551162) (lf 8199099941) (lf 8199099941)) (node (lf 7755433910044820) (lf 11701382566926) (lf 7755433910044820) (lf 7755433910044820)) (lf 33618516188)) (node (node (lf 21647138441) (lf 6767925729979408) (lf 21647138441) (lf 21647138441)) (node (lf 64054436) (lf 14522665423892) (lf 64054436) (lf 64054436)) (node (lf 115421) (lf 15964957603876) (lf 115421) (lf 115421)) (lf 199973)) (node (node (lf 7616011) (lf 17065010286620) (lf 7616011) (lf 7616011)) (node (lf 17062723127) (lf 31193878584) (lf 17062723127) (lf 17062723127)) (lf 60657319) (lf 215393))) (node (node (node (lf 18092549) (lf 28496930844) (lf 18092549) (lf 18092549)) (node (lf 6587436581) (lf 8738940997632040) (lf 6587436581) (lf 6587436581)) (node (lf 28612109) (lf 7329638200133644) (lf 28612109) (lf 28612109)) (lf 64342741)) (node (node (lf 7608843) (lf 17480559688768) (lf 7608843) (lf 7608843)) (node (lf 23264578189) (lf 8741143242129472) (lf 23264578189) (lf 23264578189)) (node (lf 108231) (lf 11289874155540) (lf 108231) (lf 108231)) (lf 197891)) (node (node (lf 40708755) (lf 8952243033784336) (lf 40708755) (lf 40708755)) (node (lf 13081309170838) (lf 15347303339044) (lf 13081309170838) (lf 13081309170838)) (node (lf 15491735330976) (lf 16377544472614) (lf 15491735330976) (lf 15491735330976)) (lf 198961)) (node (node (lf 81439) (lf 14181197181980) (lf 81439) (lf 81439)) (node (lf 50165431) (lf 5005819820644360) (lf 50165431) (lf 50165431)) (lf 65393321) (lf 200045))) (node (node (node (lf 51726981) (lf 17476666063902) (lf 51726981) (lf 51726981)) (node (lf 7663276553) (lf 8949635451745324) (lf 7663276553) (lf 7663276553)) (node (lf 6020685853485732878) (lf 8596687921632268) (lf 6020685853485732878) (lf 6020685853485732878)) (lf 127609)) (node (node (lf 10611335695) (lf 17484863044704) (lf 10611335695) (lf 10611335695)) (node (lf 62738063) (lf 14522125405192) (lf 62738063) (lf 62738063)) (node (lf 65385173) (lf 27959271480) (lf 65385173) (lf 65385173)) (lf 203021)) (node (node (lf 14588969297028) (lf 6556133374842904) (lf 14588969297028) (lf 14588969297028)) (node (lf 10985779033828392) (lf 14526159816742) (lf 10985779033828392) (lf 10985779033828392)) (node (lf 8530729332999330) (lf 16790399776810) (lf 8530729332999330) (lf 8530729332999330)) (lf 210235)) (node (node (lf 30241275545) (lf 6415121812836382) (lf 30241275545) (lf 30241275545)) (node (lf 17071673) (lf 7329637663262728) (lf 17071673) (lf 17071673)) (lf 62245549) (lf 199555))) (node (node (node (lf 5509489161) (lf 15416291016748) (lf 5509489161) (lf 5509489161)) (node (lf 10492233063875594) (lf 8949636793922614) (lf 10492233063875594) (lf 10492233063875594)) (node (lf 54894225) (lf 16374054809612) (lf 54894225) (lf 54894225)) (lf 32302651)) (node (node (lf 10876100109) (lf 6766276462525456) (lf 10876100109) (lf 10876100109)) (node (lf 91699) (lf 29967278092) (lf 91699) (lf 91699)) (node (lf 113307) (lf 8174478674646052) (lf 113307) (lf 113307)) (lf 211225)) (node (node (lf 7656974857) (lf 7895888303269912) (lf 7656974857) (lf 7656974857)) (node (lf 17205419664538) (lf 16795916888106) (lf 17205419664538) (lf 17205419664538)) (node (lf 62245573) (lf 27938289720) (lf 62245573) (lf 62245573)) (lf 216399)) (node (node (lf 26147) (lf 8738527338591262) (lf 26147) (lf 26147)) (node (lf 104131) (lf 16373517940744) (lf 104131) (lf 104131)) (lf 122575) (lf 13424763366416)))) (node (node (node (node (lf 71303) (lf 17064347627544) (lf 71303) (lf 71303)) (node (lf 10351220159693830) (lf 8948672842192936) (lf 10351220159693830) (lf 10351220159693830)) (node (lf 61190793) (lf 21511561228) (lf 61190793) (lf 61190793)) (lf 25579782202468)) (node (node (lf 11278859) (lf 14594750326842) (lf 11278859) (lf 11278859)) (node (lf 14645746219) (lf 8740317803096122) (lf 14645746219) (lf 14645746219)) (node (lf 45651) (lf 19074674702) (lf 45651) (lf 45651)) (lf 33349183)) (node (node (lf 28089588361) (lf 6768200607888400) (lf 28089588361) (lf 28089588361)) (node (lf 8470687283) (lf 14525349788692) (lf 8470687283) (lf 8470687283)) (node (lf 65119) (lf 11704606938150) (lf 65119) (lf 65119)) (lf 208165)) (node (node (lf 41760395) (lf 13217241782300) (lf 41760395) (lf 41760395)) (node (lf 17062196767) (lf 28369779772) (lf 17062196767) (lf 17062196767)) (lf 24753131276328) (lf 221537))) (node (node (node (lf 9710085) (lf 33337176092) (lf 9710085) (lf 9710085)) (node (lf 7663276583) (lf 8741140020903976) (lf 7663276583) (lf 7663276583)) (node (lf 28609037) (lf 11426236222476) (lf 28609037) (lf 28609037)) (lf 31780407)) (node (node (lf 11811341) (lf 17070130262094) (lf 11811341) (lf 11811341)) (node (lf 23264315532) (lf 8740320487450702) (lf 23264315532) (lf 23264315532)) (node (lf 102039) (lf 19879976980) (lf 102039) (lf 102039)) (lf 201987)) (node (node (lf 11416119827) (lf 14588952197144) (lf 11416119827) (lf 11416119827)) (node (lf 16930540702870) (lf 29973575716) (lf 16930540702870) (lf 16930540702870)) (node (lf 51747) (lf 13491852304426) (lf 51747) (lf 51747)) (lf 208177)) (node (node (lf 10069198377856014) (lf 14182002491420) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 66944699) (lf 9638996088840) (lf 66944699) (lf 66944699)) (lf 29152843) (lf 209263))) (node (node (node (lf 18616839) (lf 15415754145832) (lf 18616839) (lf 18616839)) (node (lf 22726658697) (lf 8738941534502956) (lf 22726658697) (lf 22726658697)) (node (lf 7825252091006094) (lf 13075507339276) (lf 7825252091006094) (lf 7825252091006094)) (lf 16271069753)) (node (node (lf 21378702983) (lf 5921439209238544) (lf 21378702983) (lf 21378702983)) (node (lf 31993713806) (lf 28355622920) (lf 31993713806) (lf 31993713806)) (node (lf 59093657) (lf 31180509244) (lf 59093657) (lf 59093657)) (lf 203023)) (node (node (lf 14430743) (lf 8737564460603416) (lf 14430743) (lf 14430743)) (node (lf 8471737899) (lf 16795915839526) (lf 8471737899) (lf 8471737899)) (node (lf 27576869) (lf 31165804592) (lf 27576869) (lf 27576869)) (lf 205117)) (node (node (lf 25946305169) (lf 6415396690745374) (lf 25946305169) (lf 25946305169)) (node (lf 17070641) (lf 11700580406280) (lf 17070641) (lf 17070641)) (lf 25168269071462) (lf 211867))) (node (node (node (lf 20573393543) (lf 17477875334188) (lf 20573393543) (lf 20573393543)) (node (lf 45438603) (lf 8950049110786102) (lf 45438603) (lf 45438603)) (node (lf 59089553) (lf 15961736378380) (lf 59089553) (lf 59089553)) (lf 128699)) (node (node (lf 6581131785) (lf 6063276210278416) (lf 6581131785) (lf 6581131785)) (node (lf 10774259677545490) (lf 29967284236) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 108187) (lf 22026412068) (lf 108187) (lf 108187)) (lf 211229)) (node (node (lf 21649239689) (lf 8953893374980120) (lf 21649239689) (lf 21649239689)) (node (lf 8740173357) (lf 28366630962) (lf 8740173357) (lf 8740173357)) (node (lf 60132005) (lf 13494536666172) (lf 60132005) (lf 60132005)) (lf 214357)) (node (node (lf 91811) (lf 8738939655454750) (lf 91811) (lf 91811)) (node (lf 11406619796866052) (lf 8317823746088968) (lf 11406619796866052) (lf 11406619796866052)) (lf 62773993) (lf 14594739316752)))) (node (node (node (node (lf 83595) (lf 23128201244) (lf 83595) (lf 83595)) (node (lf 60641959) (lf 7893828866436136) (lf 60641959) (lf 60641959)) (node (lf 15971961637000) (lf 13078212148236) (lf 15971961637000) (lf 15971961637000)) (lf 65399539)) (node (node (lf 44898955) (lf 17068651507770) (lf 44898955) (lf 44898955)) (node (lf 14642600485) (lf 8953897938382906) (lf 14642600485) (lf 14642600485)) (node (lf 36375) (lf 14312731080718) (lf 36375) (lf 36375)) (lf 17557083503806)) (node (node (lf 7329364009621640) (lf 7472300371771408) (lf 7329364009621640) (lf 7329364009621640)) (node (lf 5588619561984091158) (lf 16246155302932) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 130783) (lf 15965226033190) (lf 130783) (lf 130783)) (lf 204071)) (node (node (lf 12803069781130) (lf 17065547159580) (lf 12803069781130) (lf 12803069781130)) (node (lf 25954186911) (lf 31730751548) (lf 25954186911) (lf 25954186911)) (lf 119527) (lf 209251))) (node (node (node (lf 39129733) (lf 13425303909406) (lf 39129733) (lf 39129733)) (node (lf 14107824679) (lf 6767929488075820) (lf 14107824679) (lf 14107824679)) (node (lf 11688645606017036) (lf 6274519346467852) (lf 11688645606017036) (lf 11688645606017036)) (lf 65400551)) (node (node (lf 11839114384516) (lf 17070927179860) (lf 11839114384516) (lf 11839114384516)) (node (lf 50157223) (lf 8741145926484052) (lf 50157223) (lf 50157223)) (node (lf 25473621) (lf 22858981418) (lf 25473621) (lf 25473621)) (lf 207763)) (node (node (lf 9716662359303172) (lf 8736602387921944) (lf 9716662359303172) (lf 9716662359303172)) (node (lf 7664849433) (lf 15971281588260) (lf 7664849433) (lf 7664849433)) (node (lf 58947) (lf 16378081337386) (lf 58947) (lf 58947)) (lf 205107)) (node (node (lf 25677346447) (lf 17480549957660) (lf 25677346447) (lf 25677346447)) (node (lf 34275683999) (lf 9776435043336) (lf 34275683999) (lf 34275683999)) (lf 62772907) (lf 202101))) (node (node (node (lf 37556871) (lf 12530072972332) (lf 37556871) (lf 37556871)) (node (lf 22726396040) (lf 7895890987624492) (lf 22726396040) (lf 22726396040)) (node (lf 107089) (lf 16236615327756) (lf 107089) (lf 107089)) (lf 33484826856)) (node (node (lf 54338191) (lf 10877012555792) (lf 54338191) (lf 54338191)) (node (lf 8737020433) (lf 16246152157192) (lf 8737020433) (lf 8737020433)) (node (lf 47691) (lf 11429457447972) (lf 47691) (lf 47691)) (lf 216337)) (node (node (lf 40185479) (lf 8738251655375896) (lf 40185479) (lf 40185479)) (node (lf 16524801587) (lf 28364533802) (lf 16524801587) (lf 16524801587)) (node (lf 30722629) (lf 27938289712) (lf 30722629) (lf 30722629)) (lf 222127)) (node (node (lf 13215790084240) (lf 8737565265909790) (lf 13215790084240) (lf 13215790084240)) (node (lf 99006) (lf 7330599735944200) (lf 99006) (lf 99006)) (lf 66969323) (lf 209281))) (node (node (node (lf 44372615) (lf 14182432414774) (lf 44372615) (lf 44372615)) (node (lf 49108619) (lf 8740317266225206) (lf 49108619) (lf 49108619)) (node (lf 124627) (lf 8177086793555980) (lf 124627) (lf 124627)) (lf 65922747)) (node (node (lf 9573450028423176) (lf 7892863572529168) (lf 9573450028423176) (lf 9573450028423176)) (node (lf 49112723) (lf 14522663851022) (lf 49112723) (lf 49112723)) (node (lf 113245) (lf 16239836553252) (lf 113245) (lf 113245)) (lf 220445)) (node (node (lf 7610840062175368) (lf 17063668104220) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 11122667829090332) (lf 15971285258290) (lf 11122667829090332) (lf 11122667829090332)) (node (lf 29150759) (lf 15969252575292) (lf 29150759) (lf 29150759)) (lf 217431)) (node (node (lf 5263725831013024772) (lf 8740314044999710) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 118471) (lf 9776968768524) (lf 118471) (lf 118471)) (lf 62511336) (lf 26212317208))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5e98d86004845a5ee97c618397865f487a66fd8e463588e5e3a885c60748c322bf97f2344978207681925dc4ea75ee87a63618705344ce7e5ec8d865ee813616897725f883423444c335ee97c66e497be00497d21e98e7e361845a6fd8e463588ea2183978630c97a65ec9b865e081363a95bf730c812639f97a65ec83da361801211684d61379bba29c8b725f89b866fcd7f26fbc5a25e04c336e497be049801e39f97b20f68d8638c8e363588d6a3dd8e4a1378a6629e8b6a5fb8ae218386125e18c325fd5b930498e7e5ec83da3619b9238d8d6a39284d61ad97d16e4c1266e78e7e6e45b9f39f97a65ec83da36180121168a7229d84de3928e4e35a8d725f18e3639e86326e784256e4d7a65ec83da004845a6e484296fac60e6e497bd357cd5e0054e7f5ee97c639f9be71e997d139fdbe65f88e7e0f59be65f897c6361801211697ba16297826f39b996f8cd626f85be76f98d6238c97c6004845a56d97a612c85863015be7361801211697ba6f8ce5e1725bdf07685c56f6c3361b75bcb0f586321795bc710280116e6d5b602c97e26e6842d6ebce323e78e5e1714d6735980156e6cafe16397f1361c50a5f497ba14497b21508d865dc55b70f5863610a84262bf80b25fc85925e051f3023818d39fc57e5e94e736f285d537ac99a24840135ee83e2004850a37a841e023977215097d137ac01214297ba2b897ee152851a5dc97b2361c08e04f818d348cf9e39c4d131e486ae1bf4ab33618de9004c0125f14a6f2d98af62e38a823d68f9e3cc45d36f68e71027cd122768d21004d7d239f97f65ee87a60049772174809e2998a6e2af97e66e585625ec812e1378e463588ea23a997861838ab13a9d7725f483421c1409f1748ae200497725ee97d21e98e7e5fd8ab20278ea6158860e5ec97860f6812e0d087063a88eaa3588d723918f7e1378a7a30cd1f230c409f00497725ee97d21e98e7e5fd809e02597e65e1834224287063aa8d723df8caa30d4ab339f97be2ac8ea602586212acc3de17497ba5f487a61589bc65ec45d36f7809e1f597ba5f487a639f97f65fb9bae1068ab200497721fc890626695b618397be3048c323de8f7e35a8d723988eaa1c1816617455b756d9b996f7d7ee004977221b97e53e0ccaa30b4ec33b08f6a3e05baf0049b966eb40135ee97d21e9808e3a9855e5ec83da004978618397be6f1c6b66f19bb36ec87016f6cf9e3a840130238ea639f97f6106801247cc90624297e609fc7d61fc40135ee97d21e9808e3a9856a39f97f65fb8ab215797b22da83da47c8b8e3d68f623588d723918dd23df84de30d8006004869609f51f339f97f65fb8ab22da97ba3d9cb8e1729ba63d74ea70f8841e2b58ae23024e7f5f48e7e3d9855e5dc91f25ee861618497865f197be0d080621e983de09486fe3a88ea63aa8d6235a8d7239c8e6237485e2172867e09e51f339f8f6615797725ee86125f197be1e986aa5f8858a15f978209097a6076846e18c91f21d191f56f5cd9a6e9cfa23984f6739f8aea5ee83e26e5841e1858612007804e02397865f197be5dc83421e98f665dc97e60f886a61418b7a6e94f670f782521bf8ea23aa8d6235c8e7237485e209e862e19f97e2505873a5064e7f2ba97ba0f897b20f68e7e1078616184808e5e197c65ef97d25dc87a61ad9bb539fd7b20f697ba0f88f665f4857639f808e6f18e4639386161848d6235c97865f197be3978e7a1e985d217885ca074862a18c84a25e997ea2c3818200b845539fce7e5ec4f675ec97d23d98e7f1ad8e7d3d9c56a5dc97d25ec83da5ee86165e187ae6ed4d833608f656f4cf9e38c4e3b35c8e393cfca823608f3d6f1c50a6f197b96f3c5ca6f2ce323e78e5d0b4c2d219b5bc76f184da5dc8b6a15a97ed6f1c12e14584d56f0ce366efcfa23925bbb1ab97d1178c2521784e7f18497bd35dcd7639f5bb70d0812e14a86fe1359bb36ea8ea1365dbaa3654dd71f5809e2bb87f135fcd7e3755baf5dc9ba65f95bab3e78e456e9c86e5fb5ba33e88e75211c3de11f86322119b9f00385e9368cf123685b9b28889216e5c3e20278aee1075b9318c97c56e3cf626e2cf863884b832e0814e1414f3b35c8f3a2a05b870f680b210b5b8336e9b7f3eb8e014a1c68e19e86924a152b71a086964ad5b7b02a8afa10b5b772f38a9d6dcca3a6d146d330783ee194860a1b386d20544d033408cfe2a75b376cd83926dbc32e0125b6b1e98699211cafa10c483b211895220e5b6726d83056d8c9b60c24b373e98ee92cccb362988b316d7ca12243834a3bb8f9637d5b5b282834a2929b5737c8fa63c65b5321388716d3ccee6d2c4ea1b85b471fe88b56d0ccfa34f5b3f3808fae37746db26e83090c3ce123ca8fb10bec30e25682f91b5c6da27d86d56cecb6a2e35b370b1832a0e45b336cc93621bb93396ccc6f21be94956cbca320c59b212e9cb962e98a9d6cac3320e15b27047883d6c8c71a6c7c2b20d95b1b04e814227e5b170f483fd) (ReplayFast.packedGroup 6 0x2925cef25e82b272e942a19e9b2e3808fae3778d5650989ae26592825089ceb09c82e5736ca366f85cd773587ce5065cd772e942a736942e28f8d567355cdb72e8d4e50a5cd37349cda737c9a65095cdb256895672e942a7368d4a720942d734dcde734942e739c75a2908ce2738cbda34f5cdf2909cd6736dcba50a8d565065cd32909cd2735dbe25095cd372e8d4a50a5ccf0a58921702cd021d786de1b886067025ccb23788b5731cc823305cc32d19cb22a75cbf72c8a9e3398d15704ce023818fae3e98dee3b98f060d29c122435cbb3149cb72d48cbd72ccb9233a8d0d72aca4272a5caf0ca804972ac73e6ca57e323d97e1385cebe3855ca727d8d15728ce0a18f8e873e58e85727cf1e726cf963795c9731f9c9331d8a9d723c8e22945c8b33b8d153dfcf863df5c872f588a9720ca3e1d6838627d8d3971ec2ae1c99c7971fca4a709dc263805c7b2638a260c99c560d94cf333d8cf22a75c7723f8cf23085c7306e88ad71bc8f6248599b66687a6663423b0558239246c8f62465c6b3149c6731e97ed718c3221bc834d717c34e716dbe63785b9b0c582aa6e68365715db3e0b95c530aa9c0170eca3e1e09c3970ccce22878d15312cc7a28f8c3a3128ce270c5c4f1d69c39712c2726fbc8f26fb5c4717c86d5710cc7a70fca3e70ecce234e5c3717c86dd70ccd3670bcbbe2f28a9d70ac9ba0c05c273eb8f15708ca421d282ce0e1432f0cb81a60e05bff26188f26ff5c1f3209c1b26c9c172d48cc9704c85a2724fab3eb8fa9703c1d60d25c0b1408a9d701c7620b39b295e9c7665e95bf328d9bf1700ca321c483260d94eef3e58eed6ffc9120b99bfb3ba8fa63785bf73ba8fa63815bf326a9be16fbc9123bb8f9637d834d6facc3a3128a9d384cf2a3845be73e98df16f8ca1e2955bc73808fae3ad5bb30b08c921995b9f0c59b2e6e6c34e6c6ce023eb8ded5fcc2ba6ca57e3288899e24857bb2638a490ffc0760ff57b31a489920ba4e330398e323e78d892c7cb1e2c689755e9ccfa5e7cc9234e57832a98ca62ca40d30f98b1e0345773022818d05fc13e05f55b725b8835391cd223864e233878fa239885cd35cce223e18f622e34707004979e0f497c65ee84865dc9bb23868f9e38c87065e98e465f88d725ec858a6e6978135cce465f887065e997726ec8e1a3e797c6004979e5ee84866c68d726fc4e471c197a65dc9bb23868f9e3918e325f180125e797ba12183d218d95b610a84265ec8a726e757ef26c8cc11c1c7065f897726ec8e1a3e78e46004979e0f4857e16685965fc97b15dcd7ba004979e14d97d11c1d7c65ee879a1c180125e784860fb83d26f897b216097826f1977215997ee2ae853e1729b860fe5bc75f180125e797ba1219bc5159cb7a04f85661415be35f197ba1e680125e784861438e766ec5bc714e81da6ec9bbb1719b876e98e1d1c1d7c6004979e5ee86a66e197e21e697d214d87066ec4d873618e496ecd7c6004979e5ee848601b5b871a986ce5f180125e797d25ee97b214387a61219b856e4ccb22ca419305289f9062c18a00781916e1c70601b4c1f30789756c6cb726c657f35fc97825fdcb726e1406f004979e0f4806d35cc0b20f48d7210b8a6229c83fa5e19b8535cc3d238c8e363e78fa23868e4a0fe8a666e1406f0fe8d720fd8aba5fd806e5fb4eaf3da8ead6e1c1321375b1b2bf9bb15faca2234557e76c6818d5e1dbaa3864f4b6f48e1939fc7fe2104b0b2c28a9d1fbc7d224287ed39dce1e361dba617249170d08d1101bcada004979e013807601b97e65e187d624587f135cc3d22b083f9344c12a07681711c1ce223e18eaa1c040d30348455004d7d25ee97c61e987063448a72299801212c97ea5f18d8611697ba1728e6635c8cb23d28b29344c0121c184b25fa8e762bd97f25f48d1239f97e132fccbe2558ccd39dd7d2004870612c97ea5f18d8611697ba1e98e7618497f62a98cae1728b2a3a9ce663a8cf863d24e7f1668705344ce7e5ec9bba3444e7739f97b25ef86b6344d7ba34497c535ac33a0cd8049358c3da1ab87926ed4c3302880491c1ce7e5e997b20f68d86004845a5f18ea61c197be18c842a38d8d6a3928e765f486b66f28a7a13647075f197ba6f99bc63a98c3239f97a65ec8d86004845a5ee97d2103860e5e19b925fb8b6a6ec8d623978ea21719b861c15b9300484ca2fb97f25ee8e7e5f180126e48d8611697b25e98ea62dc9be26ecc3da38c8e4610b9b9f00284dd6e4c7b25ee4d9b3e88d993a9c012102801210397d25e98afe5fc8a7239f97b20f68d863a984da1379bba04c9bee5f84ea75ee97c61e98ea600497a639f97b20f6845a3918e4a3588d6a3a28e361a784260029b9e5ef861232a97f53a9ce7e5f18a725e98afe5fc86365f897b20f68d863a98d6239184de04c9bed3a9d7ba5f180125e997d21e99bea5e18c32361845a3978ea21718ea66e1c1d20d0817e5dc4d131e98e7e5ec83da3619bb21364c336e497be6f1801e)) (q (ReplayFast.packedGroup 6 0x198897a33b9cfe0c58a324ac948e1a282aa09c9c566c85d6719889ba75990de4389d773149d156fbca126fb5d7326e8cc1759c6627598ee975bcc827055d6b0f8861d759c9ba3148d523308c7a43c90ee7455d4f31e8cc1746c0960a74eeb43294aa198928225e8c5274e809e28894a625f9d1a4a88eea19f8cbe51f8aca17c8f8b1879d4e18846633e286625328d4e6c794cd758ce0a3a1864535ec0163c48d796ecc7666ec466375886625349b1f33b9b1d198cd523e2433b17c875e70d83360ce8661733cc667335d633558f89757caca2a75d470aa82e5738c1560905b1f1db9d2d505cbee0274f8b4a0835e52a94160f18f8a0f257a728c87326c7541b28f97a53e2d4ae634897a4a094ae751898a282831628c8cee28f97a6738947e380868231b8fae3e28f1629288be04589b65068cb62c9884225a9d5b2f68d35506ccee5065d47282831628c89ce27588ea7518f163eb8e026349ce333b97a6755947d505d4aa52b9ce25055d4b23c826a244584306281662339841505d282752920e2628a0a0c598d228c8cee5e9941651f5d5728c9b1e754c70a74b5ce373894a9753c0961075d430aa86966aa5ce352b9282752898a0c58a3233b897a75092a20aa86966aa8dde3eb8e020d9870a3529ce252c5d4b28f98d1750c8ea7505d472628a4a35288c252c94a2721c7fa7214eeb28894a623c8a0a0c58a320aa82726aa8de23798fa63e58df23ba8f1e0d2890e21997b9750c9b6045824e09281360638092022883625b82fd73fc76e73f52835099281370cebe3705d3f3eb8ed574eccee3148d1570dccee70d5d373098cb574cc76270d539b2878a360e7939974bca3e7385d2b2328a0a289884e7498dba36f8fae3dc8ed63c8889a24c8a49749c1662318205744cd4e5335d0f35494d1637cc7e2ce8cb9634cd4a52c528363492824ee93b233b876e6375bb317c9bb1637dcfe35593bd4a0ccee1dc8a3e63792827495cff28f8c7a34e5aab0b9998f09a82725298deb23d8a223198de9637c77228f8cee0cc86e20ae83921649b41634dcfe63494d24f09aaa63787620b39d25637d4b26aa833233b8c521da86e21409d2625689720b298de663837643b809e32e8b3a2fb845616c598f663879666258df0b2897225690ee43c897a170921a06d98de32e85b22ce84556aac97a52c9aaa290876a5fc8396486818a05998aa1e598ad6aaca42170921a0e5876a5fc58d373f98d26aa8d524ee5aab1da9aaa7438d525325d0f33b833274486e16aaccee0cc876a1b886de25e8d5252194ca1c79aaa1409d2674383ce48485c26635d0f0b281b625c895a43883ee7435aab521871e25e867229097f20e592121709aa9749c3322909b2a0e49d2306d83cd747c98673a5ccf23d8a227335d030ae8a420e583820c283020699d01634dcfe33b897a4ec94ae0cc98d274786de74892a219f85f251f5d2333b83321b88a420ae839205189ba1b790ca4348c5217f81c601282920c180821895d1f25e876251f867e4a89d1b26e8c5243290d2745c09e3308b9a2e49c95634c33233b876a1b898d2744cc8273b82ce160866d634ccee0cc86e225e94aa2908a0a28b947e63492a20ab898e1409d120f3920e0e280de07282ea5288de62328f963c797b9744ca4206d83920b2897225690ca4349d0f63785b21159d0b2ce8c5232e58df25c895a2f49bea0278bee32e58d333b83321b88a420ae97f20e48396483818a05998d234b85926375d0709c94a65f8cc525f85d030a1942173fdcfe52c8d565335cff3539cfb35294a973dc77a34e497b25e942728791ed506cc26345497b509897a506428f0a6828e0125cef29082ce0cc8391737c1660d246630b0865e1998956508844a0c18292012465f19789721985cd32848272723c2aa6ff5ba73249c3d392ce4a6e985c5713c9a20c05c0727689de1b7492323d8c662485b632909c0550aca364e6541b5069cba50a8d56509542f0459b61508c10203b804925ec97a72e942a352942e1d3ca3e3388c921d38d39507c07a06154133eb8e814e6c9ae2954be32f893053bdcfae3bd89454c1cc863238a9d4a0c97234e51ef28d88e22698a513b7cf723b7497b504930625e9c8e507894e255928247b9c4e4e694227375c4f72e942a0ea94263529c4e50b52830e892824e6541f734939a4a091ee50794230c58a3272e942a2628a0a352942e338941728f88ce2928f163eb8e026c7870a738528372e942a0ee83ae5099282352868650b8ce228f942271e94161d09ce1508c2725089cd731997e9734dcba50a8a420ea9426352942e338875a7385c8f4c194125069c8e73b939a2559cba50a941a3539c3a50b5c8f72e942a5068d56507d42628d8a1e723497b4c1941272e942a734939a28c83160ac9cd625e941e50989ae2659282508868609c8a120b99bfe3778c263eb8e022879b1e7228726505541f25e895625383162828a3272e942a352942e3388d3634e8bd61c2941e6c79cf33808fae3c588c2) (ReplayFast.packedGroup 6 0x5ee8c266dec9b22d7883e6ddc96a3315b5f4cb92a209c8a1226187e66cd890e3b98ef22cd9b7e37f8f1a29294aa0e993b20c582aa0d8834a6d6c1967385b371f88b5e20e57bb1f98fbe4adcb5e1334fbf104840e09f4fbb0058d9d3ebc7fa20c47e71f9932d3e9c67e5ee428b26882893e8cb766dd4f9f28c9b993e5ca127124f930f69bb53e1ca426cd4f7b23c9b5d3dcca266d646d300e86d13dbc8d27214f6b28e9cc90ffcac60ff4f5f1a392b5178c3de1784f571209b790daca320da44270f5842517ac3de17a45e70f785e517bc3de17b442f0f5842d10ac3d610a44df0f684dd135c3da13544e30f684e1136c3da13644e70f684e50fec3d20fe44070f48405226ca2a226491323c89110dcca320dc436328c83610dbca320db4d3328b8d31228ca2a228489f28a889d100c3d210043f70f483f5005cf860054dd33e18dd1363cf863634f033e88f01359cfa23594f373e88f79373cfa23734e1f3e88e1d3cccfa23d74dbf3dc8dbd35bcf9635b4f133e58f91371cfa63714ecf3e98ecd3becfae3be425b3eb82593a7cfae3a74eb33ac8fbd3c3ceb23db4f0b3ac8f553b1ceb23b14db33c48db1364cf123644f073da8fb93a4cf6a3a44a833e78a81357cf9e3574dab3e78da92a0cf322a04f033cd8a81272cf0e2724eff3c289c93becf022724dc73c189c9251cefe2514d6f3be8945096cdc6096401735b801510cc3d610c5d7b0ac836728c8365756c98e292ca262925b2328c9b2137cc9ba37c5b472349b4574bcce274b5be328f9be15fdc3da5fd5b4328f9b41308c8fe30842672408265107c3e210744570f98455296ca362964a5728d8a55294ca36294492b23d8929247c8f6247492723d892522bca3a22b4a5f28d8a5d141c3ea14148b328e88b122aca3a22a48b728e88b522eca3a22e4d4728f8d4534dca3e34d4d3f28f8d3d5efc7065ef460b0fb86091b6c2c21b6438f290838d0e0ca420e05b2b2909b290e1ca420e1438b290838934eca3e34e4d4328f8d4173bc76273b5c773219c75159c3ea1594b830fa8b81730ccc232f98de31d9cc10e4ca420e45d571c29c7d754c7fa23588415eec2ae2638a260ba9c9e5ee5d433178c4270b5d13338979d743c2ce25d5cff2e4930573ed76e61c848263b5c3b31e9c390a2c3020c2828a508432f290832d333c67e0ab9bfd1fcc9b24348b522388cce332896a20c88422b980861fc5cf73098cbd73cc2c20c157e328f8cfa5f85cdf0e79b615fcca360e797f171fca320aa836571cca1209c9c61705ccea3398a9d505d41632f4ebf2a79bea31d8cb93adcb9a71f466372e8661380c8e61ed4dff3af8dfd337ca1e0ef46631f9866225e9c1671c8cde50994966cc8322380868e5324e0350994964ee871228c90e24378ce228f8bda34d8c923218c8e5219cde6c892123ad8e01337cce228f8a26355949a4ef83221bc871273c8672337948973cd3be43990ea3388a3e74b8bda1de8d365228c863239b227378e024858eb73eb85c23ad5cdf23a8c063008b4a71fcb922a74eb73ad87b571cc7e66109c156d1cbde6d15c175099b6f6db9d0e5325b6f3559d116aacce27544f273388f25610cce23ca539b3118f9b3189c2d3caca3e2f69cfd3c9ca3e7564e7b3e18e793b5cc7a3a0c9ba70547e772e87e537ccc823324de73148cbd040d84248340ef0e582ba29081b6092838203b81020ca9b6d1f9c97a19894ae1f98ed64a8869626494920c88d4a52c8de64ec9d423778fae3808df1379cce22828a265e7947e0ab9aaa3798f963c78a4a23388c24839cfa52847e71f994ae1988e823b5d42652a4e83524832228293b235294b2338898a28c90ca4348e824838ed652888ca71f8df13b5ca3e2f587fa2348d3622a88524c18b4a3014e8333893b228c8a6e5289cf237ccce228f9d5651f8cdf3249cf529bca3e2f58d3625a81be73247e71f9939a52a489729087fa2359c711f9d4ae73794b2338979e51f897a2628a0a2898662524942e48387e622594a22328a4a3c68fa63b38166213887a2e28d19225cbd62349b451f9d20e31b86822628a0a289832243190ce288818a529816623388f26d68a4a3c58f1a3c98fae3e98f2a3a08ed63c08df23b38f9a0d498d623494a22139b5221e89ca1f9890a33786b21af8cb618f8a6e24f8895759cb2632d542f0ae839650b5ccf2689ccd5e7ca421df979d73fc78234f5cfb2908bd606e8d3625a9cc973ac20612782016d1ca420729b45243c8f22435cdf52b939a73e57eb05983515f8c76e34e528309c9bfd239dbe63ae420f059820d0efca362958a5223983bd198d4261984eeb2859cdd198d28233b897a1988eea7599cfe4aa868a0aa9cea3808fae37797e226194be31397e973ac31628c9b2e0d994861c8941a53357e373a82e652f826a5f85cff759866273f897e2639d7e4a95cff1988eea73f941a35490ee31485f21878622025841e2b8809d73fc6623ba8cee3549d7a73f94c675fca2274e5d7b4a08eea7598d52))) (q (q (ReplayFast.packedGroup 6 0x3c79c9a3c594120ab82e60ba826a036862213285de10886413dec3266cd47f347183a24bc41030ab82aa48283a24eb409b02692a626394bd026c98625f92a901bc09a01b89ae736809a01b83b2483932e059839e4ec831626b91ee19888e20478b5a286883a21094a61fc87e204094ae09a89823de57a70c597a552ac3160d954a337b9b7e74f94935248361026c09a733806d351ccfa35150cf25a8841432c7fa22a428b0cb8289431c3160d34eab2e69cfd2bbc84e3be47eb31d8c210bfc95625c82fd0c0c9720c0470306783690c7c9ba2d58cc9071c392070c1c207180490c6dc26292424b338823f31e8d35066c6063084103254896e0c1409b52a94a6280897e4cb86622d6809a066826a71b94ae04088be23a8a4a483818a3c681666118b362448cae60d41034cb823e040419b01b811e0be409b4cb86622d6806e04789b652a94a6280897e43390c67219cf609a809a48381662338f72292831a0c783223c58f1a74f9be6432835a1f887ea1c0883a20f8eaa234824a005819a528409b2d688ea20e84ce0268aee09f5cf701b9caf0479b65721c9b625b82ba21088ea0f25c6f2d68de5712c8ce2924f233b78f216e9c2ba0c25b632448b363c68a49524c93e22652a31c9832675e47e7271836101bd42601b428f2699cd901bd4aa6d8828e4a8932e01b920e52a9cca3c68ece1f994a62888a0a26381663dc89c60c8887a5248b8a634ccee346428f1f9828d51fdc9e7324d5f25a88b91f9d4aa4cb8d5e01b9ba61f994ae4cb92a27328f1e7269b7a51f98d26eecce23bbcc921de8d391f9d32e4a88272282806e35787e62d58eee3c79cca6e9c8be0405b7b0ab86867475b6301b88ce4835b371cb9c7d663c136061595725c8385654c8d22d757c776489115efc9a629557bb1118c962c84eef4a889863bb9cf6244578f34e8d361c28baa0db889e52ccede38350d33099d49357d42635750cb2859be63b3834a27188713c0cc8a17e8c21391c4fe1b84d8b0cc8391357c06e0f34c2b4c18d352d7c7fa22b4a5b6379cbd092c7f61fe82490b4cb2a3c08f45092cc2a528423f0468b5a093824a20e809206ec136063406f509806d069c9aa294406f01b88be1f994aa23094a20468b5a754883a26681a6093809209f8ade30241a701b94aa22f87e60468b5a20e88c252883c622581ba2158242024818d041c2aa0c5836102bcf166df836101bc06e23b823d01bc06e4a894aa0419d863c59d3e02b82a224f82ae0aa947e4ec8d4a52c877e324838e0e1819606e89f65288a5a35140af66392a252a823e0419d863c79c9a3c68b366f98f166df898e289806e1f9845a0b882e61a1947e4cb8a0a0b493b26d894920c88f720d380ae5298c660698caa65542d30c582d1235c2c601241074a894aa263823e01b87e643290d22359d863c79c9a2d780da03c810608882e20a882aa4ec832e72b83812d7d4aa2358b5e5299c4a52b4b5f52b932e28292a22639d863c68b361f989122438c261f89b79296cbaa22848d752b92a209a9d064cb423f08f8a1e01b8a5a08fcd8a35794a64a894aa26388d601b87e66548b5e52b868651f932e7328f163c79b7e72681a64ec82aa08f80da0b841a70a690ca43481a52d7cd5e52987e62678c5a2d74d8b4a888d601b87e60b78e45357d4aa4a8898e3578d8a2358a022928f1a2cd9d81362cd8a01b87e6391c11a5e34d8b52b8d5e52a8a024a8898e1f980da2928f1a2cd9b36243423f0c58f720d88156065823d297c9aa2974d5f4a882724cb4ca36ee9b1530ac84e22649232718899235c06e66747070b182650b4c2d20d9428f529825b288899a0a3415f2e2809d02bc32223c89123288d6e02b88d605794a2096884e1afc6be3be42a73388d3d0a3c26a248406f23a806d057c05207490ce43180e6362815e357406f4cb92a25ee94ae26487e60a3806e0e98a1e4ec83160aa97c61a1947e0b49c7e3829c9a0b8826a09c94a6265892101bc28e4cb92a25ee94ae26487e652a8a0a7328f1a3c78b3672697c61a1998e0b882a601b94a6319811a1c18012187406f116891230a811a5ef806e39185e9663d2a2663932d6d6c99a71b57c70a387e604697c50a3db5a0a342d31c282d26e994b16d6ca1e2698a510b4c70a1cb9c8652441a706998d10a3c7e676594a64a8932e52a9cca28280da6d641a70b3877e32482d23e181a60a35d974a8932e52a9cca3c68b3628280da5ee94ae26487e609c890e1f88b5a20e5d936fe82e1763c43619b42d311082d1762ca1a2658a516d6cf1a3b38f1674f899a2d69d52210883a52887f61f8884e2269b5a21c5d872819d59760ccaa2445d7f2f59d433388d3573bdd4234d5ce318384b219a4a6f3388a6d732ca0a7565c8710d9b7717c865d2d7c11a2d79b7621057bb5ee9c4b1f98c4e6edcb5e32f5b5f06d9ced5eed32e4a894a62618a126d782365ee5b5f52987e60469b5d6e6c43619757bb5ee8a4a23b94a95eed2a2529827228489861f98f1a2cd8912) (ReplayFast.packedGroup 6 0xd6db560d44357285816e0d543470d189c20d64c5f2888b9a3178d0d77dc89e77cc9be2924ca763e8ca663b5def0249deb04d8181779c13e0605cef3469cee34546430f583de190520b4828f19778c9920b95ddf2e98d19776c3320f05dd713a8571215c8560125dd3266884173bcce23aa9ced773c1aa06c804951fd47e7474be32f88d3d772c8d22f58c05771cc267595dc32d68c050e2c3320e25dbf2779b4d25bc95a25b883d721c11a72142c70ca82c60e147070ca870576cc4ea15d5dab25f8a0a3819b7e6f98b363c59dbd768c97e28488ce0598a4a3dc8f1a2718ece2cd887a76c8911764cb2e0398f533648f51540cd4a5405d7b2e88d19752c4ea1b548d733b86dd0b2c2ca2355cc706d8389715c27226183167155c831d4995706d838d295d95629589562569c81655c9de276875a655875a34e5cb72f68bfd4a0ca120ab9281724c31671f5c8f2e8809d3e9cfa60dc5c570ac9c5675e5c872d688ea20e5c272e88579612d84a7219c2669a854e61e5c87143853a14d9885709c51e14898a9612d84a67c984e14a99cd612dc2661285426755c37143853e14d9a95149c51e1499ac5709c5161449855704dace631852a6a05bff2809c8d209c98a20958df2e88571531c2aa7159c7d4edc2b20ab927d209c98226492dd203c82620389754a7d2e2263957d49dcace705520b3b388792b3cace76841872e88185402c2ae0b9500731a8c6e5424fd71ce9b493f4dbbe3984f9b2628f71026c06e02694263e64fa331489aa7304f9b52f8f9a5308fa235294c53e8cce243590da76b8c863aa809e3189c2e7214f9b31490d643687f326c9d151cddbe60d4409b5098099040c2aa3de8e0a32a9c9a747409b01b81021fc809a4aa87364a6874e4ac8f9a4aa47f302692aa1cd929a1d387f11fdcb3a32f47371cd92b21fd8f9b3528c524ab47f71cd87f34ac809e2e68b92402900635292ae26c97ee6379c911cdd0064028ce276b8c863aa809e3e68d3e1d6874249d8c024a788be70d425f7099cfd040c09a1fc806e3f4810240f873670794ca02693ba0978caa7314737026903e70787be1cd8d4a28b827228488f24ef949a0c58cda7048f79040ca2e09c8a1223c806e04090e243794860ab8c723f594ca1a19b7a6ff8dde3788c266df8ef66f98ece5e987f64ee809e0e88b8a2e69212059834a0c489c60c8887a52588be2318cee722873e1b794b627586023e888a93f5c2ae3f5867e71b89793f5c2722849cb66ff410301b9cba04083a24ed82724858fd648286861ef873e52683226fdc8ce0598f71485cd4a48553b70ab920b35294893f5dd1e3529c9a3f59215040c06e72e83c2074810209c8a1201b8d4a52293be0c597a67718e062929be62cd834a219890d3f4c7f2026806e72e8fd21d394d240f93c20c582aa7529cc53f4c2722848fd243890de52194ca53382ae1a18c6e6de8ce26ff8dde30994120278b9a3aa9c3e34d870a70b863e1779c753f4d3b628482723f487be1d69daa7268fd73c79d913f4c3a23f48fd6040921a4829bfe1d69c3e3098eaa02753b709c8a120f081d20409bf64f093be4eb8a3e33886866de9bfe7268c263c78a4a2308d164ed89d63db5d4b32a9d1e7528ddd6fdca127718a4a0c582727709d2e772870a2439bf60d95dc309c9dc276a5dcb0c582722849d2e1c283663819be62198349771c3163c59d4b6df9d4972dcc2672d5dc30c58a123789c9a6f98b363c79dbf0d2890e2198a49755c9b22d48831731c31609c8a122448ee66df9c0f75587bd5f1c9aa7314dff0aa8316261827228497c62448ee63bc9b7e37f9c0e0d85dbb2139db73be8ded76ccc260575daf1d59c3d097c2aa0c582722849d1e6ff8dde3099b7e71f8f7a1c2825e525520b48286864855dab5349b7a5235da32b2809d4cdc75a710533307288b91fcd4261fc52f32838dc5410c7361ef4fa752c88a1294c9d629447f301b933a1fc874e4d08fa6352933d40fc74a1ef4fa770787f34ce933649a809a1fc933e3e992f235298424d04fa74c9926a02693364ce87f2410903e7618ce23e9932a4a89b7e3c59cfe22f88c24cc8bd634d8fb33aa8c013e9cce2410903e1d08e1370f8d3e3218eaa70b8887318809d1fcd326280904240f9da64d088861fc8c5232f8b5625e88ce3e9488731c82ae2898a0223c9da24ca83261c992a23829b7e3848e163c58fb273f88be3368d6e2728d321fd88862128baa22a9331769cce23128c7a5058d35768d04240f8c520278cbe2e68b922d58b3a3e286022a75d9b76692b1765dd965315d9f1d187bd766cd4a4ab5d9735294c1764c8ce73f5d874cf8d4a4d05d8318f94123775d531f789f9752c366746c70a1ef5d071ce87bd73fca022925cf72f588a9721c75634f5c37280831a4a85b371128049611cb062b38a9d60dc33270d425f17c9c36188861e0979d1952bc43613054a710e84bd4ecdb7e3de4adb2b6932f2dd8a9d1f9c19e1f9889d3e9c0de3e99325483c19e0d842eb)) (q (ReplayFast.packedGroup 6 0x1e699897e4db7e7005f8f66699a11b5c3ee0fa86d57e2c6fa7dc4f6b06f8bde3da5f8703284553b8cee238583617e0c40a7755f4325a89562d69f417dfc17615b4fbf0468b5a3ef9c857dec0be01248e723983517ddc4ea15b42670cd82650bec10a0a482f92a0ca823dd5f73285816e0d45b836e0836976fc76e76f526b2ab84051c0c3261c0526749a840a4995f6f0588351752c75e7525f6b1a494c5140c5022e15f6723a8c09528c19e21394a20d45f63733958150fc68e19e943d7d7c55e05f476732487663515eab3189ea96d4c8c66d4420b36e82097d6c4366dd5b836e082057d4ca327d45f573248d357d4c84e06788c652c836224e8dc63815f4f1c8871a5424e333d580aa38c5f4b10d98c57d1c40a7095ed33389ed23c95f4304688412c7cb1e1154c9b2a38a9632681797cfc81e2068fbd789de2618749bf2de850521fc3e20fa856d21dc87626f887d7cec9562568669229c8a627e5f3702f8121174c5d21bf5ec719286092b9cae67b146530aa920d193c65219389757ccc5de1865b7306f9b7130acbd630a5f2f13a85ad772c14616c4c2b0ff9dca27c88522d28c296d0c7426d05b3716c9b3616b54af10294ad7b4ceaa3465b3f0f8861952cc84e067836252c88995ecc7120aa9eba6cf97b16ddc75e6dd5e3767f852669e5acf31b8c6a53b58c710284bd05ec7da23e897505dc17605e80493efcfbe133426717f82650add8c62429819099c2b609943032558301035c2be03548032009ed12b4daba6b3890a65b427f21088362b4827d4bcc8f24bc504b4179062012504741290460125e1b2f790c9763c77a32482c2763507b189861a306860941dd07641e80490e2c76a0e25b2b1da9b294d5c7161c39355782c2ce1dd838d2fac1be2fa88b55faca165fa5cab1459e3501fc07e7865b632809b61149c50e149529f209929d431ca0a4315c8328f9f2d60dc2ba7824f6f0e89c811d8c76260d43ff28f8f6d0f4c3d20ff56630ae9ca9265c9965985e0726b9e05295c3aa29541a728781a571dccee73548571809c75202c8b622c880a215444317c8412103844172ac39a72a430b0e582ba0c2832e5085f2f23e87da26e8c7a25d599b666878e1e499857cadae6633886e6b65f27314809d286c99628689197c8c9f63465f133529035623c8ea7c44523148988d7c7cb5613253b32d68bfd3b9d3b23b95b2726d87d61f68b5a6c95f1b28f88fa1f696c732496c51c0c72e1c05f1722f9d55482ca06230884e4829cfd7c4c7d61f6811626d88357c3c8de73d5f0b7c28d5635491a57c2d15a7c1cd4a4585cf71f787da73d5d571f587da7555f03280835a73f5eff4469d6f26e9d6d5bac9ba23e87da32096c70b08975097c25e0d956b71f58bcd59bc16e0d14d031d18609197c73a1f044471d59d2d110c65e110844635a8d021b74faf2348fad598ca1a2474f972618f954ebd48e4eb872e51e565f598966e5b18536597566f144966d598d6ea598851e5ad5efb1ce85657bddd9e12d5ef315985ad529c0922b7cade09f40f303c94a57bbcbd22f18a9d7bad1624548d4a4565e2b04f9e297b9d55a5548d4a5555ee3548951a352951d7b7c59a1325edb0fb83ea1b95ed72e18a9d3d5c3d63d55ed310e80d57b3c0c6048566f143966d7b2c0260635e130239e117b1c09209f5eb37ac84017b0d2ee35492e557bcad6577c08e10755d37b095de57b85365745ec37b09662150966d7b0c53a15396e97afcd5251b5ebb0c99c7d7adcad612e9e8f020841d12dc4b67a35eb33648e2978fc51678f491701889157abc57e1ef5eab3118a9d7a9d1d64769ea335291d15c3d3764de8d4a4df56e35b8970d7a7cb0e1155b3713b9b3557dc19e57d5e8f2c380c611549e301883427a349cf27889ce75e5e9b08d8c054c6cd4a4c6430f0c38d317a5c6123455e9318c93091afcf4a79b46bb1ae86bd5b8c7aa1eb96e17a3cda205c445311486695c3d70e1ec96e97a2d31a35493217a1d1f647f8d524815e8302a9e65179c6c218b85e579fc63610a5e7b04c84dd79dc0aa10c5e732dc84dd79bc0b27995e6b03180496f3dbce10a5e672bf842d798cb7278e5e5f02c8afa10b5e5b3c59cfd795cb3a6fa5cff25f9cfd794d45a2309451793cf0a39051fb23091f978ede3a1715e4b01983f5791c9ba3325e430169b1578fc12e2dc85ce78ecfd21375e3704b84dd731c7520e89cc578cc07a0849de92f3c99e2888c4e24648072f3880622a5e2f62a99f21559ac578ac55e47c59df6779a92687850e6b059df78a851214d99dd78ad9fa1479a75618d86268798ee14e9ac1618de2a62e85366185e2b153854267e452378a9a1a14898e978ac52a147985d623da8e623854e6765e27189826309886092f8dc3e3388be1788c46a11d99f1787c04200a818d786c2f20485e170209e132b8841d6d8c97e6d85e0f32c98cd3cbccb26a14dc33708f2d782c39a0e1425f25f825d781c3b67365e0309c9da11cdc7363815dff3789dfb6f98345) (ReplayFast.packedGroup 6 0x52693be0c982b209788be3004c4b6918c4a4368c6643550db3129a46436844601b8d5643990ea7408eaa3c950db3129a46435d4c2355a099312dc6631390da4358c4982ac6768295a476109a45829c2ae828dc72716dc5a7475a4771a9a463c9609b111806d691db1e52593ba32494861c994ca43890de3aa933a82594be8269a461118661827cbbe2e1609b4aa868638360973199d01691d33a324948625c89564ee9b1e5259cce52f8a12111806e7ea9b9e09a83020c181120f257e331e97e10b5c03601182d605e5a37691848e68d43630d88f1624d8a496f1c7b66f19b2d68cda2a68e86b668c4e0f0c5898638360931989339823d0f235290e9822dd864ce607381c90e50cfc042011833e75454bb20194b9432c8d243260875239485766dd9a4aa60830ed933981fd3c235293b9228ca12228607b28594a181ddc5a402548f5228d4a52360734378d4a43b606f0c594c573bca223389ced81ac8c273260032818a49337c9aa3374f5302980e63d48b315f9c0925f944e704c888a80084e503ac2de01580e93cdcf363e0606718c8429818ccae3b0c0723b047ef01c87ed79dc25279d605f6f48f75793c62a18240b32be80b2793597f05aa05d60ae05a60a997d817c16e475582b60a8542145998160ad83a144982965fe05a65f982e14a9989816c50a06260573a88e4d3b6c1c23e1436f3b68e060db5ebf7af9475782c1b67825c571c68676715605328482721c486f23e7604f04d81855fcc76a5fc4f033398f01243c272243604b05b9209545ca1254560473198a19810c02e060603f28482720d25cdb0ea9cd96d4ca160599b5180ec76a3625fef0ec9bf10c2c9ba0c254230ae83960cb9fee50854a30c5816623194a180dc54a5f6603304483050e2c1b60e25c0f0c59c0d80bc9b2210400b2bf8b720025e4f10b9e4e2ca602b2e898d1809d84a15b806d7e4d3063c941932e08b7a0648505769c09a1f35b0f71b86610b8c1d60b8413b04e81815b1c71a1c494d9513c3ee0fa86e9511ca3e5b148a70f983ea16a437f0df88a5149d44670d852669a544767c9a2214699d5296c99e2888a591d2c73e1d28609495ccb232a9b0d221cb9a22152532f090c930fc9367e48ded1facc3e18087e9493d44a5138d5651147431d09d2d3facfea509924d48fc3aa1f24feb3fa9256769844648f4fef2558f253facfee3fa8d4a49487f331487f1808c9ba75d5b4f0cc9b4d769d4264938fee3fa8d52355925676992517e3cba27c95b4f1da9b4d0b9c2ae1a182e53e8ca1e3fb8fea3e84c573158aca32f5d230b383870e19d220e4478f7e3999a1e3999579bc5ca3998e3a79b601f1ce85057eac6f27ea5ed723e88fe27989ea7b54ec32af8ec179ecb6a79e4ec324287ee3b08c35806d57a5538d5655d46bf1af8401805c5627ad6013662845e65e600f00b801e048600b6ae9a161179a4d801cc1217a60030688db23955fff00784ee1075e7718c9e75002c42e00284dd7fec9f60e45ff71c88f9d402c6764025ff328188ce7565fef088832a0e0542b0ed94297f0dd3e6df83167f041af0af839606b83817fac25209e47ff1ff883d7f9c3e20f984bd370cdc20815e776f48d2279d8a7617a5dcb1359bc210a47cb1d487c90dcc3260ac87260dc586707b9789155c5566194ee77728505040c98628481023b9951579fc46e79f5fe31d287c177ccc7e31d8a9e6fa9df17d0cbd60925e2f018834205c5a0f67b9a0e11d99c1155c55678b853614e98f178bc55662f854e78b4557154855614f98a9619d8667d0984e1569e2d7d0c5467f8586767f98661509a21796cc721915df77bb8bfd524dd3e6df949176bca2a2818aed740ca223388d0d3b7c93a2238dc5297c8ee297430b740832a0c24e0f09c94c5228c2723e747e774f9b7e1f948033839df63b7893222840ff03f88015e3c8ea7d0419b3228199110c3e21104fa731e9dad3b8c8ca2489e5934ec19e3b8889d270cd3a1c2819e23289c224d89325e389c63e949232328921351c76e3515fe315298557f7deee300592b60281ee64a4a832a08c2d7f4ddce0905df32d18cbd248dd3e6df819e0dbc36e0da893e2485c0b1d79df2702496f0478b5a25b4b4b2d29fd17f6c08e7d7496f26d896e0c15fd739b85cd7f4cb3e2a75d5323e9d517f3c2f21325b771129b756cfc3ee6cf443b03e9b65035c43a03548332d688317f2da6614a98a577cc44e16c47e706787e53c8c1e264b47e71f9893e228489b3839b7e3b78f1677c8899270cd3634e8baa1c29df60da89c22718a4a3c8889d7f1c8ca2818a4a3c59b7e74f9fc1712ca067125fc32139493067949177dce0e6df8ede3c59df57efc2323025fbb1fe8f69546c6f65465fb711280d57eccce27d55faf2ea85a9391cd6a39180497eac6f601b551709c8911538d5161c994e17e9c59e1325fa31bd9f71216c85a4bc5f9f5168d4a5185f9b19e86924ae4e433c38e417cbc75e7cb42670a18265752c5f27525f9711c9e811e3c78e)))) (q (q (q (ReplayFast.packedGroup 6 0x3fc4357337826226591021df90fe4678cda0d583964198ff21bc832228a884e28597ea37b8efa23c901d0d5c77e43f919e33682ba28a90661bc83222138a164ac9c2a45e826a23c8efa37b83562675103416902943fc39e6fc50c7337905a424503f2f39089337ccde40f8d5271a90a140fd0c61c483263549f1643f9c6a40f50ff09782a20ac9c827bf50c70988cde40083261c487d67c58bce354902240d825e71082b21de900d337cd5270e903e41c9f160c89cfe3c69be67e2899f7e38df11dfc2ba7204263337905a09882ae1df90fe442477f337905a09882ae1df82a2354899e71c9be63c69f1673f499f290903e31e817a2679d1244042634318c5a431905a40783224169f167e39cca0988f1a449dbe67e250c733790c643fc9b2320477f4198d521df9071431d05a43190663549c6a41c50c71bc83223e5a0a230986761a29bb6429505b2389d55337ccde1a9905a4318a36287833e338903e8149071431d0c6407a05241950c77149b7e3c590c63169f1673250c70c987125315087230a001416c99633787d64288ce22f38a3e42286a640e833e71c8a1e6f990923c6a069337c2da1e28d524168cde424505b0b6878a3378d5241990c6407504723a9d5540fc7d62f39185407c7d62f39179316c7d600a804601080362f390491dfc02a011804200d90461df9c41286c7d63168a193b5ccee40f49272678c5a249499741689964518ed640787d6509916a2638d523558a0a45c916e2f39f164599d5a09c8f1a3c79be67269c62402912650690fd3b5ced650991693b5c996451908645b8d523b59171421c996355914540fca420cc9d51265c99633b903e45b97be40797c643f86865fe9166526984e309949645a8a36754905a0cc9cd2421584f72289955fedc7626557c741089955efc9961d0917240f916e7818d4a45a4997525916a28d8a1e26591725adca5652dcce20cf499740f916e525916a781901e26494b643f868628791261ca905a265a06e42183aa5ef54b75ad94b645a56b7781901e449903e45b905a52e91661d3917204090860ea9fe152ec7d681154b740f874e45c8d4a45b503f52d903e421905a52e91260c896b64598c521d39d6e5f19172407916a1cb94c70aa9f1609754b740f908641694ba5ad916600a8a9601190fe1828c52188826a0a78ed6781917252d916940fd4ba5ad903e0118a96182802a31486221f2829d530c3a278254bf0e887cd52edd3a526ca1e526473f0e8873d52dc31676a97a5320cc82527ca420b38179526d16a525c44645c8d4a72e916d265c7d609a82722659165523ca2224754872d98aba2e39b8e7904dc33708a494f0c6f67db53bb2779f212eeccee4ee4bb72ed8a722ee53bf0678dba749527749d8d194eedc06346491b2889cb224687d62a7534308c81894cec58a1ef4b6b2da9ca94acc2967134f8b5ad94c1118d86e62984626134f3f75a8f890f5c3d62bf8f3d4abd79a11c99c51cfc73e1f0521b19d867a4ab52171189aad3c0cc463c04a83545890e2af8a81484cc2654546073228606199520f0a48301471c2ba0e59b2943bceca21e43830ae81b60e04a5f0e98a5d24eca160c58a2e21388c652c920e34e893a3818d2a37150cb769806d431ca1209c87227fd87aa3834fef05997f90efca1e3fb83bd1cdca1605983161cd9b2142fce0e1ea88a137cd4260984c4b19d92810d9c3163e542eb0c590c66c68365098cdf231290be72e90ca09890be1f3839a72e82ea0ac8df243b8c4a82283160eb91c62339d1a09750ef72e82627338df23129d95437c3ee75a50bf42f8df1432dd9e5234df343b9d0643794ca43b8c4a5338df25218c7228b82625258cda1ca92124ee82b20c99cce52f88f226087ce82097a62848e063828e1635b8fb634c8baa3b790ca52d521343b82621f2c39a1f250df43890de808826143bcc4a43890de098806e6dba0920c7c31e2d59df22e48bc62ff4df33128262767806e6db8df22d5a091432c8f228489ca21290c931fcc7e74250c33028ada3014263312826201b9b6e4309b0e4ce50c309890bf01b8c4a3549b6e6c39341098dd0609842eb312a07e4ef4263484878a1f3809a42f8c4a43092b2263949e43b90f27358ce6319862a2218dea5309c1609a82625348f8a31b86862d09c7a0ba93c27fc83a248650c31e287ce0269cd63398c6648490be18a8c4a352888637a826a098829a187841e6ed949a82290c22639d99430cd4a1e287ce0268c4a0c890c24ef83a26fd91c5484c78a1f3809a42f8c4a53392aa4ce94960c8872a0ab90e243794c237a94ca09a89921a19de25318de24ee9be60e88eea48451c7485921942fdd9e42f50c33129d9a823a0723528f7a6df8f167619cca22f888673589f270588c252e50bf312a08642f90c253091c652054c3288899e3139cc1471c78a2419da5439c3ae1f350db0eb91c5312e09a2f68c49435c2b2230825d312da46355824a43a9d424398eaa3388d3e1c29f565228c4a6c79842) (ReplayFast.packedGroup 6 0x352844641c43570d590e605e46b33529071193cd4a3fe43572728996010803626d9b260d5835e0c981ce193898a3529fc64218ffa3c59f1a268464f0c9802a010818221390663fc90b205988c6067949236e9cea60043570d587ca3f2435727283561f290910d5c35626d802a0108182265884e05e81a628a8a9623e80461f680362628a064218f163c69be6193903a29086b21ae83124bc891e41246bb223875a60d46b33369ce641c464f1a9832205997ea57295c61ae8efa60c86b2182864e60f4357265884e272817a28a839a0d5909226290863c6891e42292f2336844642849a36df92a23f7491f27289961f589a2288891e09a87ca3f288c628347cb1f28179283c35640e90920598f99272c17a78189c9223dc2222349cb05e828e0ee8749266d2a240386523f745236a69a7e14d99e5082da8e69c8536676417b148820a35589ca05e899a50983221bc910a40a867a1c39b2662390b23fc85c21ed8eba270dbe65fa499b26689c21df942645e49c31a4a0a20ab9426442499b26d89a62668d56272910a7e6902a829917905ec9c235589ca5098a0e3248a3e40a817a266917a8149d12424417b26486920c887d605e949e0a8909282887127da917a09a948d1d2c7d600a87da00d89a609888e21d24a0f5098a03353919d272d42641949c323e87da26d94463538d56509919d249c3960ae8925148c20a0698996509918e41b83221bc892e46085223fd88ca26ac1667c045231f5988e721903242ea0521a2909a82882ae148911124bc99a1dfca962a68a8e2a2877d249c78265549230e59e09223c2ba32648332e88df11dfcc6624642d76109f09082c20a61082d51d2c12220d42d70699f0a0b5420b42083260828fe6069915a265942645486972629fc5082c20a0b5d426454420b0699f0a069820a265984242a915a62388ea40682d61a588c266745237449f09082c20a3f987d6721437328794b50b5ca460f1420b069820a7ba82631f587da0b5420b1a9820a09891510b5c9a62388831098ca3e3388a1e610833d082c1a64568996232898a0828a4a3c59b7e6ee90fa4a89842420420b2829055069c52231e8a3e08281a60988372454874e4cd89b20b54373148837209889960928baa3388c7a11189c270e90810d6c3222829cca05886f60d6452326583721d288ca09881a6082888e3368a2a1f5884e28185224069d5a3c68bce45292f20c89055148c9960dc874a232826208281d21a987d600a8a920108a8a2f39f263149f8e0619bb632f87ce141841e2fe8522026474b2658262069820a0dc888e2a580462a2915240a901e314877e42487be7e39bb61d28f3d1dfccda074877d223d03646788ca2239071194c326194488f0c89cca3c69be62488ee90dcc37222390463fe49231f5826a09c8926461488f111826222343730988372223d0463f947033c590850dcc372223802a011804200d87be1d4874641d43731c0892222383723f283ab1d487bd0dcc37252f90390dcc1a62658cda2638c721ca83720ab8a2a0c89f167568f163c68faa34c8ede3bd88f20ea83a21d4964d248c88e0698ff252f9091223c7020698996767892e248837231c82aa1cb83263368a2a40788f22618f7a3818e0a3858dc635b8fb62238d31248c72e0c981a6248492f1cb8326069910a248c98e71f9b7e0dc8f167c58a491c0c20a3f0820a767900e1c094be40047031ca820a069902a0c982b21f59f162f3825e408420b08286a60118a9618a860a2a29f8e71b8c523cf436f07b9e3d082d88e26e81a6098899601080360828fe643e96ea320908207383ca57d420b6c9988e0db87ca7078a8e00d90a61158fde069910a265802a011804200d81ce41d820a1cb8fa6446420b06788ca64c991a248847a11b82090dbc36e25c9c190dbd88e1d18fde069910a1c2899600a80460108036720911a336836e1d490750dbca0621388ca28a8326067836e7f1892e371431b0c694a90eac7d640f43730dc9066284901d0dcca0a2808c590d5c3260c89039069c26226581a60d583727fb8fe50dcc37243f90810dcca365ba90fa1a98a2a1f5835e0c9819e0dc8e162f38a1e415833e4528cd223c8a1221389c90d5de06069423f0678fed069c9aa0988996069823e286835673690890d5c996069826208f8356213802a28680460a78a361a98a2a01088f22839bf20ea83ba40e81823f2832209c88c60598eea6088dee2938efa334833d0d5c9aa736900108fd082286914a406905609c804600a829e0108a5e3f981822318166608980e29391ed069c26226581a622f8702406823e23b8fe508fc7d62f3914a28382aa21383260d58d3a3348cda2ea823e45847036fc8a1e1f58bce0c9835e28d86a60ee833e3348ce21c0877e3168fa228583551dfc84e0c98a2a28392f20d58e063de8ff91c0c84e0c98a2a4088fc240d92f238187010d5c2aa7d4426341683564318cde098899640a877e71a919d1dfd01e336884e0c98a2a4bc8e061c0988e)) (q (ReplayFast.packedGroup 6 0x1d0ccf682740d703d80d51cfc98624347271469e791c0c21a77b46bb26195151acc85249446972af87ed194c56a784464f73d8035136df0e00d44972299c090edc8a66cd43a32879d790e7db1a5fa43731d184b50c6ca0a0c64363113866d0d6c6fa7db42e701e998d066ccfe06642d715582d315e8df10a3c7a2172426377494a5081cb7239284d9057caba6c541030578102683846e11f99f9057c15e68d84861259a3d057d9c266f84a26724103117846a48540af2ae9e41011c4a22ca40370119426040803633b80ae057826208190e1098c03602b8102509804605787420988d4a43c426333b82072e893ba3f5415f4549b1e7c14047509810200d815e0d780ae2658046098831605b828e1d082d23fc870206788c67f08dba6c9820616e90b10b4c3162629fc6193428f45486963f94047011826341587421ac9065011c50a78783161f5802a2a2816e6239c8623a892e209841e01188c2421985e3c69be67dc853662d404700a80460a7850a787917a40a8272607981a14d9811040d42602b81023558a01040db1e00dc15e0d780ae0408036448826244d8a363538372450426304080364488d5602b403702b810200d91363528446450415f04082620a3815e44d82d248f91210b4c35a040815e0a3913602b82620b4904e4048a56448869252e8ce25e7912e43d92823099c310b4cd4e450415f0a3835a0b4826202b815e4548762419902a0b5917a09c899244282e63789be66d390e21be966d057c0ae0a3835a0b4902a09882d6419917a09c876244286860cc8ed627f899226582e64a08de23098ece7318ff2231815d0b4c2d2098435b0988a4202b8c9e0ae835a0d8839e26b9cde326439f0d882620d696620a380ae28091510d8d842098435b098828e040913626b839e6f8810245080ae0d68d4e448435b29089ae0e78c9e1ae89de50a428f0a38261057c996213816605788790b5ca223b5428f02b8c9e0b580ae35281020a39ce6450428f02b8d4a5989ce641c90361cf8ed63fe8a227809185098c10241f826242080ae3539b1e42842630409d0641f403726987d600a87da00d828e09888e220d83ba0ed81210d1c3160da430f1cc8c720c397a502bdcba02b42d32878ed508fc1166d941a72aa82d105ec27240240af02b988e26580ae040913e40c9426463817a230906e7328f1a3b39be63c59b7e281884e0e2909a0c5823e4449b2e069915908fd06e00a8a8a7d69d4a10790ea787816e7dc887a154982505ed03226580ae509918e230906e7328f166df817a0e89c0e42641a72309cca3c59b7e5e98742469417b265810244f80ae509918e23083c60cc915a40c918e41b9b5e06d876a44483920ab8676256947e1df918102bc0ae05e874902bc10244f80ae426833206981963fd876a0e4895a463817a40c877e41b9e0246041a702b909a3fd817a40c918e26588ca040913e3b59b4e41b8a2243a9cca0599d2a4608f1a09c920a6f985460d140af3fd817a40c918e26588ca06782aa41b831602b9cc905ec10244f8996010803605e81ce069909a3fd918e232819e41b83160d58baa08f83ca0d6918e0d58baa6d0893a469435b24d893e0ac889a444836a1d98d2e46943572828316232819e20087e60d841a7265817a426803601081ce069823f41b8ff600a804208f41a73fd817a4268996067803601081ce040913e00a83b6456906e0608a16528816623186fa60290ea293a02905ec10244f817a5fc918d05ec10244f817a6c791a505ec10244f96623549159040c10205e81a6265875a0d690320d591a63de9b7e3c58652509918d194c98e42143570d690321a98356194918d0d6de06463835a1c991121d391a6336835a0c99cce46088f273f9dae3c54727781918e0c987260ac825e73391811d6c102069909a0ea817908fc18208f465326390863c59b7e6ee92a2444435b232988e3fd43572878a365ad41030d689ca0408ff241983220d5902a05e86a62658a2a2138a16059865224b919e45e8cda23c9db680f470300a80420608ff2419899600d83c2073823e424410305e8356272835a40a86a6194919e04090921c0872a53091091c0c3a240a906600a80461c0829e45e82721d4994d1c0c77e2568f6d040c35a27286a605e835640a86524679066040892e45e46534198a3e7399d2e1d38ce2424870a442833e1a18a2238391790d6c35605e86a6265898a1d6835a19487ca28f9ce674b8ce21c2833e288888e7ae9b7e1c0488f262888e72790851f2c6522628d4a4218f166df87ca52f90a11f2dd1a7ae46531119f110d6c17a0d68446193435b1d68a0a262835605e89962328a4a3c59b7e35287ca0d69036739874e26690010d6ca0a26288ca2928f1e7268f1a2cd8f166df835a194888e43c91864849c8d223c02a011804200d9ce61d3908a6de90751f2ca0a26288ca2928f166df86a61f2835a1948a221df894e2239ce643c891f3199c8d223d4b642847cb1a9903628f8a2273994b51d6c17a) (ReplayFast.packedGroup 6 0xa043736f7837257e965616596710f5c51604b9e726ea8e5e1ec973a0ebc4a217243730a084b25a542837a79695081c7a6259894a0c182063e49591081c51607b849e4a282060b79641015c27a01582820dc886e56f43730558002145857625e849e21b97210a0c002102821f1458df1015c002145827a2af87d204b83e223d8966252893e087845a12c840a0a0805609a890a0c192a60b787ee57095962bf9e720268e4e19d8e3a10a405712c845a000851604b80562dc9e723968372564959e18383d630495a50dcc51604b81ee0dc405710284b200089ee27a896225996425d096aa738860e1b997061ad80550dcc75a79887a65a5428356a97261d69691087c3e224f8002145827a2af87d204b8ad60f688fe23e821e0a096265c980961838b7279c841e0dc96ed0a0c27a00085160f8893e087812e0a0843207b83ae183962a59087a679843af09e83e224f800208785160a0843207b897a04b89ee27a86e613787a60eb44df2b583e223f88fa258896679897425c186b678e8b622a78b0e19a96aa18c943110cc002145812e570959256b8b7279c860e1e99e3a39395a60768e7a1ad8c1256385e66f295b2165959d0a0c3e22b588fe23e849e11b959256780962c38ba6107421f309890a252896609a8306145812e23d86220878342358931649b828256a972607b9e723659e2d0a0c8f6127888e11b867e567864a4d3421f25289660c188f65c295ae200849e4a4406b242806a00083420878ec61a5421f04b8da63768e5a344828279c965258482da08743fb165815109ec27a2e89eb50ebc3e224f850a2af87d20f688fe23e962a5d0860e2dc96f213783733048e4e3ce8af22e9427b30989a1000c3fa59689ae000405718c9479000c9ea2748d1a0dc83fa596865215a80025b096b225889665af87a601586125ae827a7ad84ae5b4968a19a86323148cb253a427b58783fa596805618496ba09489ea27b86e6000837215a96c25ac96be1e9806e23d94a65b38072194845a259894a56883060b792c21bd8c5209e92d23728cb279d96d212c9689015d6c25ac96be1e9837223d94a65b383fa596865215a8002587896625296de015890a2af92ca0eb8305000c3fa59689ea2749e9600043af11683720fe965a0f888a67ad84ae57f96d25a28cae797a05e30d40575af837227a88f627480565b394a634740575b789ea2748d1e0fe965a0dc82de568856a7ada0625b4400358796ba0eb800211696be1e283720fe965a0f882de56888a612b84ba57f968a5b486327978e3e3a48cb21a740030eb845a20f961e5ae82525af878a015968a18c869a3a28e8e6f48d2237385ea7fa8a760008431015c3ae116883e5ae961e5af96b20fe965a12b84b256896d20159fea35f8e9624345d318b86aa17485e120fc3ae0fe965a102961e5b096ba5af8df21bd889a18c968a12b84b220f489b0fe965a102845a5af878a5b096b21788d223a2869e6da8cb20b796d27ad95a10ebc3fa596837227a89d21948d190dcca0e0fe965a0eb96b25b095d615083e223f88fa5af8a1a15d88ca0dc846e28043730eb88f623288225b396be28389ca57596c20fe965a27b89ea2588966226961e0d0931624296de18496ba1b9930e1aa83725b2489b0fe965a0eb808222643730dc968a19a9e91232c3fa59683ae02088f624088ca5ac96be5b484a228395d65b08962252961e0d08cca32c931d286d6b20fe965a7ad897a12896d1283c3ae5ac96c257585420fe965a258894a10284ae12e96be5b48a0e587834228686125b78cc632b933d286d68a5af896225996ba19a86324c94a0f5b4968a5af83fa5968962259894a185860e5b78cc65ae866a32b863252243af5ac96c257585420fe965a0eb89ff1028df10ebd5d656896b207b89ca1e296c215083fa59688f624089622528a0e15d84165af849e28686165b789fe5b48cc632b964a48083ae0a749ff5ac849e27f4a1b56896b25af849e5b095d615083fa5968966252961e0c183420b7926527fd6b20fe965a0f88bee27f96da5a29bae7e549ff23f88fa27f4a0f5ac897a12796bd087c21e7cd49cb5b095d6272961e0d096b215083fa59683e223f88fa5af87a601b85761029312128846e5b48a035a289ff2c38ba5272c3fa59689af27a86162748d1520fc8f6257894a375883d268c9ea2748d1d266c0862b749972ab846a2be8b2d24fcb0624f494f80688c256243fb5af80775b096b214d848601d8e1e39883f924fc8fe23e8aca4cb43fb5ac96c21e985c901dd6b212196c214d83f60fe80762ae96d501dc8f601d80665b394a6575492f15b8df1243ccb21ec86a1232c29e0bc9649226c89a59248a701e88fa24081367de489b23d89020bc829d223d62e0b795b1200d62a0b795ad1fbd59e0b796191f9c51263c45331f9853261e852e62a4533156853269a47e762f9a7a14a9ac51f2c41a187477f23683c91d9cba6634415f0f4815e6c0475b2dc9e826f084dd1d2cc8a2c242b70ad98b1))) (q (q (ReplayFast.packedGroup 6 0x5a396965a6862e1aa9431021c46e12896a1015c96627b839223d842e38d8e3e6f48d9a3a48e5e015879a18d85c64c2943a1a68dfe4e740575cb962e245960d005c00e0008b7e0fa815624080a2142862615e80860058af22c584c20408172015907905cc61a00380021a985f21b381720dc966a585965659c834218d930905cce1a3899bd23ab820679f972e05c962d081d69658681731e983421bf40572588966015415358f886e58c40a300380022df83ea189858602180a204bc53a1509669021c8fe23e9845015c586163866d003c1560038056134808608740a3130810225e40872fc8575019c0660189615011c4a2599400f00383ee0158046028893e58d88f6257894a21996322b7808621040a305585161348151011c5161348156054800e0fb805614584d2258894a24f80465cd97560d0827a184971a331975a1288cae4cf840a4c740470038056055851613481f6011834224b83ee24f973a2dd88fe23e8ae20db8a9e5c28aa632b8af21288b2a3c29fd5011c1f60fb893e2dd8062145812e23f88fa05c8d9e6e28ea2028973a49a966a2b8836e2a7970a2a98cae2bc8045028c12e01881f614581723688e6a0558df20fb893e2dd84d223f88fa15b841a2a78b16028971e5a887a611b85c5028c0a211d84a25a440a31eb85d9003c056003851604b84d205588fe23e96225bc80a25be81f678b8da239a82062dd8df215b841a0f88a9e24f8b165bf968e11d85cd081d6fa21a9701028c05614584d20558bf2054406b23d8dd5015c0a2003851604b80565c196f25a39e726ea8e5e5bb87a611b85c9015c3f2028851604b84d223d8612087840a105820601596265c996925ca9e723938e3a7e595aa01a8281015c0a20fc8206087840a23f89021e9805659096aa358834211b974e3e4840e4c4405702883f208187a6184851604b84d223d9e726ea8e5e0eb84265ab96a20158405109c51602883f208187a604b9e726ea8e5e0eb8e4e38e861213488fe2408afe11b9f9610a9e6218a81f618286a63e4964658e843220a9635081c612145812e13496965d097465c2846e081875a5ce95ae01588225cc440f1a98d010fcc516134827b055892d028c00e02896f209e836e145812e5d0970a59a9e725e183710dbc6125d1427b02884d223d827a0db973a0158dd65cc436f309862509ec51604b82072a997425c29e728158af61288cae2ca40a300380a21e996265bb87a65c9834201887921e9851604b84d223d9e723938e566e28da278b8d1207b85c279282061848dd656a972a5c584ae0208069081d67216595f9028c00e145812e0288b0e081964258e9e726ea8e5e0eb9625081c51604b8d623e486a609e9e720819baa5bf8e5e0eb96ed09ec8fe240836d028c00e028827a1a98f910dbd7067b1974d09ec3423588062145812e08197065bd9e723958da234485965804207358851604b88fe240860a19297125d39e723938e566ea9b8a3688e5e0dc9e2e0eb967207b974a18495b209e9751028c00e145812e23f8902588964279c9baa397820618280a219286ae58b420713489ee27a86e21ce800e58885f213489ee27a86e2145815601ba0261028456589859603195f2564849e6f740a304b85165909e726ea8e5e3939b8a003962213496260dc83ae585963a18484b25918206015882258c400f145812e13489ee27a88fe23e85de00386b61b980a2589861a1889b3e1e98aea0db964279c8e4e6ea8e3a39783fa0eb961a58e8b0e12c9ed60818ba67ad436f00386b627b815627a84d217786e602896266cf8622145812e0db8af22c18b1658e961a1288632772436f005815315d8df1028c51613481560d0932a15b840a4c3851604b84d63e48e5617089e1003c00e0fc9f31005c8fe23e8ad9003d66a00586c2028800e5cb859a5d0400f5c285de258896619a80a25a5846e18c84de054836e35da0060038252109963e38d9bbe2da436f38f8e520db8a7272a4153137863211b83e200586c21b18516134815627b89e623e88f6240895e5d0972e15d932625e94823e5840e168929a05480d70358049137c6320f888fe23e8ae25d08b762a78af20db8e366e89bbe72a8a7a17a825258a40a35c2851604b9e723938e3a02883fa5a54407375969d0fec46e18c83d72bf84290dbc46e81940a304b851679c8e562ea80161b0836e10684160288b0e0f540a30f8812e13483da05589ee27988fa23d89027b58ade58a972e5cc806209487d235e80a20fe80490dbc36e145897a128849e5ce9eb656b436f11684ae0db95ad0a0cdd65c540175c2851604b84d20f6815627b89e623e89020a084de386837258a8062094840617b85e229f8a7a18a863218b84e2393801602896960f98b161678456054859a012840e59c44df6ea84d50a0c2825d0440735d8e521354283145812e79c8e4e6ea8e5e1ec83d60a096290dcc06612183f50a0ce7a6e2851604b83da018825217885ee18a863218b8a6a29f840600580a20dc845a) (ReplayFast.packedGroup 2 0x583ea27b88fe23e8902258896619b839218280561029c2e05c968e5a5969a18b86aa51e417323f8902182817218d93ad05cd6f65cb962e18c83424c9405723f8902258896619b860a1888c26021800e000897a105817225e83ea23e890201584ee30c417323f8902258896619b860a)) (ReplayFast.packedGroup 0 0x15c00e000858e00380021648b062bc8a86))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,55399466),(2,5378642594998538279),(3,14519686682125),(4,14315832778760),(5,4312876436150313485),(13,105667),(17,7435186610655780),(21,578959357921364316587841549),(25,14521860102661),(26,55413413),(27,25814925356),(29,14522641568805),(31,5922058382938758),(33,8177296429310505),(38,7470928281763884),(39,125164),(40,4312876988077466125),(43,10281332988987913),(44,4229353627995663),(52,26757124263),(53,936820947927089672688772),(58,9292596615844358),(59,7331702757995153),(60,22725862023),(63,22722190471),(64,31182112809),(65,19657938711054),(75,14521834166797),(78,20841568900),(84,8318037968037901),(87,2697482933075846384132),(93,3500891359399975558),(94,5047133657292880409),(95,11842739051140),(97,16305880372356),(98,45162637),(100,2310120247737564354731),(102,32812922551),(105,567737355584178609475618),(107,10947106513543),(110,23123008132),(112,6836922119429764),(113,1792762621682012202116),(130,7330053738224170),(131,9575653216363016),(142,11014615142413),(143,20574709905),(146,66974446),(150,109077),(151,1750392832935080982),(152,4277589541349825160),(153,49099411),(159,7614420869517444),(162,1968078748045682224273),(163,20899189512232),(169,66968766),(173,4402419562538360844),(177,25543392915),(178,6836922120737924),(180,31718447148),(181,61950092),(184,2584130318511991168525),(185,11839114910345),(186,1749582213826227220),(190,22724817541),(191,16995225774216),(192,33193800340),(194,8774262013637265),(195,4476813809827357),(198,1750498386051349014),(199,17137232331929),(203,11016496292491),(206,6838643331773073),(207,8811378325157022),(209,19662099986958),(213,3876957330356753),(214,5119330611738457105),(216,16936045473430),(217,4087236379032089),(218,19662099985422),(223,1182643179880373492203151),(224,11016497345169),(225,4041993743646666902),(226,25140739729),(227,13078217174158),(228,13078081645710),(231,19730550502417),(232,65651373),(234,98975),(237,2198664035711895280772),(239,17553715969176),(244,20075359784997),(245,20218438504487),(253,20072003291652),(254,10351840919839271),(255,66952906),(256,20079519484420),(263,15691170269828),(267,20217226874374),(270,20574709895),(272,6838850032587429),(273,130753),(276,8671254341561479),(277,15829951401606),(280,5851894564016652),(293,4295462238818219150),(301,31320526473),(310,66946705),(313,1025706676258529615366),(320,8812479994762427),(321,16105367230090),(328,8385584908753450),(329,16240656545837),(332,16240650248237),(341,31718447149),(345,31858448013),(372,591432867635367262229),(379,21043475932690),(385,16724383329942),(386,16655125669522),(400,10915271776421398),(403,66953411),(404,31853726349),(407,50689696),(408,13217269045277),(428,61710543),(430,23380213643801),(431,2003119425784651268),(436,4456676824486320267),(437,49903267),(438,17135753573000),(448,28103220877),(449,23932512403),(457,20493046666767),(461,2291114744494609),(463,11969020128410137),(464,17555203658922),(466,4457805617201508002),(467,66945719),(470,2001149307240846345),(472,49114783),(473,4367591989247302306),(479,7367784510340240),(483,49889345),(498,32809247917),(505,4256331288622159372),(506,33619830459),(508,65373346),(509,65399015),(511,15973979621512),(513,31058927306),(514,2198916836179791387780),(515,8671397023425174),(521,15421656855129),(524,121388),(526,31193139336),(529,5522757997423781415),(533,34289608379),(534,7516303142906246157),(541,22829382797324),(543,45434508),(545,229),(549,27836104337),(551,11759150178276366),(552,2994940296313369),(554,16383207118022),(555,14321487285390),(556,16383207117966),(557,16383207115918),(558,16383071587470),(565,25550480538),(569,11300513693053964),(579,10984747300048920),(580,11970670340647444),(582,4404043690497125026),(583,109229),(584,24603603601),(585,34267280017),(586,16797136160916),(590,4473848262306833),(593,7642263195390348310),(595,2347211963672827588689),(603,26351055508),(606,23129511976),(613,48345927205),(614,31865277065),(615,127532),(616,64084179),(618,1750392832666121233),(623,16311525660298),(624,28664082478097),(627,114349),(639,44386860),(658,24202299093072),(660,30255718603),(662,8777706860020898),(667,66952849),(672,215649430980113407581558491593241),(684,221977),(691,119525),(692,8598475693652016),(697,32939018893),(699,7444245549811277338),(711,2051487103507484191878),(716,48349893160),(717,213845),(722,16661581497506),(727,27971654798),(736,27295045803),(745,8530935482505890),(749,49156775502),(750,31725287090),(755,65383108),(760,17554119163042),(762,17551438220433),(775,4385324640052536982),(776,17212950832818),(778,34279883938),(783,19597013317151),(786,4087237056412185),(789,65395429),(791,65653461),(799,65392344),(808,923491852253352173572),(809,8600948530509836),(815,65399016),(819,2092913037880341012),(828,8989294401258658),(836,4829585862192536068),(840,199475),(844,13449173917031486),(845,34291182830),(847,34291178686),(848,34290130110),(849,34290130107),(855,17005708940430),(857,7081983121665035268),(858,6838640511356036),(859,7588219999861902358),(860,20149464254508),(864,208749),(865,20555726346280),(866,13081841052814),(867,203529),(868,207625),(874,199439),(876,207631),(879,217873),(880,896327513966534466572),(881,7516303143849202714),(884,203541),(885,55675557),(889,127720),(890,109204),(892,88108),(896,10032021148561456),(900,17557071953058),(903,201509),(904,20141394907152),(908,3697113087087108),(910,203559),(912,188199),(913,2309344500427554098308),(924,20280848437264),(925,20143409485864),(927,15973979627656),(928,65399961),(929,215863),(932,204601),(935,211771),(936,203625),(937,185137),(938,17556680574114),(940,208769),(941,16661983364258),(943,2300843185038520583330),(944,16136833557),(947,213837),(950,1792762621681474276484),(952,3418735867608593),(953,4295673070035752614),(955,66974903),(957,7444104811786046486),(958,7444245549811274778),(959,7570346339377648666),(960,124599),(961,204673),(962,208745),(963,208751),(964,215929),(968,5000311534264841),(969,130806),(970,66974879),(971,11698578946090),(972,201581),(973,27022487767097),(975,16798200715432),(978,151333),(980,2165424931137655300),(981,39487557129),(983,6767926818665001),(985,1967305861525428264),(986,54365329),(988,1750498381620848652),(991,203637),(992,25579378755641),(993,1792762621681473227908),(994,65383074),(997,4087236378506265),(999,1659510221278818836),(1002,211839),(1003,31195242180),(1004,8989020591850658),(1006,4848197706489269252),(1007,55661201),(1012,156459),(1018,28491950096),(1025,8952248132759136),(1026,9857680237408788),(1040,50689719),(1046,65389251),(1054,12806293366930),(1057,47270113359),(1071,2995146723179033),(1072,4422058226711889058),(1074,14591654395948),(1075,17004905996424),(1076,11979542804607061),(1077,1750392764221898266),(1078,3482841708711917584),(1079,125091),(1081,50672273),(1083,14503395373126668),(1097,28664757762586),(1137,25140474513),(1147,115420),(1148,23128775306),(1150,3716886976109236240),(1154,7434744929804),(1155,33193800325),(1158,4473632996450397740),(1171,4475465348847531048),(1173,16798722586681),(1181,8319554378892450),(1185,6415121025106489),(1191,8741145934869076),(1192,38401764895),(1195,2996169743511343652),(1197,33464600712),(1217,8989020060222626),(1222,7892861297381404),(1228,16383071587487),(1230,50681487),(1232,28096676493),(1237,8949346196026908),(1254,17556412662946),(1260,62511273),(1261,8736602387934743),(1262,120987),(1263,14501396589853201),(1264,5119330199421596689),(1284,211767),(1285,65399023),(1286,66942647),(1287,11839114384521),(1288,3771846210603000457),(1289,225),(1291,41759377),(1295,4041640382981767737),(1299,17205419656858),(1311,1750392832129249814),(1313,3912961640909321),(1321,31865277069),(1322,19662099986966),(1323,31186573993),(1324,1443936260684524561),(1336,1958820193138477399583),(1344,4583128831501838390),(1350,2069500651668174559773),(1389,14871375720072),(1396,29973616685),(1399,15691170269837),(1403,16034767653517),(1431,29975201837),(1432,25953123993),(1457,4474127646628019743),(1464,114241),(1475,8953903055929372),(1500,23124581002),(1504,24754742676520),(1507,64836241),(1511,34291150495),(1513,19670830431773),(1516,4261783715721736),(1518,8389854532038313),(1528,66974395),(1529,4511425704496552077),(1530,19524392072209),(1531,65400052),(1533,20493313791503),(1546,22859030573),(1552,130719),(1554,22860077101),(1560,15964967063597),(1561,5638853448966669),(1585,23264054408),(1588,61978811),(1591,45438116),(1610,3752000702277491721),(1620,54367374),(1631,17061789063693),(1638,25543344701),(1655,15965778661421),(1676,6274522838491174),(1706,130623),(1715,8950049109503552),(1733,10280714513697284),(1734,147229),(1735,130747),(1739,19662508932637),(1740,7894104281219645),(1742,25028545501227),(1743,83604),(1745,106143),(1746,17205419661978),(1747,49109663),(1748,22825487317521),(1749,181021),(1750,32806906516),(1752,7984500744212),(1753,20574709896),(1756,31998451345),(1757,49114759),(1758,9859950664497689),(1759,211743),(1760,738988346639628114956),(1761,156453),(1762,203557),(1764,12673603213488680),(1765,26486067365),(1766,25549431977),(1767,1659615777616837140),(1769,14864923570824),(1770,199467),(1772,34274635417),(1773,65398953),(1774,130743),(1777,600638190021158911517),(1779,1839724165220814887),(1780,199463),(1781,156429),(1782,17205419664531),(1783,5478632319866641933),(1785,213789),(1786,8777776389260450),(1787,2092772301059929108),(1790,174873),(1791,2093088959872381460),(1792,19662509981206),(1796,8596687921635373),(1797,17279518606498),(1798,127734),(1801,45435020),(1805,16240626391589),(1806,66974367),(1807,66972862),(1809,25550483114),(1810,47270113297),(1812,19662509981209),(1813,2995145783654937),(1814,10033394724647446),(1815,9893138809500692),(1816,9998692604721684),(1818,130809),(1819,127657),(1820,9998211568384537),(1821,109243),(1825,51466897),(1827,125101),(1828,19662099986969),(1829,8777913827689634),(1830,215833),(1832,5174288396266005526),(1833,64075931),(1835,22722981012),(1836,64083676),(1837,66967784),(1838,249),(1839,8600822928737442),(1843,109209),(1845,128213),(1851,34281456802),(1852,14868009003144),(1854,4185190698962670092),(1855,47270111824),(1857,99003),(1859,4439367835580984991),(1860,66940575),(1861,17143955555490),(1863,9857472864203286),(1864,4041993746869204120),(1865,9575584496886286),(1866,3418319381340686),(1867,130750),(1868,17205015953050),(1869,6782042341648674872),(1870,65386683),(1871,211791),(1872,66972910),(1873,9857679023157780),(1874,49114797),(1875,34290919640),(1879,4367839247170372770),(1880,5174288396265999382),(1881,6781620129186754616),(1883,65367705),(1884,33484826777),(1885,33476936866),(1887,66972879),(1888,5066202005209113622),(1890,59091664),(1891,34273579673),(1892,970295053705856420868),(1895,98999),(1896,6677205362705),(1899,14539542489505306),(1900,31724493452),(1902,5138402540597583386),(1903,34283550381),(1904,62496937),(1905,6782050038636392504),(1907,6836920374337156),(1909,31724493476),(1910,7894171539812496),(1911,4512130080474487458),(1913,22989052548),(1914,19364911748),(1916,17144362927266),(1917,8530867040388258),(1918,28664082475020),(1919,19318233638924),(1920,6677205365265),(1921,59081369),(1923,9636994643980),(1925,16309645560457),(1926,54632138),(1927,51206285),(1928,11284102795815),(1929,16800081865892),(1930,44911245),(1932,37558921),(1933,8315216164053037),(1935,3908838338076685),(1937,33484820633),(1939,16655124866103),(1940,4042486463483641896),(1941,8777776390046882),(1942,5588936221332884502),(1943,20217629527567),(1945,20218434833926),(1946,3500680253165605508),(1947,2001853407536631311),(1949,7009610039469812233),(1953,4583551737482203152),(1954,8952246238990364),(1955,15691170269833),(1958,16386416255625),(1959,16036109831814),(1960,7891212029933584),(1961,8953903043328016),(1962,16867739141282),(1963,50681511),(1964,18224093612548),(1965,31317904009),(1967,4584398361429312040),(1968,4584398359281828376),(1970,23128251018),(1971,5922471102452356),(1972,34283291810),(1974,33603536538),(1975,16455143608968),(1976,4584398364667838522),(1977,4584398367353776192),(1979,16662251275426),(1980,8390192623328397),(1981,31323410057),(1982,16312470165133),(1984,1750392832666121228),(1986,17488084303969),(1991,33464601736),(1993,127724),(1994,16244139915320),(1995,16380382239374),(1998,29173310630),(1999,28509047465),(2000,66974415),(2001,45437580),(2002,24607281800),(2003,4583551040603061791),(2005,34291178679),(2007,11773214268036),(2008,8952244241743956),(2009,61984913),(2012,19524396268058),(2013,25144150156),(2015,1792456658726997795462),(2016,31724493481),(2017,15829951401615),(2018,19525067356698),(2019,127661),(2020,17554933384354),(2021,20218437193225),(2022,4041639283470139961),(2023,4583551737476186152),(2024,19524262050330),(2025,16455137828488),(2026,13217241003549),(2027,22860602479),(2028,66968759),(2029,6979101910438023),(2030,106129),(2031,16248977302157),(2032,14536653842168337),(2034,5990972183830573),(2035,8174410238603925),(2036,1921961886897453207684),(2038,22994559117),(2039,8530866498274466),(2041,44385928),(2042,9714395154229764),(2046,17274131786894),(2047,15691036052107),(2050,6907566392113193),(2051,11565311006345),(2052,11428923724325),(2053,16317833628297),(2055,8246431608559242),(2056,33471153305),(2058,57767597),(2059,17142342847624),(2060,7611458537466001),(2061,4256187252598905352),(2062,25140472974),(2063,9998206727893516),(2064,19364384388),(2066,3806589404076573),(2067,16305880898180),(2068,2995146320525849),(2070,37820973),(2077,10033602097852948),(2078,5436899867153),(2085,66967765),(2088,1533514919464677910),(2090,2995146326817305)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s25088,get4 s25088 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s25088 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x184873a2ee429b1ee87e60a684e31ee87ce1a993421e98c010a6c7ce1a9878a0a6809a1ee85567ad88ea1384803200883e6298546636483f15685426ac48036a998ce1529ae51eec7ce1a98b922e687ba0fa9d9e1ef9efa807801e00e9d060a6829e163857e41e841e2008bfa12e9fd1209c5fe6f647bb1f687de00d88de1ee429b28886a618a83ea2e09d9e1ef87ce162858e15f84262218c667359b5a7899c160a6841e2d08803301823613247f70c89fa11fbcbd22cf8c051f9c6c62ff465f19785051eecbde22a47b718a8a9d1e9cb7e04f879b74185051e4dc9670646ff63898ae14d98591b1c58e1ef46c31788c011abc3ea17846ab35293e11a9cba21ef869f163869723a8c0119ac66a6829a861439aa519ac66a6998536674466b147851267b46333008b06302462f08c9fbe2c18c0118aca223398c42345462366e99be14499c517ac5ea68b850e68e45eb14d851e68a44271f6842600d45e75008d4a4ff45e32f780367bb45db2e89dd5174c3160aa9c5a80f45c700f9ec915ecc521fd4533704853263e85166a74533150851262744ef13b847611c977513bd7621299875120d76a61b848262e44e3090859230044df620989e605843a62244d71458512633981e63e98e610eccaa3b0443314c843210e85161f9443b10c9a96150989510cc546152851a621442b00e8022063442723788ad106c9ba31f9bea77c9d71104ca2224a440f0b083062558665101df720fddb5642143f335293610f7cd4a4bf43af48c839f35292390dcc1fa07899290dbc4ea37c435b2f98c8e35143430aa898e0c642bf0af84390b4c60230842830e797a509ec2b20c6425323987b5087ce020d642075b193ca1c393dd071c12e4a1868a19c92bd054c2ce1dd81c504bc12e4a392864a5412f04b94361a1945d04bc6764a19441014c05238c40a314681e21c98fd217340874a7882625f89864b9406b15b80676128df1018c5721498df1015c5c26a940475ed84826b040171da81c5003c37a08983c9000c046015806601880160fd8e1e398800e000806a1eb87a25cb858a087960901ac0460188056019801639d83f5005c062015801601a96160198046003800259a834202895fa04b8086160965504bc58213040a3076825101ac056018806a028412b1ec9311028c1560b4406b0158062011800e01a8001021d68627a896234d93221eb8d2e79b967216295f901ac08637c966a2c396562bc89021eb9bce13a862a41e406304b8057005800e000895e258806a01580620548129018c9fe015c016011806a015800e000806225e85622ff40632578962142854204a962a5ce8ae208180621078b22020858256b960a07b8f51015c06a00380022528056028850a04a9b962b8820610780821ff40a30038002011805625e856227480a1015c40a015812a37c42533449bd6173412b150854a5cf4057102806a005800e000895e258896625282062c897ba12b830604a80565c2412b23d812a1508cb25ce412b327812a4324153081843e2c8412b1a4921a4a6406b274806a028c9ea346406b011800e00082061588b422fe897a6e585425cc88665cd40470038002028806a04a8046117846e599406b011845e11b9666011846e5c8806a05440a3011846e1529722142804611c845e11b845a5999e1656a404701180a21509695028c0a223d8dd601182525a9886e5a74253028800e000812b1588df1028c04659584865a44047003800202880462c3808604a848612295aa5c88822054c86e5c5412b05496762088129021c3ea23f88fa0214153219886e59e8bfa5a040470288152011967d054c486123971d04ad59a1279665028c45a00380020fa815208180a204a825213b9b965cf886e5cc412b02895ae028849e5c240a3003800205480a211683ea150834204a827a1848aea7ff825256995aa1e985d215f95b109ec206268425323e89020209e6904ac20612789a20d0854201886125bb83de094858201a96065c5812a0298d121f48fb9081c3ea23f88fa2de8ae22a741532c3815212784a65c741532c3815256e84a256a4153116800e0008a86020841e23e89020fa80c613b8049028c00e00080a21168152564849e58941530fa88fa2408082031804a13b9ffe6e58ae205440a30fa88fe23e9616123848a58e95922c3882205480872de9d5d005c016003859200040571508df1005c05601980160218206028421f07685cd081c50a599960611781da38883f5028c01600380021619691021c0a2015c0165c280160159712589800e00088f615083421e48086164806e58187ba07690da02640870fa88fe23e841a7bb4057003858e00040170038002163800e00083ea00588fe23e80562ba9eed015c962259800e000801601585421528086108866e25287b233097465cb87be32a817318d94e9021c3ea23f88fa16196a62b89eed015c00e0008586005800e0008b7e0fa88fe23e80562a784121068ad60218979015c05637c800e13a8001) (ReplayFast.packedGroup 6 0x42d57e3549585037c0062f687c63fa88ca6c79bba04280de55f93fe08188ce0d040df355917a45d93fa54a97b23c980de3aa93b251a410b04292dd232c7c63fa80064b295524f988ce6aa83411f1c8ca6c79bba23d92e245f957e4ff82061f1834123dc4da2f68d5645d88e73c98eaa1a548cb00192ca55493e66c79bba29b94e255088c20d0488f0aea0390e9c3221bc83510e3c4ea09980f10e2c3a60e242831179a19001c282001905e418838e808938520ec8522e1438f0a080067819382352838d19ac9ba3149f263799b3e5059d162fe87b9179c26a6d9428374183aa0019e060a0912a44b952a1119532352a02254b42830019e060268fea05982824fe88ce111883a179430f1a09d650a0c09a3fa800611182822339d9e059883a0268fea233888e285866a3819b7e6f98f161fd8a4a37c893624c898a2e894b245f91820278886311956e2349fdd0a0dd9e781809a3fa888e53e95820ac8282336893a1bd830e55a8df22ea8ba22348c0122ec4f27aa489b2e7889922ac01a81048a70598a162139fc243b40075098005226cace302488f0c583224f5488b6d38df103cc40a03c9f7d20ecc527c99f8e32f8df20628bfa1bd98e9202c9d627c8d15001c006149c3aa14947c746088c230a956d0e3c4464e242c70b181c20e347a71059c251adc4f24c143030f2830119ac5e619a92a2540466b53f92a24ff462f0c893c1188c1963e1410b4b88d564b240f76e69f4a17d810a03d8ed917ac8ba00d45c717a8d5217145eb5558d4a55645c75568d56561456f02685270f087cd148d84a15b8979147dbea027446b11a9ebd143cd5644e44df7e7945d11acd563539471115c5ea1178466137429b27786e5082c20a0a6851e223429b2269a19098d8de37c409b43980070a680062e88576637809e0f887ce08c862e0858c020398bc67aa4007001809a098808e221841e1f3823208a8c0610cdede1ef426302687a60988456001809a37c84320a685262e68c0678785c67bb862a529883910cc22a65c426311580060a6809a37c99de1e281d2148826208a822e08487c6301990a166862211d8469098c5220a6800637c99de115878a074979214380060a69d9e026843237c8456149862203487a609845230a680060269d9e10c8df26778526115878a0748512148979a143862219a86a708c997519ac0d2098450f1298e723d5446b39c9e5d115dd9e001809a10c8df2115850e14d829a677852623a8c0611a85ea034859a1f1822a098c26220e446b1238aae07489963d09bd2797992208497ae0168669115c09a1e9829a7678006026843237c8522137805a677846a2ab81d2301866a17a8b16115818f006802e063466b02a8afa764452308a87cd11ac46a12685ea137822a08b87c61668c05137d7b614797a910cc0061f384321ef409b0a6809a019443313084ce1669e99046d81a5da82de629409b026800623a811a7709fa6090442733b86e50eec05e3d440e71f78425026db96221841e00a8096137809a0f8829a10c8b922fc8bd27aa83ba0398531139daba62c852a69b44df00184d723a8c0504ccea6175409b1e287ce37a8099001c0062b38132185860e2d68f3d10edabe2199ab9068d7ae6a69f9668b41435db98f67e5987104cc0061f38ace0a6813257b808e0859e1e2d084b20638142068809e2fb85a9068c3e27059eaa3118b921788b8504cc6a60018df20f8829a10c8b922fb8dea1ee8dd606881320eec53213584de1509a866a2843a65a41a310c8dea3758bee1ee8b920f880e614c81332cf9ea9039c0e604c852a69c886669b413360698a610e98b1039daa665b843a6ae40070a68006019407717885a5001c6a60a69d9e1e281d21f383ba085822a37c9e1e2b3866a1498b922fb85c60398076001851e14d8522082991e5ea888a029805a12488aa007803a04988ca2028ac25199a822d09ea9001c89a00199ce680990e5e58b7204c888a02984e606886f636d935249c8eb21a18d59039c0e667c9a266759a1a5e6991212780a604c888a17581a236c8e69039c88e039850e6b297b664980a6016849204c888a22981a1039da6a5eb992212180a601685d63998d8e0394077149965e1ad851e01d8536148820a64797aa22280a6016849222a81262328ac22b19a8269b8d0634297e5232c4023868daa06848ab124805a5dc818e65980920b79a6e0388ac67ac48a736b8db66e28f0e1008a622998bb11adc5c622680066739a0264397962dc813222280a613981a21ad8dae36d99ea3df8f0e2ed8bb23528af22988a762a78c2e3069a05001c5126799792642849e029888a1758e663978d8e36a81a204980065dc80e20b79959226c20a14499f5223da8e1439abd20fc6f651247e765d998214399891eec7da1f788aa00d46a71a987a708c87cd14bcdf2149c5261e9852e1448546678452f67f852e67347a71499c361549e351a9cbfa0a684e310c8df10a6c78a1a987ba1f3809e0a698d2288809a1388556)) (q (ReplayFast.packedGroup 6 0x9980f10e3c1126e940ef28a8aed01dc0ee35480750d3c9de729434723486b22019ea908fc9aa187423b13e84f62a7804a325845106bcc621f2407701d9cba1be94ca1bc95361e29b4e06b83ca1ea87ae66141af72e80761bc95361be94ca75295066d394066cb8e0a3a189664b982b203b8c721f484ea462918e0e3946e19c863e1778426064c9de80a407703b8d5201d40870c583224f7407701d878a021817b0f28571021c08672e80ee01d94061c888a24b982c2462918e0ce953605e94ca7238c26245826a08f417b03b8cda1c8831628b9cba28488f208e87f637b9b7e3ea8efa52a834621289420658b5e34c889255c407772e807649680ee021876254d87161dd9ab616f817a532407772e878a02196e21d895360c88f02462918e24887764b987663e589de27b89f63098d0e7238b9a3ad8192113807505ed18a46385c217e946d021c0ee35480ee72e95061c780861e2817a06b834e1e183ca668434f03b9cba06b9536336832205e925a03b8a2e72e8a1223c97ea37b8efa2139b4655c41af72e950603b817a496871e33b87360599406265818a1da98e105ec0ee72e95061c78a2e0218a1223c878a06b95360c88cda05e94061e19b2e3819be637183521fd885e5328ba26bd417b03b9cba541817a21092e508ec8de55c9dba1fd41af72e950603b817a4b98a1247194060c59b2e3819be60d49f7205589ca532417b82a817903bdcba02180ee06b86f21be953e75294d106bc08672e958a06b953e0c8823a0219cba06b953e0c880ee3c0958a25f834e53484067ee95790d3d1a22e88886178869506bc0ee0219cba5628762503831606b823b241926106bc08672e876250391a246981ae0ce92ed06bc2720d340ef0219cba562897e284950e03b926206b86f21be953e53488ce2928f166df9b2e6d3940d06bdcba02180ee498958a06b953e0c8890506bdcba02180ee498950e56287964bb81ae1cd940d06bc97e72e80862849da22418166233826a2718a4a3c68ece21c87e225b94761708dc205dc19622340ef0219cba543958a25f91a2469878a03b86f21be953e5348ba208e92ee05d940e1c682b20c688be7238632300894e2f09ea905dc2660e583320ae832e06b81761e9804908ecc4a3099c8d03bc08672e950e562897e1e289d254f870e03b940e0ac89e20c640ef72e8086543953e82a92ee0c891a2469839603b81b622f942208e9f01274c08672e950e562897e284878a1e592ee2748a4a278dfba25349d372e80863c59b7e6cb91c650347970219cba56282721e549cb2e89db126bc16262a44170a4841618641b306c9dce05d84167dd498733b8c523a08de674e8b46505809e2778b922fe9eda1ee9c9519bc27219b47d31c787224f141a72bd87d2069464351c950a54e870e19c8641257c5e21f7933200d48430e58571190c32209442572d48fad05eca2e26188f231282ae05e867631c871e2578dde3789c9a3bd87d22af94123ea8b367968642095863d1e7cb5226c97ee2108c0630e8b1243047970ab817a19d895e51f8de22199df916dd4ce16d9471095cb02095466f42f87960d3c316284834e37d9c9a2618f9e1e79d45112c2ba1dd866619b85f61128ed91faccee1fa40f30449fe603c49ab434861917bc40a7dd4257304898628b8a1223c8a8230b8cd63dd8d323488b6e17b82563bf49970cc876a6d2492f072888d1d9c776748417b26181790e9c3321da83850bfcb5a7d940876ee9426610892e0e980861e286b60f29c8e2e88f262f68c262ff8c0222f9b6209a882a0bf46b72e88bda1a543a724b9c6a6108a1254194066cb8e066f9876654d83a6055918e4628ba23c988861ad85751d9dc6a463918a24b88560d69dbe1d9492f71a984237c86fa6c789aa26b831624b897e101890653c8a6e489492f71a984237c86fa6c789aa26589ad0c0c92e0c049af4f7832225f840624193f629b91e526ad84271a8df25419406265c3166cb897b4498e0524bc95625ca031215cc46215490723389a90fdc97a0efc92e0a942073cc8b8d021c0861e283bd021dbba71a8206610927e4b9890602192be4ed871a0c6902e40c88c230a92d9081d84271a89060218206324941a2659c3e1c290be4f79d7e71c83f64fd499754da05250142076109c6a2599b1e08190be4f2867626549672599505268dc8e37c499771a82ae265a0a251f9d7e2f5913a44f88be3ec499771a82ae828947e230952525eccfa38449677159405258cba67e0495f2849d1e6fe873d252d94a669890a66d493f2758b8524ecd4234f89727fe46eb1dc83321ba48a723188a524ccaaa02c457324c999514bc57214b49331ec998924bcbd600d492b6a99ab618d9a39245c316284834e30f9bed240df726c69b2d23dca161fd83a637c81567d145fb10d94ae6e68b422d385fa2a784f201d43bf0ef8f2a27691ed037d42603747c72e89c8e7718bfd037c00603787c603780067b940df610800603788cb7b987c70428d4e1719581) (ReplayFast.packedGroup 6 0x5e40f301582da72e80f282a815b24780dd03cc07601582da5099cba35580f205694d66108ba24f69c5605ee096037415b6c780f372e942601d8d5635380561a482da54e89ca80a9b4e0558a2250285d203740571c8807635381c605e805606480f26ee86fa1bc942601d815a06c94d66cc8c6e19e9b2e1c69cce10282ea3818a1654a85de2cd898208f41b35098df2215876e1b5835a25885ee1e387da00d8ff208c8be9056c6fa1bc94261e286626c786b648c40f306480561be86f205e81c65098076465919e497953a5338cee09980f206c833a13a950a4019f4e50f815a0ba842217785aa1b9834e09dcc6209bcc46178415b5098076542900619e82b27589b2d015c0566ee805605e81c6509925e056811210d8b5a132415b509925e01d942651c868e46791963c09aa616d8ba215c88861789df630082322069f29015c17a5098192056826e015828a48840570718056509878a3c98a166e7826a0c0426f509807650f826e488910a441840509bc2b201d8c6e1c69b2e3828e861918f123819be613e81c673383163c98c8e2858352055826e136827637c9c8e2e8857621f88b909dc3167e2426f50980763fa91fe05b898211d82be37c415b064831628c817a071942601d9192466925e54290067d3867a0ac9b2e13e8e063829be63c48e8619184227d888f22608a1235b9b9e0d48b0202e826e09d82c61168112631842e37c8e360568d650b1d47216d84760afdd36723428b5e38f25064d426015940a05e91e2424908e101417b01581c650980761e281d20f281920a2817a1bc9b3254e9cce54a89820af94d61de99990afc07631b867a6cb8e0a3c48bda1f1417b01594261e281d205e428b0648056509878a07483ca07180764f6940a0a293c676393a61a385c2661428b1bc8056509878a07483ca01d867a665419301594261e281d20f281c609981920b085f26ec875e6dd86664678cee4838675064c28a0af86fa6c78cee509807654290067d394ce19e82ea13a85de06486e50afdb1e5098736542428b509805607f421f80a8df107fdb1e502405701d8d4e01540f70a185f61c140d75ed81d664940571c881c60159842509919646780f649781fe0e0832a06d83960ae832e0e382fa25480d507fd42603d925e465919e14286fa0a29582284892247185b605b864103dd426467919605885be03d87761d89f6254e8a1218b8dfa36f81fe1dd82ba0a4828611282c60708eda25a82f27ed41ff0ae82be6d980da043862207f40f716f86fa5098076542867a7d88a1203d953a0c8870e08740f70cc888e1da8cee1b8858224a40571c881c62228df21f29d121f289225098076465919e54e925e1bc80f651c868e01547cb610942601d9196467953a401950a1bc83222e8867a7239f6222193ba3098c462609df60e08b264978cb62708f8d03dc7760ae80f51ebcafe10b8e422eb435f78398ed071c0763538722509835e07192ea4aa927a1be83166ee89024ae435f01d8d4e1c894261eb41c701d8d4e01d87ca1f487f63558ce2509902640a92c60719f562f28bbe7aa9c8d071c6f2509878a0d783c672e92ba6cb8e066f988f607147f7509807635592e91f4c7225099b1e4ba47cb01d8d56509927a1ebd8424ba41c7071999513ec07619e84f91eadeaa3ad8d0d087c5be08743f71dc83f50b1c2ba1dd82c503fc0fe3b647a72bf8bb10e3c3960e341c71e281c51e5c8c67f047831f687811baccfa1ba42d333f82d10b9c2120b9473f284873d1e1c0064dc472335580751c5cbca2ef8bd600d8a9d1c4c24a2ef8bca7d080366fa46cb3138a5919dc6d6391437f28e837d17ec47a79d44d3353807750980750bac2b27289b2d0b2cc863c9425381d9c61042c2ca00540770ba810a72e80761e28a0a134825254b8fea1bc832223397ea1718dee6f99b7e3c68a4a24d9c0261093fd094dcce09444d30949cce72e8076460917e3549586101cbda239410b0949cce1018d2672e807604244070949cce72e80766c795850badcba0948076733957d094dcba1c89ec20ba8d5272e82521018076037940654d9c523819be63199c8e1fd8df10bac406094872201d9cba037958a503953e0aa87121bc825a0ba440772e807671d80dd094c72272e9ec201d9cba037872271d8c667238df21be8252354953e0c8898e1019b4655e425372e87225628076037878a71d95361c583223199c8e37c86fa13483ce496816216f82525418776062983d094c6762858251134dcba1c8958a01d80de1e29c7654d8cda1c583224628c667238df21be81b61fd8dee3a786ca13485fa5418f021dd876616b89f631785e117ec71619d82ae31c8cda5048e9e3ea86461b285fa34c47832a28a962574723338807672e9cd603746b31e08bda06d893919cc91e37c463f1f687de17a45fb10884d27eb43a370583a113ec71a6f144f700d88de1ee44536fa9bb5005c3321da944e005428b0ae83960a2442722b80350e0c3960e04077509807503cc4ea))) (q (q (ReplayFast.packedGroup 6 0x127c3e20fa8061125cbde00d8bc62c19eaa02744934c7931a4c8448b12281810fec3d20fe448b01e84bd121c48611784766874487671848e695428b0f88289108da522189a4d101d8e607699390f4c1fa07b98e9038c0e25f481ea5df43370cd99050cbc0827b342ef21b886a6ae881a6af412301084f6060405f0488bfe3009ac601798aa21b881a6ae407321b9ab9017c1226a993b22ff8c026b19aca0179e2a57b881a69a850a6ae8ab60279b3a18586123d68f6265b9aa26ea8dd201c97f60cb992678c97b5049c08e78a818a0609a6a14281261d6412b7c2919e4548d4e463412304a8bfd030c0c204882ee1f3412b0c481290cac9d627c8d19000c002579412b1a5812a2068c0104ac12a0e88b5a10187be0f4857e47084220ca4437480920635291fd101cb522d6805e04a83a21018c0110bc3b6160803610d44072b583e2234803620688e210b83b6160840610dc1ee61c98ce11c87b21628be2137442f7ca87b247344231279f29101d76e5f6886e5f343fb5db81f600443d316283b70e3976e076977d0e8c576138439780d976d0e3c1e207b980504ac12a2ff43636fa9c9633289522c8412b0c48696017808e7d7812a0d6c18204d85a90d4c4a611c9a550cad7a2056c46e5f041531279a4104ec8d200d8b49002d7ae5f797a21728e663978e3a6ea800904ac05e023812a062818204e802e00e804204d815e116805e0f88b0e2b59e9e05483b61d1815a15c83a20f2415b47392f60ca8c025df978a1df81590cdc1e25e2432b1278f21057c15e5f5849e6b8415f12984a25f0412b017808e7d7818a060802e04d832a2ff85ae7a7874604a815d0cac40a01742fb5eb97da1c9977d057d7c264b9ae60289a85017c05e0be82d605782d60ba805f0be99f201797b61249aa50bec2fa2ff831320a8c010c0c3025e684a66874303123848a5f542fb01782fa5e6849e68242fb017848a12197c105fd2ae122845e5e8415f08a9989017cc020b5805e05797b601e806204f817d057c15e30042eb01e8335057c05e01882d604f815e5f7807a05fc22e060415f01782d6057823208b9789057c05e01882d604f817e1428182013807a024979a5f6815e2d98aba35c417f37c817e01e82cf5e6853e5f6428f2bd8afe695420769383d23878e6217287b269041ff1f685e9017cbfe0b5805e30040e307e81e264f40af08587cd017c05e02b83fa1018df214f842102bc0aa206850a02999f26b2805a0578e1a6f49e65029c50a03880a602b994668981fe0169b8605740af7e58e366f48e1e39780ae07f9911038db126889f960168f4a05740a714280a66859a262ad8b667e5820638d40a71428062016815e3868e1e6f48e627e5828e1629af9017c0a620683620fe806204f82ce6859912682805e03842cf37c83960e340eb0d699c5029c50a0b382fa206806204f832a206813e016815e38a8d920ba9aba6499aa60298312060808a03a996d0bac2ea0c0857e0d4432f0b79fe90b3c0620b3858267142cf142881a018805a0578e1e39882ce0cb9a39108c6a606240e302981e21ec85d63998d8e03882de5dc995d101c18a08c99b10fed34266243970168df2078853e6b99b021ec8ac61758e666e284010e3d92614f99410d8c21a062435b68e853e69642fb68e99c669699160be80ad0d4d93a64999360f49b860a3433777980610cbc28e1629a490cad9f26859a0a64481e201781fe0298e6636380e20b7995e65d808a08c81810c4c232641830266242eb0169b026b69aba64e8aba1ec82e90c0c3d20bece1e39881fd0bac1e232842cf16080610b1c0be051804a26f833617f8cee16286dd0afcaca0fa80c612d858201e856635a84950a2caea178425b7358dd5094cae20f887b508fdf9639087a507fc1e217341c76f483f902ecb0202e842d064c1924d5936a1c79345064d35a4df872a4d2415b473819e4db40f321b9afd01dd86660e40571c881926ee815a0c580f201580765098d4e37c81c654e897a71441c7015815a0aa81c5064d42601582da0569cba08f866e0378c66064910609641930569b2e3829c9a064415b1c8815a3388eee5098252423815a01582da72e93c607f93da82a80de319825b3388f2631789563238c8624641ff50982520568d2607f415b1c8815a094c0f201582da509807672e878a3558d4e37c86fa09482ce1dd8766277831227d979e465919e3c0828a0378f963099cb209687a90a2cf023198c5e72c8a9e096cc960d84253610823f01d8d4e355805626482da5099cba54282ae071953a82a80de2888c66285825209a9b59071c07672e80f237c86fa01586920b69c760378272747816e77f41b36a9853a6824193015807626482da72e9b7a402825a037415b50981b103cc72201582da72e80f219b815903cc0f23c0819250980764238d4e502817b2218ce205e41b31349409064c0f201582da509878a2e893ba1d9417b1c59f5503cc07601582da5099cba1348d5603c950a6108ba24f1866e) (ReplayFast.packedGroup 6 0x67140e342b8d5642d40a76fa9cbd028c8ce42b8f8a23194661fea02e26c899a3eb40930f3807701d9989018c15e6b09aa612a97b5013c30267c97b61269ac1002c00a018804e16687bd018c04e0268061022c5961ef4063002804e7ab804e0188bfe00284b20e8808e7678091018c00a0189eae01340735ed99266a99aba6b08cb20ee405b7259e45013c00a016858601885b6002805a0f9804d017c0e202997b5016c00a2ff8c0201683a20b58ad602288ea00283a2160805e015882a0359f2613e405b30088ea01c805a0028bfe2b3808b160863e0f9857e2f840732ff8b5a2ff8ace016800a01780562ff8c02160863e20a8b0e0f9818a22a84f27a7874a2a788fe01c808a0f383ca0b08a422034073490924a0278c3a01c405b30088ea2ff800a01884b20238ad601681222c383e633c9f5622a9e9d016c0620239dea2ff800a01884b22b5808e300882a2c3805e01583e618f85ae016808a0f28776024e0427a7405b490924a01680733529245016d276705893e147400b7c980726969a3a0178056002845a01680920e8987215280a26959a424ce8cb26459bde3998ea22cc40a31709a59024c05a01c9a5a0178056002845a02480a23028bfe08b84c27f687be1689a3a68b851a6458d861c940a301c9a3a002845a12e99c603a87be04b881a081409301c97a20169a5a68e800a11684be1f387be02482320858c0264580a21639a2d024c00a02380726969a3a1169fda68b80a277a9915016c07268e805e015800a024805a0e882d661c84ba6958bfe690859232c991607682fe49140ab1d483c101cc0aa2ff805a0e886c601c40d70ed80d504bc47e01840f32aa8b2902cce7202c407300282fe01c40b35db9f9663d4073016800a02a80920b5845a01c9bb62ba8bfe0e885922df805e015849e02c9c1a72581663f940732ff83a2302859201c40b363b98f26019e0e2a880b101cc05e015881e01c80f21018166049d8ee6019e0e24c40f34919f2a32c9b0a03c98ed01cdac601c98a9024c09202acb5a002405b00282fe01640931328009016c05a002840a062405b0168091029c4e26af409312f8009022c336662400b0028bfe027849e09d405b0ba82d5002c49e1258312002805a12784e9016c05a002809e3118289016c05e1278422002809e01686c6018405b01590aa4e68469002cbfe7c9842200297a268e805a2fd9a5207e849e2b3809247f8fce10d8c2a47e405b7c9805a026800a6978c026969a3a5e884220178056027808a1859a4265882de029843646b9d4225c9b65029cb6607881ee64598721c095ee693850a2ad8f65022da5a03a9486671405b7c9800a108805a11a802202789723249a421859b6604b400b7c98009008dd4211a400b00280222b5842212780921a5400b00280222b5849e013c26e027400b002804e0088ad6108849e017805602283a202987be162838e1d58435029d0aa11a91f630a842d022c02257b855e0238359002c04e008842201780565f0800a2fd8012159805e015808e57b850a15785ca3979baa77a82f9002d7de2bf800a0e8839679b9bce5df863616297c9002d5ee142855e002404f01380220228ad6108849e024c09a11a809e3118715022dac6300808a0bb98a9022c21a78a85a9013d7b60088422013808a1ef8bf66af97b616899260798bda10d408b2c1849e017805642a846a0278bbe7aa404f02a9ac66b28b660139ab604983a262a858a64981d610d8d261eb404f2d98d2e1eb4023108804e008809a127805e015945a42a846a30a88ea51488c26c14023108802201397da02287be0b5806206282ce779408b0b5806204f805e01591f607e81820629b062fd80a5013c422008805a1ef842201680620b5809a779804e024808a06282cf16380a70b58092029408b5e682ce5f38aba6c58e2e3608b8e2188b665f48bf65f7405b018849e017805642a846a2b39cee2f8945630a9452016869e47d405b11a8056516890681e83224e88772493402301882d65ed99f26a9805a11c87be1f3809e6b199f22ae805e0158022779823211f40230168022022996e0b784023868e2617e8e926a8869a30686ce79344736b18aba127805e015945a42a846a0279cee2b99aba2188c2a6af945223a8bf647d9aca1af9d29011c04611d84725f545c361c85c261c9a5a21a9a51170c81a21b9a4d054da3a05497a111fc58e300442311f85c25e89a4268e84a26959a5a20a882210845c311f815268e447f05685c211f847611b882a6b8447f170815a6a9847e20a9ac1170c15a3028822170846e6b79ae62189ad9170dac66af88626ae415b170847205645c35ed847a6a9446705f846667c45b72ba809d15dd872633847a5db45733148469159d7da21a976d14fda2e6a1847a5eb44fb491924a3529241137ccea2e1446b11a84dd13acbd22f78bc600d851d119c4665ed40d703598a9138c1e664944db7a29311017c09e127827601744d35c384a71298d563549395129d38e3539391)) (q (ReplayFast.packedGroup 6 0x14c00a2e88052002800e2dd8bf202c8bd20f880ea044dbea50540eb014800a0038b762fc80b22f4825237583e237c8bee0bf845a03a80827aa84d209d80ae023842a044822a0a7894a03740eb014800a00382fe2fb84c902ec00a038808e0c44053002800e2fb84c201440b31f687de109405b016980501dc22a1f94053003800a2fb812e0148bde00d800a2e68b760fa846a7258bf22fb858e2f78bd26fa80a632e89de25689ba13683860f1805679499a9014c00a0038bee04b8ba237c8bf20828bde07b9e51003c00a0038076014409364981de6af40770fa821a0a987de16281fd016d8aa07a98e9014c0b213580b20248052149811e1324053024845a003800a01680b20fa9fda02e80b600a80820c783ce01d983a5e299ae014997902ec05a003800a7f6809211680b2301856237c83ea038812a132808220782c605a80af61c81266394093003800a01685622b8841e00789be74180b2016800e00285622b8841e020804600a8091016c0b213080b204b800a2e88df22e6800e2de83ea02b809a02e80ea1e68042016a00d03ac00a071809a1e28ba205681cd02ec0ae02680b204b8c060028ba237c81c657481e202e9d06207843637c80b2002800e2de8ee61418b82162801e80380c220489b625d86d2124816203a40bb02c812e10d800a056800d02bc0b204b8c060028b9a02b800e11a80b20028b7a0fa80b9024c00a00380b211a83ea05f9e862e68b7a725857232e89ba02440bb0d88cbd02cc00e00281228058bfa1ee80b2074809a78a824209381b602e845a2d5830102ec56237c83ea0f1a0220be846902ccb52002800e04885622fe87ba7f6815e1e2a0160508df202e845a02c816e7a940bb02e8435057e0162fe81420578b56038415f2fea0161588aca2de83ea107801e26f80f22ce87ea2a741230028ba2048413f07d81da64f41232d68df20028bfa1ee81be048800e2de83ea026813e57481e2080841a0028df22de809a04f81e257488222fe83ea205882e2d2810e03e862a0308976305815e001849210d8162054807e60e415f8028222219815d080c09a2fe87ba2de83ea803865e80789be205882e2d283c216c8cee776837630786dd06fcb522d6800a2e88df2048846a08081be09d822362a98721179855080c46a0028ba2003828204fc13e50741e359a96e614e95e5048cb52048415b05687bd073c0b205b91c1048c4be048414307381426af83d25f4414307c81f65ed412300281222fe81420268ba210d8df2071849205881cf62a83d25db41c7026817d056cb7a7bea01e05180d5050c12212f846903ccba206282e903ad8aa63d987263380f263281c63d040af2348035003c00e379800a02b800e03a8ae20f89eb62e58bfa1ee879103ac0ea026800e379800a02b80ea0039f1e1948bfa0c487ba1e283e22e48f8a2e880b67958dd63fa8df20258ad20548142145815902dcae22e89c6e107404701180b668e40eb0038de6003824a00280ae2d58ba27ad80ba03a400300096e5068c4ca19440b701180b5056da2e11b9a8502dc3525e8400f00381e2003809a02d415360798e624298f9050c5d63998e3a050851606840bb056815102dc00e07382ee036828a30188be11682221e2800a2e8881e37c833616a81960a38f423d38f0a6f48e923c18e6e175816a57a98f661c95e208098ee6339e6602e83d636f9e0e24380b618e8d5a26389450a3c0f21459a9a6a29a926a1828e2aa9b9103cd8f663998ee0a39e0e03c433762a9ac26a98cb265f42ef0a284ca073428b2d681cd08fc43a62a41cf0bb800a02b85aa088800e2b88ba237c841e006801e020828a10d8492169875205881ce62a888208f428b0119cfa0a29a2d08fd8f661c98865db8b7208f43130fe97b662a81f26af42ef0028bfa02b82222e88df27ad82ee10d84920fe89ad0bbc2ee37c422300280ae023c56a062400f00280ae0f8800e02384f6086408f00280ae00385aa0f88ba27508df23aa803607283ca60a400f02b800a16a800e07482fe116808e0c084ba0888c050c0cba237c84d209d805602cd8aa02c9871023cba202381b90bfc00a2e88df22b88652107846a02082fb09d85750bbc15a14f85760a2c51668e400f00280ae16a828a2e88df216982ee12e800e30142ef169800a02b85aa2e88df20bb800f00398290bbc00a0b382eb2e88df2134827601598aa5db83d213e42cf023a04d0a2c00a194846a0a0cba237c84d209d805662a85ba13e427705b84d1038c4fa01584d102bc0e201a80ae16a821212f426f08587e5078c75616940e302b806a16a813612240af078806a03880ae16a421b3aa9d41081cba200241e3002817e01a41bf08aa01265d40eb2d48469038c00a16a80ea14881e213d81be0868c062b28b922e88df20829e5207b824a0389f9107bc05613641e303a8522002817f2e88189057dabe0a09a5104bc48668e9e226b04123119817e68e40eb00285aa2e88df2612813603a821250740eb1198456) (ReplayFast.packedGroup 6 0x1580ca033876271d80de034827276880e203582ae3ef846a0088cce51f8c26230880a2258089035d4ee35294e9034d2d235292d5033ca4603283aa030876a0e986d62569d75032c0560ea806e29180ca00086f67b840cb01583aa01b8a4600086f6448911e1fc40c73389cd5024df9a02440231a28021030ca9a1e040bb0fa823902dc4ee12040af072803607040a31bd8001013c9b6013408f0ae9cae0a1829207080fd022d54e3529549020d8427b8407f233924901dd066015915101cd30201593f1018d11e4488309017c3ee0fa86ea447405b281816a37040531ae8005013c2c20a4810e0c1404722686c100cc3264d640170d98caa005402f48b8056472402b477805646f40230b68f5e19f94e9006c3164f440170aa831628482727179d1d003c1ea07d975d002c1f25ff4003006800e000800a160801601a807a04d82120614017005800a02b801b003800216780227ec844e002801a0f9802a04a803100ac00e008800a005802a1948002160801a2e88df2062821606d86da0444023002801600a86520038002006859e03283e67e19e9e2c6804e0088f8a529805900ac00e0008582167806a00b844e7ec800a006804600a80b604a404700383e600280333c08eb500bc00a000800e160806a2b883e616580167e18a8e2f880ca7a7801a005800a2e88045005c002003800a160801600b84ae01a807a813402f000800e1678596006802e005843e16083e600280321338aca2fe87ba2f880f100cc45a00384b20028ae2000800e0f982a62e88b920b3812a0388df22a7825205a8c0e375988663b98e663d9e0e0f68b72069402f4ad80ea003401b003808a00040170038002167812d000c00a014800a00383e601d802e000801600c8ba20178df211a85ba05a98a9005c05e038400301d800a05f800e005803201d800a00680c62b8832e0209e8e03089b61f389ce767807e0008b1d005c00a005805301d817d005c03200b801601d80d6111806210d4033003802e00580760f9800a00c84ae2e8805e37c80721ef80e205a818a1ef805261886fe62a8bf278385be02e98f501ccba215f818a01a4033003802e00580760f9800a2e8803201780e206280d5017cbda18f821900cc03202384cd00ccb922e880d637c843e11684ce10c87be18f8c0615f82527cf807100bcde6005c07600383e60028b0e2d68bee2fe863e0058b5203980a201786520af84b620b881616b86561968ba23ad8df223f965e25d401b7ab8069005c00e7bd800a2d6800e01d8ba20628bee18f9d9e2b28b0e2e483e63ad862a7058ba22fe80d27a7801a00b8032033841e09f806a26d89be19780160f040e708680e101dc076039800a0488132194800e0f9814204f8c0608b804e08680a504fc00a048800e2c380e604c83e62e88eb63c0813d050c0761358076039800a04881320038aca2c383e62e88b926fa8eb67059c96308818e7a7819a1929ef1029c09a11a4077029800e1618bda0028bee04881321948ba20268df201d8469029c00e16685860028bee2c58b76039812204c86520f98b9a2e8809a3af80a637c895a26e89de0e4811101dc076013413f0639e9d04cc13218f800e0f9800a086809a04c863e0488206050804637c9862379846a09d813d011c00e0f9800a2b8841e020806211a857a2e48045050c20637c809a04c863e00383e60028bfa09082467ad84b601a81e25748aca2de874a045882e2059d0e0f1413f62a848e6154133048800e0028bf2090858602b8069048c12204bcb5a135412701584a502ecd2e559407301c80ba0498cb21ec81322cc41276ba98ce78f9a85048c00a00383e62c580e63ad862a2fc85862e88df204894a6721412361284ae09041130f187e503ac4b237940476fa8cbd003c0462f6800d02cc8c6233954502bcae20208ba210740a3014882a03540934b38686539405b26c87fd011c00a2e88045014c05a04f8091011c05200387be168805200387be163800a0038bf202c80ea011808202d805202680a22b8841e37c8bee2dd8bd21ef87521f3845a00283e20949eaa37583c200180ae7f38ad2145997e4959a8503ac00a0038df2028984a2fb812e01484c2026800a2e68bf216480b20fa8df22dd80ea7258bd26fa97ed03ac436124816201640bb6a4851663b404702e800a0038bf22fb8052068831201184ca0268de610d40bb003800a2fb84c60118df20148bf22dd8b9a02680a261281420fa8fce10d9c961e740a3014809a06240530028ba20038bde00d8bd20148592168800a2fc8bee2dd8df202880ba0f88ae202085e2107845218a9eaa3c08dd606e84d209d80ea01598726338ca605c40bb0b98069028cdf20038bde00d8bd20028b7602880ba0f8811102ec00a37c80a22b8800e0f88bee0118bde00d8bd201485a22fc80ba70581d206a825a47c80ea08f87a21758276399987263b976e38e8f5503adaf263888666bb40a3002800e2fb804601485922fc806a08284c611a80a209b9e85)))) (q (q (q (ReplayFast.packedGroup 6 0x14498820b7981500fc446509803d01fda660b7996500fc0260258aea7a386160ea809a1f383c20009d061ef870a3198006107801e5778c523118df203980f226f86ae2008c0276788be05f85ba6d981820a880ba00f8326097807e03f40f302680260258aea5779e8e3198c521848c4618583e20e880f204c40e70098df2039883e12440f30098df203c8b0e05a817606184aa7f2418762e852a69d416b150851262084a262440f30098df203c817e16e802637c818200f9a3205d847a05a98a505dc1765da41830098df201186f605b95365358682629417f0098df20189ea61bd83ad05dc52a5ea41530189ea601191fe1a09221025c0266e58df20278ae2194841e3cf801e02584121ef800603786ce26f40ff54d86f64e340e70f080fe12440df14c80de2b48152145996a2429a89037c0de03982b5029c0a610d40fb2df808100dc03603e405b00d8059023c036023417300d8219057c0360d1415b00d8339050c036106413f00d9c9504ec0362f8413300d8eb504bc0367aa412b00d86c9048c03677d411300d8b49042c0367b4410700d844103ac03674540cf00d9305030c03633c408300d8a9d012c036012407f1a09351019c5521569851010c3ea0f8887e0194037030804200d8a3a2a588fa2a68a8a288808201f8ce21c583be03a9b1e0cf408300d8bde18f809a0109cce1f387be0de83c1010c0361f783fe030804201f8082033906e3529065033c0c201f804674180260428df1030c036236810501fc04204a40770338e05010c7da00d8f6a010807e416807501fc07e01080367d09162015907101fcd5201f80424208022415407f030898e01087d63548fe62f3914a712807e41540c3010811240680563ff4043009804237c811200d8a922f780c21ee88da0f0865e60a41131f589ba0958035042c0a244d41072f787b903fdcce01140fb13f810903dd51e015936503cdf3a73c40ef0628555039c512605890a62240df150852a659890a69b40270268025033cb366f9a03e216873d018d1d60119259009dc8e31188862e880261788bfe30085e22e88b3e234813a00d8cea13c893e01840cb6a98cb26b040bb4c083de4be408341c804646740637059ddd016c2c218185f2711826606b841602e40533098c66014404f4768046497403f4da83f24d9402700f8026060887d011c446018805a001897e0088a462219d9e74187be1c280820c880a237c9c8e2e88c26311804e3b880ca35288ce0c682b2445804653d40cb3b8897e233831a0ac910e53c80472348045013c97e0328d4a42793ce4289c4a77d8c6e3c78b263c48b5a0138cb5032c97e23c909650385e23369c4a3008f1676b88d24fd408300880820338d4a03294dd033d4da032c8ce09e40831aa93dd018dd06018407f3c79c9a3c69be63c59b7e0c582720aa81060b8a03d016dd06111805a018809a039405b001897e2828a4601f805a0268886020874e74b870a0288df27238ba23098c4603292a20ac8e060c68b3622f8912300826a6cf8715032cfda1c59d423008bfe25c88be20a85e66d84083221809a01f8062001897e2828a460288df27238ba21ef8c26311870a76780de4a882b2381831a2cd88be2448c0209a9b3e178407f018802202691e6352844647a406f30989a1018c05a017c66a3149d6e7c98e827e39c6e0a18c7618280c9016c022291856d013c6824ea40230089cce01f9b1e01680ce015807e00880f20168056033955a017807e768826a018956645780220ae804e72b806e51885ba05d9d2901fc07e03380560188a46020405f01f80ce01580f603b805e0fd40ef00880ce01880ed03dca46018807e03380220159ee2249922d018c022261806103cc92e553406301f80ce016805670e9521016c0227338d4a01f80ce0159cba5479b4e0338a4672e8d260088062352805655582ba768826a72b846a01f951e25f88ce01b85ba05d8059018c0ce291802201f8d2601880f247180e103cca4600880ce01f8d2626180630159ee2018802d01fc07e033805603c9156352984245740f301f8c5243740eb00d864e0df863d01fc022733807d035c9ba1c49d4d02bdfaa000407f0338a460009faa02b80ea610804f0089c8e3118c262218ba20748d4a2628c9e03382ba2828a4601585c67c2807e2929b623c7826a3c49cae11a804e77d80d66b3830d03bca4650b80e103aca4600880ce0009faa02b8ba24ee98423278a460e080e102bc0ce29180027ea8322282805602b9f8e723955623c897e7128f16610915a28995663368efa03b884a0d1808902bc0ce008805672e942e491404f01380f60ae877611280ae3b6896a03e9fb5039c39e48d40df4898d4a48a40cf1d480220e687c1032de262b88f3d008c3aa00880ca6108a460159f8e03480e27238c6678080dd032c6b203280ce00883aa0158ba27238c2631980de09c9b62230808a0ca8895033c0220ea805640580ca0348ba2723888631187161a540cb7e3802361083aa2828a46) (ReplayFast.packedGroup 6 0x6c795660748166030810655280be4fb876a16b836e81698c234b98ad030c006026805600d816602e80aa6c7956606580c24fb831602f9b825528d2e2369ad5030c006065809a015803602e9b1e559876a072954a030884e74f889e34b88e26b440c336e8eca749820e6d4819603687e226988e256d8d8902fc7964ef403700180be026805605a80ba02a9b1e55980c20f1803653a80ca0344037001805605a93ee0c5955e55987320ac825e00d40d323a9ad5032cd2e1d79ad208c822662b816e04040c323a999102fc006026805605a92460f2816660ba05a004c36e08789a204a861200440bb001809a0159b1e02a942655780b300188be23088ce5529b7200240ab00180aa01b8bc62f4814d02ac006026805602a8bde55240ab001809a015816a4fb955e2ea9b1e01b835600288c223a99920f1815a53a80060ac805655987320c5955e097834201780377338035029c0060e28169026c0064de80976c79426049407f2f69d2e05c870a01a88be0c6403f00180ae267402718486e5001c07e00f8026001809a03b407f001809e009809a2218c4681683a21ab93b101ec3321da86e101bd156015906901acbda300402f00b805647497e201a402f1e2802e00086ee2678056474806b35591d5003c07a04d800d019c956433406303d86f61bb937900cc2d204c401b00c8322006403300c92f5017c0d24b340374e18056555401f0cc876a20980361b84017007922e4738fe249081624778d4a492805e3fa80161bd80621a1921e3c08179018c27201b9bfd017d24235280c6492404f01380e1014c0c21d080ce34d404f23188ce02c95723539575002c00a492404b2df8b7614b4047015800a476401f007800a11191b9007d1b201591a9003c0be012400b509800a0158d52474400b0028fe234994260388c52221809e2e4813e5fb400b001800a7c9809e003942631980463fa802646d925a028805248c8ef24108ab26de9221003d1d65099ea1002dcce0179e060188d4a017802634991d249680a200092325989042488800681680e600280a600f8682019400b009a05a00182d6375800d001c00600781c600280260269c6e65f8b5a032400700281c6009804e01a8bee1ef81420618006185860e14c8aa601f8c123e08f766f48d22211859a046407f02e98c9001c02601a8b7601381c600283e237a800637580de2f4812d01ac026071800a01a87ce013811e061845a1e287be05181520558bfa03281422bd807e025881e08d814a2aa8b2a3d38e921a882da02a407f00981861e280da05f80ba0628532185807e1a88e9a3c28b31062caa65e08c123cd8f4505fc0261e2861214c97823d38e92183807e1a8411b0469869055ddc20474153013811e0f888e23018b422e4814f287812e055414b1398512622406b01a9899051c11e00088e27704143624818e63b411f00f804d046d86e144987101ad8c214498f5013c1c601a800b0ea9426002400f7a9804e285804648891e25e983163819be60d2826a25b400b000800e2de803e1f3809a0f09cce1ef811a05183ea0508446071873a15f817e04784ca2fe8009039c16e009400f11180e6071802606295d22de83ea1ef800e32c811a618814e0528d0634289fa23f8111039c1c600995d21f3809a0f08b7a0fa87be000811a053814a00381423418d0a65f89fa5768536573400f1ef811a05381461d18026071800206287ce02683c218982f20bd861e0a586ce15f86d212f8cc2007815200380e5062c18a06c854e15099ed062d8a66338536614418762098a614498cd032c0ca062854214a818632c9a65032c0ca0d785163cb9a91062c18a6298512620418b0628cb2063c51262e406701998da1539a11062ccb2624411b2de8119060cbd605c40770c580767244157345815602740370fa803503ad0de03a405f261805d03ec3ea03e411b046802505ddaaa06441573398131004c9da0a6400f16e8461002c00a004800e0559779041c8da05d400b041800905dc8b622c8952294400f0038372004416b4de8022557400f0dc800d03ecb0603e41634908022473415707a81de5da41070798105002d92a07e8009041c37264a81d662d4043010951a4dd405b17c861a103805a041815503bc50a03b405b0168df102bc50a02b40270098df1055c50a7a3412b1768df1046c50a80741037cb8df103fc50a3cf40f313c8df1010c50a6cc403b1e588a681e819e36e8546749401f00780f20098df211194261248162029401f055804200f802637c85566128b7a315813e3a0803e0098df20558556315804204a984a2de87be807803a007829e314862503cdd9e00f80f2040802637c803e0559eae61240f30098df203c854e00f8542055984a1558b7a01094260268bfa2d4811267d862a0098df203c854e150803e055984a1558b7a11187be67ba01e051990e077815103cd42600040bb02e98a2144987d02ec54214a9a6101fc07e025c17615085125d9407f025854214a807d025c11a)) (q (ReplayFast.packedGroup 5 0x1b9870a17785f201b80926de82ae760400f001812600388ce230800a7ee8089003c00604080620428012352812600880722608a1600b8a4a3c58886003809e0ca8c4605780be1e5800a1788015003c0060408012018810a26080022858d4a049802201c8a4a3c68ece6f9831600b8b8a20c816e4828f7280f887621e808a01787e2242884a05787fa234995209989b6640800e20d401723a9fba30080be2e2a04a20c40076c78003001800a005803e00080120108d56221801a1bd8022011808604e803a00a8059006c002221804235580e604e801a00add7e2f5818200a80cd006c002221804235580e604e870a031878600280c23b89842026400700580c600f800229b80120108d566ee9842001801a1bd8786030810602b90d6026401b0058012000803e0108d56006404744c850e02c4017005803f00f80520f883ea098403f20c809e3118886004812600b832a178803e03c84dd00fc8320278012049802e2218c46044812100bc0a635280dd00accf620e885234d858a3574017040812602880f5002d4260058046002401700b9b1e02a802a034801600f801100ac05603880d60048056032898a02a80e2610802a6ee80da0ac807d015c0563f191d20358d56004401b23a80b20b287ee04c8069001c006006405f001805d013c006013400b0018009005c006005410b00188c9010c006010408b0018089041c00605d4073001807100ac00600a40930018091040c00613440f70019ee103bc00611a40e70019051038c0063f840df001914d036c00648740d3001922d032c00649040c3001936d02fc00655340bb001954502cc00644740af001934902ac00647340a7001915d026c0064bd409700193e9021c0064f44077001956101bc006539406300181261349c767b880ae19c405b001935e015951100dc33274c4013509800600480360188001014c8320144037001806e20c8036014cbda750810a72d82ca32389d62b3808203c805100dc006027801203d806e04984d205a955e55980864fb8a262828cda1cb88863198c4655585e223c8c0222f9cfe0978f162509b7e3ea8efa0da8d3222488d25524013004800600d8096509955e6c79c76555897e559937a05a93ee0c580021508546221920a5528bde02c9cfe3dc8f1609a82726df92d25e994ea1d7805900dc00602680566c7956602a80ba00d80be00280a623b93ee6649ad60ec92d20018a2e0158d2e34a9d8a01d955502fc006026805600d80aa) (ReplayFast.packedGroup 3 0x6d8fe32c98d5005c8ea0069f66301802a005401b23a88860018126004802e0008b3e2d6802620c802a0068131009c88633b809e4ee8c023118025008c0224ee809e22f8006049801200b800233b88863118c0218c8c0a009c08203e8026012402322f802200ac006049801200b8b921fb812d008c00620c8b9a2e488be049801200b80022029e1a01380163018b5a044801b18080fd005c0020018126004802e2fb801626d81160198e7e00c4017000834e00181020048126003807631a80620428cee0178016006858e235401b00080062e68126004802e18085e1005c6e2))) (q (q (ReplayFast.packedGroup 2 0x2cf8886049801200b800233b809e0ca8c4604b85e2140400f0018886049801200b800e0278c46048400f001810200080160028166008812600380620428a16004802e33b8b8a20ca05a00688d202e884e229887a0258ed200d9c9a01b9b7a017876a01e801e223808e043858202d80ed) (ReplayFast.packedGroup 1 0x14260008c5200180ea000400726c80030018102008801600281660038b5a03b800220c8bfa81685ba62d4003001800e)) (ReplayFast.packedGroup 0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z255:=zu 5 0 [4,13,21] (by decide)
  have Z256:=zu 5 0 [4,13,37] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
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
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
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
  have Z374:=zl 7 0 [6,5,3,15,23] (by decide)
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
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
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
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z604:=zu 11 1 [9,15,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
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
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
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
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z820:=zu 15 1 [11,7,31] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z823:=zu 15 1 [7,31,47] (by decide)
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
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
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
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
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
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
  have Z1470:=zu 28 0 [29,30,60] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1472:=zu 28 0 [29,24,12] (by decide)
  have Z1473:=zu 28 0 [29,24,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1483:=zu 28 0 [24,20,12] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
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
  have Z1748:=zu 33 0 [37,41,49] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1815:=zu 34 1 [35,38,42] (by decide)
  have Z1818:=zu 34 1 [35,42,50] (by decide)
  have Z1819:=zu 34 1 [35,42,2] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1892:=zu 36 0 [37,38,44] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1953:=zu 37 0 [36,53,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z1997:=zu 38 0 [39,36,34] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2008:=zu 38 0 [36,34,54] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2270:=zu 43 1 [42,41,35] (by decide)
  have Z2273:=zu 43 1 [42,47,35] (by decide)
  have Z2276:=zu 43 1 [42,35,59] (by decide)
  have Z2277:=zu 43 1 [42,35,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2331:=zu 45 0 [44,47,37] (by decide)
  have Z2334:=zu 45 0 [44,41,37] (by decide)
  have Z2338:=zu 45 0 [44,37,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2476:=zu 47 1 [45,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  intro h16 h38 h64 h78 h87 h88 h90 h92 h94 h100 h102 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u23 := (R u87 (m.sepC 22 (by decide)) 87)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u36 := (R u100 (m.sepC 35 (by decide)) 100)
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
  have good : Claims4 f s25088 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zp true [11,14] [32] 0 1 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R Z907 u26 26),(zp true [14,41,62] [] 0 0 (by decide)),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u107 (R u100 Z1819 100) 107),(R (zp false [5,6,27] [] 0 0 (by decide)) u92 92),(R u107 (R u100 Z1819 100) 107),(R u107 (R u100 Z1819 100) 107)⟩,(R (R u120 (R (zl 55 1 [54,53,63,39,23] (by decide)) u88 88) 120) u128 128)⟩,⟨⟨Z178,(zp true [26,41] [32] 0 1 (by decide)),Z178,Z178⟩,⟨(R u87 Z1083 87),(zp true [26,41,62] [] 0 0 (by decide)),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [5,39,57] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,bk109.2.2.1.2.1⟩,⟨⟨(R Z375 u16 16),(zp true [7,19,59] [] 0 0 (by decide)),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u90 Z1287 90),(zp false [6,24] [40] 1 0 (by decide)),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [17,23,54] [] 0 0 (by decide)) u88 88),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zb 14 0 (by decide))⟩,⟨⟨(R Z614 u92 92),(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R (R Z1541 u26 26) u62 62),(zp false [24,53] [40] 1 0 (by decide)),(R (R Z1541 u26 26) u62 62),(R (R Z1541 u26 26) u62 62)⟩,⟨bk49.2.1.1.1.1,(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,(zb 44 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(R (zp true [13,21] [32] 0 1 (by decide)) u78 78),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z970,(zp true [19,26,59] [] 0 0 (by decide)),Z970,Z970⟩,⟨(R u100 Z1888 100),(R (zp false [5,15,39] [] 0 0 (by decide)) u16 16),(R u100 Z1888 100),(R u100 Z1888 100)⟩,(R u126 (zu 57 1 [56,61,41] (by decide)) 126)⟩,⟨⟨bk65.2.2.1.2.1.1,(zp true [28,62] [32] 0 1 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1109,(zp true [31,38,41] [] 0 0 (by decide)),Z1109,Z1109⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(R (zl 62 1 [63,58,54,46,30] (by decide)) u128 128)⟩,⟨⟨(R Z402 u88 88),(zp true [7,31,47] [] 0 0 (by decide)),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1384,(zp false [9,54] [40] 1 0 (by decide)),Z1384,Z1384⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (R (zp false [18,27,29] [] 0 0 (by decide)) u92 92) u94 94),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zb 18 5 (by decide))⟩,⟨⟨Z688,(R (zp true [13,21,62] [] 0 0 (by decide)) u78 78),Z688,Z688⟩,⟨Z1602,(R (zp false [29,54] [40] 1 0 (by decide)) u94 94),Z1602,Z1602⟩,(R u120 (zu 51 1 [50,55,19] (by decide)) 120),(zb 51 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zp true [14,31] [32] 0 1 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z999,(zp true [21,26,41] [] 0 0 (by decide)),Z999,Z999⟩,⟨Z1996,(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),Z1996,Z1996⟩,bk107.2.2.2.1.2.1⟩,⟨⟨(R (R Z295 u78 78) u102 102),(zp true [41,59] [32] 0 1 (by decide)),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u87 Z1186 87),(zp true [41,47,62] [] 0 0 (by decide)),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨bk43.2.1.2.2.1.1,(R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u94 94),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(m.conC 5 (by decide))⟩,⟨⟨(R Z485 u26 26),(zp true [11,19,21] [] 0 0 (by decide)),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1422,(zp false [17,53] [40] 1 0 (by decide)),Z1422,Z1422⟩,⟨(R u49 Z2505 49),(R (zp false [20,23,57] [] 0 0 (by decide)) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 26 0 (by decide))⟩,⟨⟨Z772,(R (zp true [13,41,47] [] 0 0 (by decide)) u78 78),Z772,Z772⟩,⟨(R u87 Z1618 87),(zp false [3,6,39] [] 0 0 (by decide)),(R u87 Z1618 87),(R u87 Z1618 87)⟩,bk113.2.1.2.2.2.1,(zb 57 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zp true [21,26] [32] 0 1 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R (R Z1037 u88 88) u92 92),(zp true [21,41,59] [] 0 0 (by decide)),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u38 Z2051 38),(R (zp false [5,23,54] [] 0 0 (by decide)) u88 88),(R u38 Z2051 38),(R u38 Z2051 38)⟩,(R (R (zl 59 1 [58,57,63,43,27] (by decide)) u92 92) u128 128)⟩,⟨⟨(R u87 Z340 87),(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1218,(zp false [3,54] [40] 1 0 (by decide)),Z1218,Z1218⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(zb 7 5 (by decide))⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [11,28,31] [] 0 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1477,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),Z1477,Z1477⟩,⟨bk49.1.2.2.2.2.1,(R (R (zp false [23,29,51] [] 0 0 (by decide)) u88 88) u94 94),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zb 33 3 (by decide))⟩,⟨⟨(R Z825 u78 78),(zp true [14,21,62] [] 0 0 (by decide)),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (zp false [3,27,29] [] 0 0 (by decide)) u92 92) u94 94),(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128)⟩,(R u120 (zu 54 1 [55,52,38] (by decide)) 120),(zp true [7,11] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zp true [11,28] [32] 0 1 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨(R u90 Z924 90),(zp true [19,21,26] [] 0 0 (by decide)),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R u100 Z1870 100),(zp false [5,9,17] [] 0 0 (by decide)),(R u100 Z1870 100),(R u100 Z1870 100)⟩,bk49.2.2.2.1.1⟩,⟨⟨Z184,(zp true [26,59] [32] 0 1 (by decide)),Z184,Z184⟩,⟨Z1097,(zp true [28,31,38] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨Z2178,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),Z2178,Z2178⟩,(R (R u126 (R (zl 61 1 [60,63,57,53,29] (by decide)) u94 94) 126) u128 128)⟩,⟨⟨Z380,(zp true [7,21,47] [] 0 0 (by decide)),Z380,Z380⟩,⟨(R u90 Z1342 90),(zp false [6,54] [40] 1 0 (by decide)),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨bk45.2.1.2.1.2.2,(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,(zb 14 4 (by decide))⟩,⟨⟨Z618,(R (zp true [13,19,31] [] 0 0 (by decide)) u78 78),Z618,Z618⟩,⟨Z1575,(R (zp false [27,30] [40] 1 0 (by decide)) u92 92),Z1575,Z1575⟩,⟨bk113.2.1.1.2.1,(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,(m.conC 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(R (zp true [13,31] [16] 1 0 (by decide)) u78 78),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z982,(zp true [19,31,38] [] 0 0 (by decide)),Z982,Z982⟩,⟨bk109.1.1.2.2.2.2,(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,(R u126 (R u90 (zu 57 1 [59,61,25] (by decide)) 90) 126)⟩,⟨⟨Z244,(zp true [31,47] [32] 0 1 (by decide)),Z244,Z244⟩,⟨Z1113,(zp true [31,41,47] [] 0 0 (by decide)),Z1113,Z1113⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [9,15,39] [] 0 0 (by decide)) u16 16),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(R u64 (zu 63 0 [62,47,31] (by decide)) 64)⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [7,41,59] [] 0 0 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1399,(R (zp false [15,54] [40] 1 0 (by decide)) u16 16),Z1399,Z1399⟩,⟨(R Z2482 u128 128),(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),(R Z2482 u128 128),(R Z2482 u128 128)⟩,(zb 20 3 (by decide))⟩,⟨⟨(R Z695 u16 16),(R (zp true [13,26,47] [] 0 0 (by decide)) u78 78),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u87 Z1606 87),(zp false [30,57] [40] 1 0 (by decide)),(R u87 Z1606 87),(R u87 Z1606 87)⟩,(R u120 (R u100 (zu 51 1 [55,59,35] (by decide)) 100) 120),(zb 51 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zp true [14,47] [32] 0 1 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z1003,(zp true [21,28,31] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨Z2012,(zp false [5,20,51] [] 0 0 (by decide)),Z2012,Z2012⟩,bk107.2.2.2.2.2.1⟩,⟨⟨(R (R Z299 u78 78) u102 102),(zp true [47,62] [16] 0 0 (by decide)),(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨(R u87 Z1190 87),(zp false [3,9] [40] 1 0 (by decide)),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨bk43.2.2.1.1.1,(R (R (zp false [15,23,39] [] 0 0 (by decide)) u16 16) u88 88),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(zb 3 4 (by decide))⟩,⟨⟨(R u90 Z499 90),(zp true [11,19,41] [] 0 0 (by decide)),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1432,(R (zp false [18,27] [40] 1 0 (by decide)) u92 92),Z1432,Z1432⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zb 27 3 (by decide))⟩,⟨⟨Z776,(R (zp true [13,47,62] [] 0 0 (by decide)) u78 78),Z776,Z776⟩,⟨Z1627,(zp false [3,17,20] [] 0 0 (by decide)),Z1627,Z1627⟩,(R u126 (R u120 (zu 53 1 [52,55,61] (by decide)) 120) 126),(zb 59 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zp true [21,31] [32] 0 1 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1042,(zp true [21,59,62] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨(R u120 (R u100 Z2081 100) 120),(R (zp false [5,27,30] [] 0 0 (by decide)) u92 92),(R u120 (R u100 Z2081 100) 120),(R u120 (R u100 Z2081 100) 120)⟩,(m.sepC 60 (by decide))⟩,⟨⟨Z353,(R (zp true [7,13,47] [] 0 0 (by decide)) u78 78),Z353,Z353⟩,⟨(R (R Z1225 u23 23) u56 56),(zp false [5,17] [46] 0 1 (by decide)),(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(zb 9 2 (by decide))⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [11,31,59] [] 0 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1504,(zp false [20,51] [40] 1 0 (by decide)),Z1504,Z1504⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [23,30,39] [] 0 0 (by decide)) u88 88),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 37 2 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [14,28,31] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,(R u120 (R u87 (zu 54 1 [55,50,22] (by decide)) 87) 120),(zp true [7,21] [16] 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zp true [11,41] [32] 0 1 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z936,(zp true [19,21,41] [] 0 0 (by decide)),Z936,Z936⟩,⟨(R u100 Z1879 100),(zp false [5,9,39] [] 0 0 (by decide)),(R u100 Z1879 100),(R u100 Z1879 100)⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩,⟨⟨Z188,(zp true [28,31] [32] 0 1 (by decide)),Z188,Z188⟩,⟨Z1101,(zp true [28,31,62] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨Z2204,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),Z2204,Z2204⟩,(R (R u126 (R (zl 61 1 [63,57,53,45,29] (by decide)) u94 94) 126) u128 128)⟩,⟨⟨Z386,(zp true [7,26,47] [] 0 0 (by decide)),Z386,Z386⟩,⟨(R (R (R u90 Z1356 90) u92 92) u94 94),(zp false [9,24] [40] 1 0 (by decide)),(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R (R u90 Z1356 90) u92 92) u94 94)⟩,⟨(R u126 bk109.2.1.2.2.2.1 126),(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),(R u126 bk109.2.1.2.2.2.1 126),(R u126 bk109.2.1.2.2.2.1 126)⟩,(zb 17 2 (by decide))⟩,⟨⟨bk45.1.1.1.1.2.1,(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1582,(R (zp false [27,53] [40] 1 0 (by decide)) u92 92),Z1582,Z1582⟩,(zl 50 1 [51,54,58,34,18] (by decide)),(zb 47 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z991,(zp true [19,31,62] [] 0 0 (by decide)),Z991,Z991⟩,⟨(R u38 Z1955 38),(zp false [5,17,51] [] 0 0 (by decide)),(R u38 Z1955 38),(R u38 Z1955 38)⟩,(R u126 (R u90 (zu 57 1 [61,49,25] (by decide)) 90) 126)⟩,⟨⟨Z261,(zp true [31,62] [32] 0 1 (by decide)),Z261,Z261⟩,⟨Z1128,(zp true [31,47,62] [] 0 0 (by decide)),Z1128,Z1128⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [9,18,29] [] 0 0 (by decide)) u94 94),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(m.conC 0 (by decide))⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [7,59,62] [] 0 0 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R Z1408 u92 92),(R (zp false [17,23] [46] 0 1 (by decide)) u88 88),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [20,23,24] [] 0 0 (by decide)) u88 88),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zb 23 1 (by decide))⟩,⟨⟨(R Z746 u16 16),(R (zp true [13,28,47] [] 0 0 (by decide)) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1610,(zp false [3,5,18] [] 0 0 (by decide)),Z1610,Z1610⟩,(m.sepC 52 (by decide)),(zb 53 2 (by decide))⟩⟩,⟨⟨⟨Z88,(zp true [14,62] [32] 0 1 (by decide)),Z88,Z88⟩,⟨Z1007,(zp true [21,31,38] [] 0 0 (by decide)),Z1007,Z1007⟩,⟨Z2021,(R (zp false [5,23,24] [] 0 0 (by decide)) u88 88),Z2021,Z2021⟩,(zu 59 0 [58,57,27] (by decide))⟩,⟨⟨(R Z323 u23 23),(zp true [59,62] [16] 1 0 (by decide)),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1194 87),(zp false [3,20] [40] 1 0 (by decide)),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨bk107.2.1.2.1.1,(R (R (zp false [15,29,30] [] 0 0 (by decide)) u16 16) u94 94),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(zb 5 4 (by decide))⟩,⟨⟨Z512,(zp true [11,21,31] [] 0 0 (by decide)),Z512,Z512⟩,⟨(R Z1439 u26 26),(zp false [18,51] [40] 1 0 (by decide)),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨bk49.1.2.1.2.2.2,(R (R (zp false [23,24,29] [] 0 0 (by decide)) u88 88) u94 94),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zb 29 0 (by decide))⟩,⟨⟨Z811,(zp true [14,19,31] [] 0 0 (by decide)),Z811,Z811⟩,⟨(R u64 Z1634 64),(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),(R u64 Z1634 64),(R u64 Z1634 64)⟩,(R u126 (R u120 (zu 53 1 [55,61,21] (by decide)) 120) 126),(m.conC 1 (by decide))⟩⟩,⟨⟨⟨Z162,(zp true [21,47] [32] 0 1 (by decide)),Z162,Z162⟩,⟨Z1067,(zp true [26,31,41] [] 0 0 (by decide)),Z1067,Z1067⟩,⟨(R u120 (R u100 Z2092 100) 120),(R (zp false [5,29,30] [] 0 0 (by decide)) u94 94),(R u120 (R u100 Z2092 100) 120),(R u120 (R u100 Z2092 100) 120)⟩,(R u126 bk109.2.2.2.1.2.2 126)⟩,⟨⟨Z359,(zp true [7,14,47] [] 0 0 (by decide)),Z359,Z359⟩,⟨(R Z1275 u26 26),(R (zp false [5,29] [40] 0 0 (by decide)) u94 94),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨bk109.2.1.1.2.2.2,(zp false [17,20,53] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(zb 11 1 (by decide))⟩,⟨⟨(R Z587 u16 16),(zp true [11,41,59] [] 0 0 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1516 u94 94),(R (R (zp false [23,27] [46] 0 1 (by decide)) u88 88) u92 92),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨bk113.1.2.2.1.2.2,(R (R (zp false [27,29,51] [] 0 0 (by decide)) u92 92) u94 94),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 38 5 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [14,28,62] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1731,(zp false [3,30,39] [] 0 0 (by decide)),Z1731,Z1731⟩,(R u87 (zu 54 1 [52,62,22] (by decide)) 87),(zp true [7,31] [16] 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zp true [11,59] [32] 0 1 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z960,(zp true [19,26,28] [] 0 0 (by decide)),Z960,Z960⟩,⟨(R u100 Z1884 100),(R (zp false [5,15,24] [] 0 0 (by decide)) u16 16),(R u100 Z1884 100),(R u100 Z1884 100)⟩,(R (R (zl 57 0 [56,61,49,41,25] (by decide)) u26 26) u62 62)⟩,⟨⟨bk1.2.2.1.2.2.2,(zp true [28,47] [16] 1 0 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1105,(zp true [28,41,62] [] 0 0 (by decide)),Z1105,Z1105⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [6,27,30] [] 0 0 (by decide)) u92 92),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩,⟨⟨Z394,(zp true [7,28,47] [] 0 0 (by decide)),Z394,Z394⟩,⟨Z1362,(zp false [9,33] [40] 1 0 (by decide)),Z1362,Z1362⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [18,23,24] [] 0 0 (by decide)) u88 88),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 18 0 (by decide))⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [13,21,38] [] 0 0 (by decide)) u78 78),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1591,(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),Z1591,Z1591⟩,(R (R (zl 51 0 [50,55,59,35,19] (by decide)) u36 36) u56 56),(zb 48 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z995,(zp true [19,47,62] [] 0 0 (by decide)),Z995,Z995⟩,⟨(R u38 Z1965 38),(R (zp false [5,18,29] [] 0 0 (by decide)) u94 94),(R u38 Z1965 38),(R u38 Z1965 38)⟩,bk43.2.2.2.2.2.1⟩,⟨⟨Z268,(zp true [38,62] [32] 0 1 (by decide)),Z268,Z268⟩,⟨(R (R Z1143 u88 88) u94 94),(zp true [38,47,59] [] 0 0 (by decide)),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨bk107.2.1.1.2.1.2,(R (R (zp false [15,17,23] [] 0 0 (by decide)) u16 16) u88 88),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(m.conC 2 (by decide))⟩,⟨⟨Z472,(R (zp true [11,13,47] [] 0 0 (by decide)) u78 78),Z472,Z472⟩,⟨Z1418,(zp false [17,30] [40] 1 0 (by decide)),Z1418,Z1418⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [20,23,39] [] 0 0 (by decide)) u88 88),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zb 24 0 (by decide))⟩,⟨⟨Z750,(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),Z750,Z750⟩,⟨Z1614,(zp false [3,5,39] [] 0 0 (by decide)),Z1614,Z1614⟩,bk49.2.2.1.2.1,(m.conC 9 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zp true [19,47] [32] 0 1 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1019,(zp true [21,31,62] [] 0 0 (by decide)),Z1019,Z1019⟩,⟨Z2046,(R (zp false [5,23,33] [] 0 0 (by decide)) u88 88),Z2046,Z2046⟩,(R u64 (zu 59 0 [63,51,27] (by decide)) 64)⟩,⟨⟨(R u87 Z332 87),(zp true [7,11,31] [] 0 0 (by decide)),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R (R u87 Z1199 87) u88 88),(zp false [3,30] [40] 1 0 (by decide)),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R u107 (R u100 Z2276 100) 107),(R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u94 94),(R u107 (R u100 Z2276 100) 107),(R u107 (R u100 Z2276 100) 107)⟩,(zb 6 4 (by decide))⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [11,21,62] [] 0 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1470,(R (zp false [20,23] [40] 1 0 (by decide)) u88 88),Z1470,Z1470⟩,⟨bk49.1.2.2.2.1,(R (R (zp false [23,27,53] [] 0 0 (by decide)) u88 88) u92 92),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,(m.conC 5 (by decide))⟩,⟨⟨Z821,(zp true [14,21,31] [] 0 0 (by decide)),Z821,Z821⟩,⟨(R u64 Z1643 64),(zp false [3,20,39] [] 0 0 (by decide)),(R u64 Z1643 64),(R u64 Z1643 64)⟩,(R (R (zl 54 0 [55,52,50,38,22] (by decide)) u23 23) u56 56),(zb 62 4 (by decide))⟩⟩,⟨⟨⟨Z173,(zp true [21,62] [32] 0 1 (by decide)),Z173,Z173⟩,⟨(R u87 Z1072 87),(zp true [26,38,59] [] 0 0 (by decide)),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [5,29,53] [] 0 0 (by decide)) u94 94),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,bk109.2.2.2.2.2.2⟩,⟨⟨Z366,(zp true [7,19,26] [] 0 0 (by decide)),Z366,Z366⟩,⟨(R u90 Z1281 90),(zp false [6,9] [40] 1 0 (by decide)),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨bk109.1.2.1.2.1,(R (R (zp false [17,23,29] [] 0 0 (by decide)) u88 88) u94 94),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zb 13 1 (by decide))⟩,⟨⟨Z602,(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),Z602,Z602⟩,⟨Z1522,(R (zp false [24,29] [40] 1 0 (by decide)) u94 94),Z1522,Z1522⟩,⟨Z2575,(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),Z2575,Z2575⟩,(zb 41 5 (by decide))⟩,⟨⟨Z883,(zp true [14,31,62] [] 0 0 (by decide)),Z883,Z883⟩,⟨(R Z1782 u102 102),(zp false [3,39,54] [] 0 0 (by decide)),(R Z1782 u102 102),(R Z1782 u102 102)⟩,(R u120 (zu 55 1 [54,53,39] (by decide)) 120),(zp true [7,47] [32] 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zp true [11,21] [16] 1 0 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨(R Z908 u26 26),(zp true [14,47,59] [] 0 0 (by decide)),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨bk107.1.1.2.2.2.2,(R (zp false [5,6,29] [] 0 0 (by decide)) u94 94),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,(R (R u120 (R (zl 55 1 [54,51,63,39,23] (by decide)) u88 88) 120) u128 128)⟩,⟨⟨Z179,(zp true [26,47] [16] 1 0 (by decide)),Z179,Z179⟩,⟨Z1093,(zp true [26,47,59] [] 0 0 (by decide)),Z1093,Z1093⟩,⟨Z2155,(R (R (zp false [6,15,29] [] 0 0 (by decide)) u16 16) u94 94),Z2155,Z2155⟩,(R u126 (zu 61 1 [60,57,53] (by decide)) 126)⟩,⟨⟨(R Z377 u16 16),(zp true [7,19,62] [] 0 0 (by decide)),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1293,(R (zp false [6,27] [40] 1 0 (by decide)) u92 92),Z1293,Z1293⟩,⟨(R u45 (R u38 Z2331 38) 45),(R (zp false [17,23,57] [] 0 0 (by decide)) u88 88),(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,(zb 14 1 (by decide))⟩,⟨⟨(R Z615 u92 92),(R (zp true [13,19,21] [] 0 0 (by decide)) u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R (R Z1545 u26 26) u62 62),(zp false [24,54] [40] 1 0 (by decide)),(R (R Z1545 u26 26) u62 62),(R (R Z1545 u26 26) u62 62)⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 44 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z971,(zp true [19,28,31] [] 0 0 (by decide)),Z971,Z971⟩,⟨(R u100 Z1889 100),(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),(R u100 Z1889 100),(R u100 Z1889 100)⟩,(R u126 (R u90 (zu 57 1 [56,61,25] (by decide)) 90) 126)⟩,⟨⟨bk65.2.2.1.2.2.2,(zp true [31,38] [32] 0 1 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1110,(zp true [31,38,47] [] 0 0 (by decide)),Z1110,Z1110⟩,⟨(R u43 Z2225 43),(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(zl 62 1 [60,58,54,46,30] (by decide))⟩,⟨⟨(R Z403 u88 88),(zp true [7,31,59] [] 0 0 (by decide)),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1385,(zp false [9,57] [40] 1 0 (by decide)),Z1385,Z1385⟩,⟨Z2435,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),Z2435,Z2435⟩,(zb 20 0 (by decide))⟩,⟨⟨(R Z692 u16 16),(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u87 Z1603 87),(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),(R u87 Z1603 87),(R u87 Z1603 87)⟩,(R u120 (zu 51 1 [49,55,59] (by decide)) 120),(zb 51 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zp true [14,38] [32] 0 1 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1000,(zp true [21,26,47] [] 0 0 (by decide)),Z1000,Z1000⟩,⟨Z1997,(R (zp false [5,20,29] [] 0 0 (by decide)) u94 94),Z1997,Z1997⟩,bk107.2.2.2.1.1⟩,⟨⟨(R Z296 u102 102),(zp true [41,62] [32] 0 1 (by decide)),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u87 Z1187 87),(zp true [41,59,62] [] 0 0 (by decide)),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨bk43.2.1.2.1.1,(R (R (R (zp false [15,23,27] [] 0 0 (by decide)) u16 16) u88 88) u92 92),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(m.conC 11 (by decide))⟩,⟨⟨(R u90 Z488 90),(zp true [11,19,26] [] 0 0 (by decide)),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1423,(zp false [17,54] [40] 1 0 (by decide)),Z1423,Z1423⟩,⟨bk113.1.1.1.2.1,(R (R (zp false [20,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 26 2 (by decide))⟩,⟨⟨Z773,(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),Z773,Z773⟩,⟨Z1621,(zp false [3,9,39] [] 0 0 (by decide)),Z1621,Z1621⟩,(zl 52 1 [53,54,60,36,20] (by decide)),(m.conC 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zp true [21,31] [16] 0 0 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R Z1038 u88 88),(zp true [21,41,62] [] 0 0 (by decide)),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u38 Z2053 38),(R (zp false [5,23,57] [] 0 0 (by decide)) u88 88),(R u38 Z2053 38),(R u38 Z2053 38)⟩,(R (zl 59 1 [58,57,51,43,27] (by decide)) u92 92)⟩,⟨⟨(R u87 Z343 87),(R (zp true [7,13,21] [] 0 0 (by decide)) u78 78),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R Z1222 u23 23),(R (zp false [5,15] [40] 0 0 (by decide)) u16 16),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨bk45.1.2.1.2.1,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(zb 8 0 (by decide))⟩,⟨⟨bk107.1.1.2.1.1,(zp true [11,28,47] [] 0 0 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1483,(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),Z1483,Z1483⟩,⟨bk49.1.2.1.1.2.2,(R (R (zp false [23,29,53] [] 0 0 (by decide)) u88 88) u94 94),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 33 5 (by decide))⟩,⟨⟨(R Z826 u78 78),(zp true [14,26,47] [] 0 0 (by decide)),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R (R (R Z1675 u88 88) u94 94) u128 128),(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),(R (R (R Z1675 u88 88) u94 94) u128 128),(R (R (R Z1675 u88 88) u94 94) u128 128)⟩,(R u120 (R u87 (zu 54 1 [55,52,22] (by decide)) 87) 120),(R (zp true [7,13] [16] 1 0 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zp true [11,31] [16] 1 0 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u90 Z926 90),(zp true [19,21,28] [] 0 0 (by decide)),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u100 Z1873 100),(zp false [5,9,20] [] 0 0 (by decide)),(R u100 Z1873 100),(R u100 Z1873 100)⟩,bk113.2.2.2.1.2.2⟩,⟨⟨(R u100 Z185 100),(zp true [26,62] [16] 1 0 (by decide)),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1098,(zp true [28,31,41] [] 0 0 (by decide)),Z1098,Z1098⟩,⟨Z2201,(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),Z2201,Z2201⟩,(R (R u126 (R (zl 61 1 [60,63,57,45,29] (by decide)) u94 94) 126) u128 128)⟩,⟨⟨Z381,(zp true [7,21,59] [] 0 0 (by decide)),Z381,Z381⟩,⟨(R u90 Z1353 90),(zp false [9,17] [40] 1 0 (by decide)),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u45 (R u38 Z2338 38) 45),(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩,(zb 14 5 (by decide))⟩,⟨⟨bk45.1.1.1.1.1,(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1576,(R (zp false [27,33] [40] 1 0 (by decide)) u92 92),Z1576,Z1576⟩,bk113.2.1.1.1.2.2,(zb 47 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z986,(zp true [19,31,41] [] 0 0 (by decide)),Z986,Z986⟩,⟨bk109.1.1.2.2.2.1,(R (zp false [5,17,29] [] 0 0 (by decide)) u94 94),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,(R u90 (zu 57 1 [59,49,25] (by decide)) 90)⟩,⟨⟨Z247,(zp true [31,59] [16] 1 0 (by decide)),Z247,Z247⟩,⟨Z1114,(zp true [31,41,59] [] 0 0 (by decide)),Z1114,Z1114⟩,⟨bk107.2.1.1.1.1,(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(R u64 (zu 63 0 [59,47,31] (by decide)) 64)⟩,⟨⟨bk1.2.2.2.2.1.1,(zp true [7,41,62] [] 0 0 (by decide)),bk1.2.2.2.2.1.1,bk1.2.2.2.2.1.1⟩,⟨Z1403,(zp false [17,18] [40] 1 0 (by decide)),Z1403,Z1403⟩,⟨(R Z2484 u128 128),(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),(R Z2484 u128 128),(R Z2484 u128 128)⟩,(zb 20 4 (by decide))⟩,⟨⟨Z696,(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),Z696,Z696⟩,⟨(R u87 Z1607 87),(zp false [39,51] [40] 1 0 (by decide)),(R u87 Z1607 87),(R u87 Z1607 87)⟩,(R u120 (zu 51 1 [55,59,19] (by decide)) 120),(zb 51 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zp true [14,59] [16] 1 0 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1004,(zp true [21,28,47] [] 0 0 (by decide)),Z1004,Z1004⟩,⟨Z2017,(zp false [5,20,53] [] 0 0 (by decide)),Z2017,Z2017⟩,bk107.2.2.1.2.2.1⟩,⟨⟨Z300,(zp true [47,62] [16] 1 0 (by decide)),Z300,Z300⟩,⟨(R u87 Z1191 87),(R (zp false [3,15] [40] 1 0 (by decide)) u16 16),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨bk107.2.1.2.1.2.2,(R (R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u92 92) u94 94),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,(zb 5 0 (by decide))⟩,⟨⟨(R u90 Z501 90),(zp true [11,19,59] [] 0 0 (by decide)),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1433,(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),Z1433,Z1433⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zb 27 4 (by decide))⟩,⟨⟨Z808,(R (zp true [13,59,62] [] 0 0 (by decide)) u78 78),Z808,Z808⟩,⟨(R u64 Z1629 64),(R (zp false [3,17,23] [] 0 0 (by decide)) u88 88),(R u64 Z1629 64),(R u64 Z1629 64)⟩,(R u126 (zu 53 1 [52,61,21] (by decide)) 126),(m.conC 8 (by decide))⟩⟩,⟨⟨⟨Z139,(zp true [21,41] [16] 1 0 (by decide)),Z139,Z139⟩,⟨(R Z1063 u23 23),(zp true [26,28,47] [] 0 0 (by decide)),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R u100 Z2082 100),(R (zp false [5,27,39] [] 0 0 (by decide)) u92 92),(R u100 Z2082 100),(R u100 Z2082 100)⟩,bk45.2.2.2.2.2.1⟩,⟨⟨Z354,(R (zp true [7,13,59] [] 0 0 (by decide)) u78 78),Z354,Z354⟩,⟨(R (R Z1226 u23 23) u56 56),(zp false [5,20] [40] 1 0 (by decide)),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨bk109.1.2.2.2.1,(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(zb 9 4 (by decide))⟩,⟨⟨Z559,(zp true [11,31,62] [] 0 0 (by decide)),Z559,Z559⟩,⟨(R Z1513 u94 94),(zp false [20,53] [40] 1 0 (by decide)),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [23,39,54] [] 0 0 (by decide)) u88 88),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 38 0 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [14,28,41] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,(R u120 (zu 54 1 [55,62,38] (by decide)) 120),(zp true [7,21] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zp true [11,47] [16] 1 0 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R Z957 u23 23),(zp true [19,21,47] [] 0 0 (by decide)),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u100 Z1880 100),(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),(R u100 Z1880 100),(R u100 Z1880 100)⟩,(m.sepC 57 (by decide))⟩,⟨⟨Z194,(zp true [28,38] [32] 0 1 (by decide)),Z194,Z194⟩,⟨Z1102,(zp true [28,38,59] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨Z2205,(R (R (zp false [6,23,29] [] 0 0 (by decide)) u88 88) u94 94),Z2205,Z2205⟩,(m.sepC 62 (by decide))⟩,⟨⟨Z388,(zp true [7,26,59] [] 0 0 (by decide)),Z388,Z388⟩,⟨(R (R (R u90 Z1359 90) u92 92) u94 94),(R (zp false [9,27] [40] 1 0 (by decide)) u92 92),(R (R (R u90 Z1359 90) u92 92) u94 94),(R (R (R u90 Z1359 90) u92 92) u94 94)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zb 17 3 (by decide))⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1584,(R (zp false [27,54] [40] 1 0 (by decide)) u92 92),Z1584,Z1584⟩,(m.sepC 51 (by decide)),(zb 47 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(R (zp true [13,47] [32] 0 1 (by decide)) u78 78),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z992,(zp true [19,38,47] [] 0 0 (by decide)),Z992,Z992⟩,⟨(R u38 Z1956 38),(zp false [5,17,53] [] 0 0 (by decide)),(R u38 Z1956 38),(R u38 Z1956 38)⟩,(R u126 (R u90 (zu 57 1 [61,41,25] (by decide)) 90) 126)⟩,⟨⟨(R u38 Z262 38),(zp true [38,41] [32] 0 1 (by decide)),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1131,(zp true [31,59,62] [] 0 0 (by decide)),Z1131,Z1131⟩,⟨bk107.1.2.2.1.1,(R (zp false [9,20,23] [] 0 0 (by decide)) u88 88),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(zb 0 1 (by decide))⟩,⟨⟨Z455,(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),Z455,Z455⟩,⟨(R Z1409 u92 92),(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk49.1.1.1.2.1,(R (R (zp false [20,23,27] [] 0 0 (by decide)) u88 88) u92 92),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(zb 23 2 (by decide))⟩,⟨⟨(R Z747 u16 16),(R (zp true [13,28,59] [] 0 0 (by decide)) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1611,(zp false [3,5,20] [] 0 0 (by decide)),Z1611,Z1611⟩,bk49.2.2.1.1.2.2,(zb 53 5 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zp true [19,26] [32] 0 1 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1008,(zp true [21,31,41] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨Z2026,(R (R (zp false [5,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z2026,Z2026⟩,(R u64 (zu 59 0 [57,63,51] (by decide)) 64)⟩,⟨⟨Z328,(zp true [59,62] [32] 0 1 (by decide)),Z328,Z328⟩,⟨(R (R u87 Z1196 87) u88 88),(zp false [3,24] [40] 1 0 (by decide)),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R u107 (R u100 Z2273 100) 107),(R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u94 94),(R u107 (R u100 Z2273 100) 107),(R u107 (R u100 Z2273 100) 107)⟩,(zb 5 5 (by decide))⟩,⟨⟨bk43.1.1.1.2.1.1,(zp true [11,21,41] [] 0 0 (by decide)),bk43.1.1.1.2.1.1,bk43.1.1.1.2.1.1⟩,⟨Z1466,(zp false [18,53] [40] 1 0 (by decide)),Z1466,Z1466⟩,⟨bk49.1.2.2.1.1,(R (R (R (zp false [23,27,29] [] 0 0 (by decide)) u88 88) u92 92) u94 94),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zb 29 1 (by decide))⟩,⟨⟨Z812,(zp true [14,19,47] [] 0 0 (by decide)),Z812,Z812⟩,⟨Z1636,(zp false [3,18,39] [] 0 0 (by decide)),Z1636,Z1636⟩,(R u126 (zu 53 1 [49,61,21] (by decide)) 126),(m.conC 7 (by decide))⟩⟩,⟨⟨⟨(R Z164 u36 36),(zp true [21,59] [16] 1 0 (by decide)),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1068 u23 23),(zp true [26,31,47] [] 0 0 (by decide)),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u100 Z2093 100),(R (zp false [5,29,33] [] 0 0 (by decide)) u94 94),(R u100 Z2093 100),(R u100 Z2093 100)⟩,(R u126 bk109.2.2.2.1.2.1 126)⟩,⟨⟨Z360,(zp true [7,14,59] [] 0 0 (by decide)),Z360,Z360⟩,⟨(R Z1276 u26 26),(R (zp false [5,29] [40] 1 0 (by decide)) u94 94),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨bk109.1.2.1.2.2.2,(zp false [17,20,54] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zb 11 2 (by decide))⟩,⟨⟨(R Z588 u16 16),(zp true [11,47,59] [] 0 0 (by decide)),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1517 u94 94),(R (R (zp false [23,29] [40] 1 0 (by decide)) u88 88) u94 94),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk113.2.1.1.1.1,(R (R (zp false [27,29,53] [] 0 0 (by decide)) u92 92) u94 94),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 41 0 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [14,31,41] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R u38 Z1748 38),(zp false [3,33,39] [] 0 0 (by decide)),(R u38 Z1748 38),(R u38 Z1748 38)⟩,(R u87 (zu 54 1 [50,62,22] (by decide)) 87),(zp true [7,31] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zp true [11,62] [32] 0 1 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R u87 Z967 87),(zp true [19,26,31] [] 0 0 (by decide)),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u100 Z1885 100),(R (R (zp false [5,15,27] [] 0 0 (by decide)) u16 16) u92 92),(R u100 Z1885 100),(R u100 Z1885 100)⟩,(R (R (zl 57 0 [59,61,49,41,25] (by decide)) u26 26) u62 62)⟩,⟨⟨bk65.2.2.1.2.1.2,(zp true [28,47] [32] 0 1 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1106,(zp true [28,47,59] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [6,29,30] [] 0 0 (by decide)) u94 94),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(R (zl 62 1 [63,60,58,54,46] (by decide)) u128 128)⟩,⟨⟨Z397,(zp true [7,28,59] [] 0 0 (by decide)),Z397,Z397⟩,⟨Z1365,(zp false [9,39] [40] 1 0 (by decide)),Z1365,Z1365⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (R (zp false [18,23,27] [] 0 0 (by decide)) u88 88) u92 92),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,(zb 18 1 (by decide))⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1599,(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),Z1599,Z1599⟩,(R (R (zl 51 0 [49,55,59,35,19] (by decide)) u36 36) u56 56),(zb 48 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zp true [14,26] [16] 1 0 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z996,(zp true [19,59,62] [] 0 0 (by decide)),Z996,Z996⟩,⟨(R u38 Z1966 38),(zp false [5,18,51] [] 0 0 (by decide)),(R u38 Z1966 38),(R u38 Z1966 38)⟩,bk107.2.2.2.2.1.1⟩,⟨⟨Z276,(zp true [41,47] [16] 1 0 (by decide)),Z276,Z276⟩,⟨(R (R Z1145 u88 88) u94 94),(zp true [38,47,62] [] 0 0 (by decide)),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R u107 Z2241 107),(R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(m.conC 3 (by decide))⟩,⟨⟨Z477,(zp true [11,14,21] [] 0 0 (by decide)),Z477,Z477⟩,⟨Z1419,(zp false [17,33] [40] 1 0 (by decide)),Z1419,Z1419⟩,⟨bk49.1.1.2.1.2.2,(R (zp false [20,23,51] [] 0 0 (by decide)) u88 88),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,(zb 24 1 (by decide))⟩,⟨⟨Z755,(R (zp true [13,31,47] [] 0 0 (by decide)) u78 78),Z755,Z755⟩,⟨(R u87 Z1615 87),(zp false [3,5,51] [] 0 0 (by decide)),(R u87 Z1615 87),(R u87 Z1615 87)⟩,bk113.2.2.1.2.1,(zb 57 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.1,(zp true [19,59] [16] 1 0 (by decide)),bk1.2.1.1.1.2.1,bk1.2.1.1.1.2.1⟩,⟨Z1025,(zp true [21,38,47] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨Z2047,(R (zp false [5,23,39] [] 0 0 (by decide)) u88 88),Z2047,Z2047⟩,(zl 59 0 [58,57,51,43,27] (by decide))⟩,⟨⟨(R u87 Z334 87),(zp true [7,11,47] [] 0 0 (by decide)),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1212,(zp false [3,39] [40] 1 0 (by decide)),Z1212,Z1212⟩,⟨(R u107 (R u100 Z2277 100) 107),(R (R (zp false [15,29,57] [] 0 0 (by decide)) u16 16) u94 94),(R u107 (R u100 Z2277 100) 107),(R u107 (R u100 Z2277 100) 107)⟩,(zb 6 5 (by decide))⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [11,26,31] [] 0 0 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1471,(R (zp false [20,23] [46] 0 1 (by decide)) u88 88),Z1471,Z1471⟩,⟨bk49.1.2.2.1.2.2,(R (R (zp false [23,29,30] [] 0 0 (by decide)) u88 88) u94 94),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 31 0 (by decide))⟩,⟨⟨Z822,(zp true [14,21,38] [] 0 0 (by decide)),Z822,Z822⟩,⟨(R Z1646 u16 16),(R (R (zp false [3,23,29] [] 0 0 (by decide)) u88 88) u94 94),(R Z1646 u16 16),(R Z1646 u16 16)⟩,(R (R (zl 54 0 [55,52,62,38,22] (by decide)) u23 23) u56 56),(zb 62 5 (by decide))⟩⟩,⟨⟨⟨Z175,(zp true [26,28] [32] 0 1 (by decide)),Z175,Z175⟩,⟨Z1076,(zp true [26,38,62] [] 0 0 (by decide)),Z1076,Z1076⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [5,29,54] [] 0 0 (by decide)) u94 94),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,bk109.2.2.2.2.2.1⟩,⟨⟨Z369,(zp true [7,19,31] [] 0 0 (by decide)),Z369,Z369⟩,⟨(R u90 Z1283 90),(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨bk109.2.1.2.1.1,(R (zp false [17,23,39] [] 0 0 (by decide)) u88 88),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zb 13 2 (by decide))⟩,⟨⟨Z604,(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),Z604,Z604⟩,⟨Z1527,(zp false [24,30] [40] 1 0 (by decide)),Z1527,Z1527⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 42 0 (by decide))⟩,⟨⟨(R Z904 u26 26),(zp true [14,38,59] [] 0 0 (by decide)),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1784,(zp false [3,39,57] [] 0 0 (by decide)),Z1784,Z1784⟩,(R u120 (zu 55 1 [54,51,39] (by decide)) 120),(zp true [7,59] [32] 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zp true [11,21] [32] 0 1 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R u90 Z920 90),(zp true [14,47,62] [] 0 0 (by decide)),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨bk107.1.1.2.2.2.1,(zp false [5,6,39] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,(R (R u120 (R (zl 55 1 [53,51,63,39,23] (by decide)) u88 88) 120) u128 128)⟩,⟨⟨Z181,(zp true [26,47] [32] 0 1 (by decide)),Z181,Z181⟩,⟨Z1095,(zp true [26,47,62] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨Z2175,(zp false [6,17,20] [] 0 0 (by decide)),Z2175,Z2175⟩,(R u126 (zu 61 1 [57,53,45] (by decide)) 126)⟩,⟨⟨(R Z378 u16 16),(zp true [7,21,26] [] 0 0 (by decide)),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1306,(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),Z1306,Z1306⟩,⟨bk45.2.1.2.2.2.2,(R (R (zp false [17,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,(zb 14 2 (by decide))⟩,⟨⟨(R Z616 u92 92),(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1572,(R (R (zp false [27,29] [40] 1 0 (by decide)) u92 92) u94 94),Z1572,Z1572⟩,⟨bk113.2.1.2.2.1,(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zb 44 2 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z979 87),(zp true [19,28,47] [] 0 0 (by decide)),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1890,(zp false [5,17,20] [] 0 0 (by decide)),Z1890,Z1890⟩,(R u126 (zu 57 1 [59,61,49] (by decide)) 126)⟩,⟨⟨bk65.2.1.2.2.2.2,(zp true [31,41] [32] 0 1 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1111,(zp true [31,38,59] [] 0 0 (by decide)),Z1111,Z1111⟩,⟨bk107.1.2.2.2.2.1,(R (R (zp false [9,15,29] [] 0 0 (by decide)) u16 16) u94 94),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(R u64 (zu 63 0 [62,59,47] (by decide)) 64)⟩,⟨⟨(R Z404 u88 88),(zp true [7,31,62] [] 0 0 (by decide)),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1397,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),Z1397,Z1397⟩,⟨(R Z2457 u16 16),(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(zb 20 1 (by decide))⟩,⟨⟨(R Z693 u16 16),(R (zp true [13,26,31] [] 0 0 (by decide)) u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1604,(zp false [30,51] [40] 1 0 (by decide)),Z1604,Z1604⟩,(R u120 (R u100 (zu 51 1 [49,55,35] (by decide)) 100) 120),(zb 51 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zp true [14,41] [32] 0 1 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z1001,(zp true [21,26,59] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨Z2006,(zp false [5,20,33] [] 0 0 (by decide)),Z2006,Z2006⟩,bk107.2.2.1.2.2.2⟩,⟨⟨(R (R Z297 u78 78) u102 102),(zp true [47,59] [16] 1 0 (by decide)),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R u87 Z1188 87),(zp true [47,59,62] [] 0 0 (by decide)),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨bk43.2.1.2.2.2.2,(R (R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u88 88) u94 94),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,(zb 3 0 (by decide))⟩,⟨⟨Z489,(zp true [11,19,28] [] 0 0 (by decide)),Z489,Z489⟩,⟨Z1430,(zp false [18,20] [40] 1 0 (by decide)),Z1430,Z1430⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 27 0 (by decide))⟩,⟨⟨Z774,(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),Z774,Z774⟩,⟨Z1625,(R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u94 94),Z1625,Z1625⟩,(m.sepC 53 (by decide)),(zb 59 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zp true [21,31] [16] 1 0 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R (R Z1040 u88 88) u92 92),(zp true [21,47,59] [] 0 0 (by decide)),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2058,(R (zp false [5,24,29] [] 0 0 (by decide)) u94 94),Z2058,Z2058⟩,(R (R (zl 59 1 [58,63,51,43,27] (by decide)) u92 92) u128 128)⟩,⟨⟨(R u87 Z346 87),(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R (R Z1223 u23 23) u56 56),(R (zp false [5,15] [46] 0 1 (by decide)) u16 16),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨(R u45 Z2312 45),(zp false [17,18,51] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(zb 9 0 (by decide))⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [11,31,41] [] 0 0 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1490,(zp false [20,30] [40] 1 0 (by decide)),Z1490,Z1490⟩,⟨bk113.1.2.2.1.1,(R (R (zp false [23,29,54] [] 0 0 (by decide)) u88 88) u94 94),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 37 0 (by decide))⟩,⟨⟨(R Z827 u78 78),(zp true [14,26,59] [] 0 0 (by decide)),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,(R u120 (zu 54 1 [55,50,62] (by decide)) 120),(zp true [7,14] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zp true [11,31] [32] 0 1 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R u90 Z927 90),(zp true [19,21,31] [] 0 0 (by decide)),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u100 Z1875 100),(R (zp false [5,9,23] [] 0 0 (by decide)) u88 88),(R u100 Z1875 100),(R u100 Z1875 100)⟩,bk113.2.2.2.1.2.1⟩,⟨⟨(R u100 Z186 100),(zp true [26,62] [32] 0 1 (by decide)),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1099,(zp true [28,31,47] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨Z2202,(zp false [6,18,30] [] 0 0 (by decide)),Z2202,Z2202⟩,(R (R u126 (R (zl 61 1 [60,63,53,45,29] (by decide)) u94 94) 126) u128 128)⟩,⟨⟨Z383,(zp true [7,21,62] [] 0 0 (by decide)),Z383,Z383⟩,⟨(R (R (R u90 Z1354 90) u92 92) u94 94),(zp false [9,18] [40] 1 0 (by decide)),(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R (R u90 Z1354 90) u92 92) u94 94)⟩,⟨bk109.2.2.1.1.1,(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,(zb 17 0 (by decide))⟩,⟨⟨bk45.1.1.1.2.1,(R (zp true [13,19,47] [] 0 0 (by decide)) u78 78),bk45.1.1.1.2.1,bk45.1.1.1.2.1⟩,⟨Z1578,(R (zp false [27,39] [40] 1 0 (by decide)) u92 92),Z1578,Z1578⟩,bk113.2.1.1.2.2.2,(zb 47 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(R (zp true [13,38] [32] 0 1 (by decide)) u78 78),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z989,(zp true [19,31,47] [] 0 0 (by decide)),Z989,Z989⟩,⟨(R u38 Z1950 38),(zp false [5,17,30] [] 0 0 (by decide)),(R u38 Z1950 38),(R u38 Z1950 38)⟩,(R u90 (zu 57 1 [59,41,25] (by decide)) 90)⟩,⟨⟨Z255,(zp true [31,59] [32] 0 1 (by decide)),Z255,Z255⟩,⟨Z1115,(zp true [31,41,62] [] 0 0 (by decide)),Z1115,Z1115⟩,⟨bk107.1.2.2.2.1.1,(zp false [9,17,20] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(R u64 (R (R (zl 63 0 [61,59,55,47,31] (by decide)) u56 56) u62 62) 64)⟩,⟨⟨Z429,(zp true [7,47,59] [] 0 0 (by decide)),Z429,Z429⟩,⟨Z1404,(zp false [17,20] [40] 1 0 (by decide)),Z1404,Z1404⟩,⟨(R Z2485 u128 128),(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),(R Z2485 u128 128),(R Z2485 u128 128)⟩,(zb 20 5 (by decide))⟩,⟨⟨(R Z697 u16 16),(R (zp true [13,28,31] [] 0 0 (by decide)) u78 78),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1608,(zp false [39,57] [40] 1 0 (by decide)),Z1608,Z1608⟩,(R u120 (R u100 (zu 51 1 [55,35,19] (by decide)) 100) 120),(zb 53 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zp true [14,59] [32] 0 1 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1005,(zp true [21,28,59] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨Z2018,(zp false [5,20,54] [] 0 0 (by decide)),Z2018,Z2018⟩,(zl 58 1 [59,56,62,50,26] (by decide))⟩,⟨⟨Z307,(zp true [47,62] [32] 0 0 (by decide)),Z307,Z307⟩,⟨(R u87 Z1192 87),(zp false [3,17] [40] 1 0 (by decide)),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u107 (R u100 Z2270 100) 107),(R (R (zp false [15,27,30] [] 0 0 (by decide)) u16 16) u92 92),(R u107 (R u100 Z2270 100) 107),(R u107 (R u100 Z2270 100) 107)⟩,(zb 5 1 (by decide))⟩,⟨⟨(R u90 Z505 90),(zp true [11,21,26] [] 0 0 (by decide)),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R Z1434 u26 26),(zp false [18,30] [40] 1 0 (by decide)),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨bk113.1.1.1.1.1,(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,(zb 27 5 (by decide))⟩,⟨⟨Z809,(zp true [14,19,21] [] 0 0 (by decide)),Z809,Z809⟩,⟨Z1630,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),Z1630,Z1630⟩,(R u126 (R u120 (zu 53 1 [55,49,61] (by decide)) 120) 126),(zb 59 4 (by decide))⟩⟩,⟨⟨⟨Z141,(zp true [21,41] [32] 0 1 (by decide)),Z141,Z141⟩,⟨(R Z1064 u23 23),(zp true [26,28,59] [] 0 0 (by decide)),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R u120 Z2083 120),(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),(R u120 Z2083 120),(R u120 Z2083 120)⟩,bk45.2.2.2.2.1.2⟩,⟨⟨Z356,(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),Z356,Z356⟩,⟨(R Z1227 u56 56),(R (zp false [5,23] [40] 1 0 (by decide)) u88 88),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨bk109.2.1.1.1.1,(zp false [17,20,39] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zb 9 5 (by decide))⟩,⟨⟨Z565,(zp true [11,38,59] [] 0 0 (by decide)),Z565,Z565⟩,⟨(R Z1514 u94 94),(zp false [20,54] [40] 1 0 (by decide)),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨bk113.1.2.2.2.2.1,(R (R (zp false [27,29,33] [] 0 0 (by decide)) u92 92) u94 94),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 38 1 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [14,28,47] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,(R u120 (R u87 (zu 54 1 [55,62,22] (by decide)) 87) 120),(zp true [7,26] [16] 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zp true [11,47] [32] 0 1 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R Z958 u23 23),(zp true [19,21,59] [] 0 0 (by decide)),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u100 Z1882 100),(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),(R u100 Z1882 100),(R u100 Z1882 100)⟩,(zu 57 0 [56,59,41] (by decide))⟩,⟨⟨bk1.2.2.1.2.1.2,(zp true [28,41] [16] 1 0 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1103,(zp true [28,41,47] [] 0 0 (by decide)),Z1103,Z1103⟩,⟨Z2206,(R (zp false [6,23,39] [] 0 0 (by decide)) u88 88),Z2206,Z2206⟩,(R u64 (zu 62 0 [63,60,54] (by decide)) 64)⟩,⟨⟨Z390,(zp true [7,26,62] [] 0 0 (by decide)),Z390,Z390⟩,⟨Z1360,(R (zp false [9,29] [40] 1 0 (by decide)) u94 94),Z1360,Z1360⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [18,20,23] [] 0 0 (by decide)) u88 88),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 17 4 (by decide))⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [13,21,28] [] 0 0 (by decide)) u78 78),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1585,(R (zp false [27,57] [40] 1 0 (by decide)) u92 92),Z1585,Z1585⟩,(R (zl 51 0 [50,49,55,59,19] (by decide)) u56 56),(m.conC 10 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(R (zp true [13,59] [16] 1 0 (by decide)) u78 78),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z993,(zp true [19,41,47] [] 0 0 (by decide)),Z993,Z993⟩,⟨(R u38 Z1959 38),(zp false [5,18,20] [] 0 0 (by decide)),(R u38 Z1959 38),(R u38 Z1959 38)⟩,bk43.2.2.2.2.1.2⟩,⟨⟨(R u38 Z263 38),(zp true [38,47] [32] 0 1 (by decide)),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1140,(zp true [38,41,47] [] 0 0 (by decide)),Z1140,Z1140⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(m.conC 1 (by decide))⟩,⟨⟨Z459,(R (zp true [11,13,21] [] 0 0 (by decide)) u78 78),Z459,Z459⟩,⟨(R Z1410 u92 92),(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk49.1.1.1.2.2.1,(R (R (zp false [20,23,29] [] 0 0 (by decide)) u88 88) u94 94),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,(zb 23 4 (by decide))⟩,⟨⟨(R Z748 u16 16),(R (zp true [13,28,62] [] 0 0 (by decide)) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u87 Z1612 87),(R (zp false [3,5,23] [] 0 0 (by decide)) u88 88),(R u87 Z1612 87),(R u87 Z1612 87)⟩,bk49.2.1.2.2.2.2,(m.conC 3 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zp true [19,31] [32] 0 1 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1009,(zp true [21,31,47] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨Z2043,(R (R (zp false [5,23,29] [] 0 0 (by decide)) u88 88) u94 94),Z2043,Z2043⟩,(R u64 (zu 59 0 [57,63,27] (by decide)) 64)⟩,⟨⟨(R u87 Z329 87),(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R (R u87 Z1197 87) u88 88),(R (zp false [3,27] [40] 1 0 (by decide)) u92 92),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨bk107.2.1.2.2.2.2,(R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u94 94),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,(zb 6 0 (by decide))⟩,⟨⟨bk43.1.1.1.1.1,(zp true [11,21,47] [] 0 0 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1467,(zp false [18,54] [40] 1 0 (by decide)),Z1467,Z1467⟩,⟨bk49.1.2.1.2.2.1,(R (R (zp false [23,27,30] [] 0 0 (by decide)) u88 88) u92 92),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 29 2 (by decide))⟩,⟨⟨Z813,(zp true [14,19,62] [] 0 0 (by decide)),Z813,Z813⟩,⟨(R u64 Z1638 64),(R (zp false [3,20,23] [] 0 0 (by decide)) u88 88),(R u64 Z1638 64),(R u64 Z1638 64)⟩,(m.sepC 54 (by decide)),(zb 62 0 (by decide))⟩⟩,⟨⟨⟨(R Z165 u36 36),(zp true [21,59] [32] 0 1 (by decide)),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u87 Z1070 87),(zp true [26,31,59] [] 0 0 (by decide)),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u120 (R u100 Z2094 100) 120),(R (zp false [5,29,39] [] 0 0 (by decide)) u94 94),(R u120 (R u100 Z2094 100) 120),(R u120 (R u100 Z2094 100) 120)⟩,(R u126 bk109.2.2.2.1.1 126)⟩,⟨⟨Z363,(zp true [7,14,62] [] 0 0 (by decide)),Z363,Z363⟩,⟨(R Z1278 u26 26),(R (zp false [5,29] [46] 0 0 (by decide)) u94 94),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨bk109.1.2.2.1.1,(R (zp false [17,23,24] [] 0 0 (by decide)) u88 88),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zb 11 5 (by decide))⟩,⟨⟨(R Z590 u16 16),(zp true [11,47,62] [] 0 0 (by decide)),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1518,(R (R (zp false [23,29] [46] 0 1 (by decide)) u88 88) u94 94),Z1518,Z1518⟩,⟨bk113.1.2.2.2.2.2,(R (R (zp false [27,29,54] [] 0 0 (by decide)) u92 92) u94 94),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 41 1 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [14,31,47] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R u38 Z1749 38),(zp false [3,39,51] [] 0 0 (by decide)),(R u38 Z1749 38),(R u38 Z1749 38)⟩,(R u87 (zu 54 1 [62,38,22] (by decide)) 87),(zp true [7,41] [16] 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R u87 Z968 87),(zp true [19,26,41] [] 0 0 (by decide)),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u100 Z1886 100),(R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u94 94),(R u100 Z1886 100),(R u100 Z1886 100)⟩,(R u126 (zu 57 1 [56,59,61] (by decide)) 126)⟩,⟨⟨bk65.2.2.1.1.2.1,(zp true [28,59] [16] 1 0 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1107,(zp true [28,47,62] [] 0 0 (by decide)),Z1107,Z1107⟩,⟨bk43.1.2.2.1.2.1,(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,(R (zl 62 1 [63,60,58,46,30] (by decide)) u128 128)⟩,⟨⟨(R Z400 u88 88),(zp true [7,28,62] [] 0 0 (by decide)),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1369,(zp false [9,51] [40] 1 0 (by decide)),Z1369,Z1369⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (R (zp false [18,23,29] [] 0 0 (by decide)) u88 88) u94 94),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zb 18 2 (by decide))⟩,⟨⟨bk109.1.1.1.2.2.1,(R (zp true [13,21,47] [] 0 0 (by decide)) u78 78),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R u87 Z1600 87),(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),(R u87 Z1600 87),(R u87 Z1600 87)⟩,(R u120 (zu 51 1 [50,55,59] (by decide)) 120),(zb 48 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zp true [14,26] [32] 0 1 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z997,(zp true [21,26,28] [] 0 0 (by decide)),Z997,Z997⟩,⟨(R u38 Z1967 38),(R (zp false [5,20,23] [] 0 0 (by decide)) u88 88),(R u38 Z1967 38),(R u38 Z1967 38)⟩,bk107.2.2.2.2.1.2⟩,⟨⟨Z285,(zp true [41,47] [32] 0 1 (by decide)),Z285,Z285⟩,⟨(R (R Z1147 u88 88) u94 94),(zp true [38,59,62] [] 0 0 (by decide)),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2242,(R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u94 94),Z2242,Z2242⟩,(zb 0 4 (by decide))⟩,⟨⟨(R Z480 u26 26),(zp true [11,14,47] [] 0 0 (by decide)),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1420,(zp false [17,39] [40] 1 0 (by decide)),Z1420,Z1420⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [20,23,53] [] 0 0 (by decide)) u88 88),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,(zb 24 2 (by decide))⟩,⟨⟨Z758,(R (zp true [13,31,59] [] 0 0 (by decide)) u78 78),Z758,Z758⟩,⟨(R u87 Z1616 87),(R (zp false [3,6,23] [] 0 0 (by decide)) u88 88),(R u87 Z1616 87),(R u87 Z1616 87)⟩,bk113.2.2.1.1.1,(zb 57 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zp true [19,59] [32] 0 1 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨Z1031,(zp true [21,38,59] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨Z2048,(R (zp false [5,23,51] [] 0 0 (by decide)) u88 88),Z2048,Z2048⟩,(R (zl 59 1 [58,57,63,51,43] (by decide)) u128 128)⟩,⟨⟨Z335,(zp true [7,11,62] [] 0 0 (by decide)),Z335,Z335⟩,⟨Z1213,(zp false [3,51] [40] 1 0 (by decide)),Z1213,Z1213⟩,⟨bk107.2.2.1.1.1,(zp false [17,18,20] [] 0 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,(zb 7 0 (by decide))⟩,⟨⟨bk107.1.1.1.1.1,(zp true [11,26,47] [] 0 0 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1472,(zp false [20,24] [40] 1 0 (by decide)),Z1472,Z1472⟩,⟨bk49.1.2.2.1.2.1,(R (R (zp false [23,29,33] [] 0 0 (by decide)) u88 88) u94 94),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zb 31 1 (by decide))⟩,⟨⟨Z823,(zp true [14,21,47] [] 0 0 (by decide)),Z823,Z823⟩,⟨(R (R (R Z1672 u88 88) u92 92) u94 94),(R (zp false [3,23,39] [] 0 0 (by decide)) u88 88),(R (R (R Z1672 u88 88) u92 92) u94 94),(R (R (R Z1672 u88 88) u92 92) u94 94)⟩,(R (R (zl 54 0 [55,50,62,38,22] (by decide)) u23 23) u56 56),(zb 63 3 (by decide))⟩⟩,⟨⟨⟨(R u100 Z176 100),(zp true [26,31] [32] 0 1 (by decide)),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1077,(zp true [26,41,47] [] 0 0 (by decide)),Z1077,Z1077⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [5,29,57] [] 0 0 (by decide)) u94 94),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,bk109.2.2.2.2.1⟩,⟨⟨Z372,(zp true [7,19,38] [] 0 0 (by decide)),Z372,Z372⟩,⟨(R u90 Z1284 90),(zp false [6,17] [40] 1 0 (by decide)),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u109 Z2328 109),(R (zp false [17,23,51] [] 0 0 (by decide)) u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zb 13 3 (by decide))⟩,⟨⟨(R Z612 u92 92),(R (zp true [13,14,47] [] 0 0 (by decide)) u78 78),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1533,(zp false [24,39] [40] 1 0 (by decide)),Z1533,Z1533⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 42 2 (by decide))⟩,⟨⟨(R Z905 u26 26),(zp true [14,41,47] [] 0 0 (by decide)),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R u107 (R u100 Z1815 100) 107),(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),(R u107 (R u100 Z1815 100) 107),(R u107 (R u100 Z1815 100) 107)⟩,(R u120 (zu 55 1 [53,51,39] (by decide)) 120),(zp true [7,62] [32] 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zp true [11,26] [32] 0 1 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨(R u90 Z923 90),(zp true [14,59,62] [] 0 0 (by decide)),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R u100 Z1869 100),(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),(R u100 Z1869 100),(R u100 Z1869 100)⟩,(m.sepC 56 (by decide))⟩,⟨⟨(R u100 Z182 100),(zp true [26,59] [16] 1 0 (by decide)),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1096,(zp true [26,59,62] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨Z2177,(R (zp false [6,17,23] [] 0 0 (by decide)) u88 88),Z2177,Z2177⟩,(R (R u126 (zl 61 1 [60,63,57,53,45] (by decide)) 126) u128 128)⟩,⟨⟨(R Z379 u16 16),(zp true [7,21,31] [] 0 0 (by decide)),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u90 Z1341 90),(zp false [6,30] [40] 1 0 (by decide)),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u45 (R u38 Z2334 38) 45),(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,(zb 14 3 (by decide))⟩,⟨⟨(R Z617 u92 92),(R (zp true [13,19,28] [] 0 0 (by decide)) u78 78),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1573,(R (R (zp false [27,29] [46] 0 1 (by decide)) u92 92) u94 94),Z1573,Z1573⟩,⟨bk113.2.1.2.1.1,(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 44 5 (by decide))⟩⟩,⟨⟨⟨Z35,(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),Z35,Z35⟩,⟨(R u87 Z980 87),(zp true [19,28,59] [] 0 0 (by decide)),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u45 (R u38 Z1892 38) 45),(R (zp false [5,17,23] [] 0 0 (by decide)) u88 88),(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,(R u126 (zu 57 1 [59,61,41] (by decide)) 126)⟩,⟨⟨bk65.2.2.1.1.1,(zp true [31,47] [16] 1 0 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1112,(zp true [31,38,62] [] 0 0 (by decide)),Z1112,Z1112⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [9,15,30] [] 0 0 (by decide)) u16 16),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,(R u64 (zu 63 0 [62,59,31] (by decide)) 64)⟩,⟨⟨(R Z405 u88 88),(zp true [7,41,47] [] 0 0 (by decide)),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1398,(R (zp false [15,30] [40] 0 0 (by decide)) u16 16),Z1398,Z1398⟩,⟨Z2476,(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),Z2476,Z2476⟩,(zb 20 2 (by decide))⟩,⟨⟨(R Z694 u16 16),(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1605,(zp false [30,54] [40] 1 0 (by decide)),Z1605,Z1605⟩,(R u120 (zu 51 1 [49,55,19] (by decide)) 120),(zb 51 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zp true [14,47] [16] 1 0 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z1002,(zp true [21,26,62] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨Z2008,(zp false [5,20,39] [] 0 0 (by decide)),Z2008,Z2008⟩,bk107.2.2.2.2.2.2⟩,⟨⟨(R (R Z298 u78 78) u102 102),(zp true [47,59] [32] 0 1 (by decide)),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u87 Z1189 87),(zp false [3,6] [40] 1 0 (by decide)),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨bk43.2.1.2.2.1.2,(R (R (zp false [15,23,30] [] 0 0 (by decide)) u16 16) u88 88),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(zb 3 2 (by decide))⟩,⟨⟨(R u90 Z495 90),(zp true [11,19,31] [] 0 0 (by decide)),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1431,(zp false [18,24] [40] 1 0 (by decide)),Z1431,Z1431⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 27 1 (by decide))⟩,⟨⟨Z775,(R (zp true [13,47,59] [] 0 0 (by decide)) u78 78),Z775,Z775⟩,⟨Z1626,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),Z1626,Z1626⟩,(R (R (zl 53 0 [52,55,49,61,21] (by decide)) u56 56) u62 62),(zb 59 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zp true [21,31] [32] 0 0 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R (R Z1041 u88 88) u92 92),(zp true [21,47,62] [] 0 0 (by decide)),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u38 Z2064 38),(R (R (zp false [5,27,29] [] 0 0 (by decide)) u92 92) u94 94),(R u38 Z2064 38),(R u38 Z2064 38)⟩,(R (R (zl 59 1 [57,63,51,43,27] (by decide)) u92 92) u128 128)⟩,⟨⟨Z348,(R (zp true [7,13,31] [] 0 0 (by decide)) u78 78),Z348,Z348⟩,⟨(R (R Z1224 u23 23) u56 56),(zp false [5,17] [40] 1 0 (by decide)),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [17,20,23] [] 0 0 (by decide)) u88 88),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(zb 9 1 (by decide))⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [11,31,47] [] 0 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1503,(zp false [20,33] [40] 1 0 (by decide)),Z1503,Z1503⟩,⟨bk113.1.2.2.1.2.1,(R (R (zp false [23,29,57] [] 0 0 (by decide)) u88 88) u94 94),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 37 1 (by decide))⟩,⟨⟨(R Z829 u78 78),(zp true [14,26,62] [] 0 0 (by decide)),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R (R (R (R Z1677 u88 88) u92 92) u94 94) u128 128),(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),(R (R (R (R Z1677 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1677 u88 88) u92 92) u94 94) u128 128)⟩,(R u120 (zu 54 1 [55,50,38] (by decide)) 120),(zp true [7,19] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zp true [11,38] [32] 0 1 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z932,(zp true [19,21,38] [] 0 0 (by decide)),Z932,Z932⟩,⟨(R u100 Z1876 100),(R (zp false [5,9,29] [] 0 0 (by decide)) u94 94),(R u100 Z1876 100),(R u100 Z1876 100)⟩,bk113.2.2.2.2.1.2⟩,⟨⟨(R u100 Z187 100),(zp true [28,31] [16] 1 0 (by decide)),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1100,(zp true [28,31,59] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨Z2203,(R (zp false [6,20,23] [] 0 0 (by decide)) u88 88),Z2203,Z2203⟩,(R u126 (R (zl 61 1 [60,57,53,45,29] (by decide)) u94 94) 126)⟩,⟨⟨Z384,(zp true [7,26,31] [] 0 0 (by decide)),Z384,Z384⟩,⟨(R (R (R u90 Z1355 90) u92 92) u94 94),(zp false [9,20] [40] 1 0 (by decide)),(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R (R u90 Z1355 90) u92 92) u94 94)⟩,⟨(R u126 bk109.2.2.1.1.2 126),(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),(R u126 bk109.2.2.1.1.2 126),(R u126 bk109.2.2.1.1.2 126)⟩,(zb 17 1 (by decide))⟩,⟨⟨bk45.1.1.1.1.2.2,(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),bk45.1.1.1.1.2.2,bk45.1.1.1.1.2.2⟩,⟨Z1579,(R (zp false [27,51] [40] 1 0 (by decide)) u92 92),Z1579,Z1579⟩,bk113.2.1.1.1.2.1,(zb 47 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z990,(zp true [19,31,59] [] 0 0 (by decide)),Z990,Z990⟩,⟨(R u38 Z1953 38),(zp false [5,17,39] [] 0 0 (by decide)),(R u38 Z1953 38),(R u38 Z1953 38)⟩,(R u126 (zu 57 1 [61,49,41] (by decide)) 126)⟩,⟨⟨(R u38 Z256 38),(zp true [31,62] [16] 1 0 (by decide)),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1127,(zp true [31,47,59] [] 0 0 (by decide)),Z1127,Z1127⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(zb 0 0 (by decide))⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [7,47,62] [] 0 0 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R Z1407 u92 92),(zp false [17,20] [46] 0 1 (by decide)),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R Z2486 u128 128),(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),(R Z2486 u128 128),(R Z2486 u128 128)⟩,(zb 23 0 (by decide))⟩,⟨⟨Z724,(R (zp true [13,28,38] [] 0 0 (by decide)) u78 78),Z724,Z724⟩,⟨(R u87 Z1609 87),(zp false [3,5,6] [] 0 0 (by decide)),(R u87 Z1609 87),(R u87 Z1609 87)⟩,(R u100 (zu 51 1 [59,35,19] (by decide)) 100),(zb 53 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zp true [14,62] [16] 1 0 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1006,(zp true [21,28,62] [] 0 0 (by decide)),Z1006,Z1006⟩,⟨Z2020,(zp false [5,20,57] [] 0 0 (by decide)),Z2020,Z2020⟩,(m.sepC 59 (by decide))⟩,⟨⟨Z309,(zp true [47,62] [32] 0 1 (by decide)),Z309,Z309⟩,⟨(R u87 Z1193 87),(zp false [3,18] [40] 1 0 (by decide)),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨bk107.2.1.2.2.1.1,(R (R (zp false [15,27,39] [] 0 0 (by decide)) u16 16) u92 92),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,(zb 5 2 (by decide))⟩,⟨⟨(R Z507 u78 78),(zp true [11,21,28] [] 0 0 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1435 u26 26),(zp false [18,33] [40] 1 0 (by decide)),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u113 Z2521 113),(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zb 28 0 (by decide))⟩,⟨⟨Z810,(zp true [14,19,26] [] 0 0 (by decide)),Z810,Z810⟩,⟨(R u64 Z1632 64),(zp false [3,17,39] [] 0 0 (by decide)),(R u64 Z1632 64),(R u64 Z1632 64)⟩,(R u120 (zu 53 1 [55,49,21] (by decide)) 120),(m.conC 0 (by decide))⟩⟩,⟨⟨⟨Z158,(zp true [21,47] [16] 1 0 (by decide)),Z158,Z158⟩,⟨(R Z1065 u23 23),(zp true [26,28,62] [] 0 0 (by decide)),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u120 Z2085 120),(R (zp false [5,27,54] [] 0 0 (by decide)) u92 92),(R u120 Z2085 120),(R u120 Z2085 120)⟩,bk45.2.2.1.2.2.2⟩,⟨⟨Z357,(zp true [7,14,31] [] 0 0 (by decide)),Z357,Z357⟩,⟨Z1254,(R (zp false [5,23] [46] 0 1 (by decide)) u88 88),Z1254,Z1254⟩,⟨bk109.1.2.2.1.2,(zp false [17,20,51] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zb 11 0 (by decide))⟩,⟨⟨Z579,(zp true [11,41,47] [] 0 0 (by decide)),Z579,Z579⟩,⟨(R Z1515 u94 94),(zp false [20,57] [40] 1 0 (by decide)),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨bk113.1.2.2.2.1,(R (R (zp false [27,29,39] [] 0 0 (by decide)) u92 92) u94 94),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 38 3 (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [14,28,59] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,(R u120 (R u87 (zu 54 1 [55,38,22] (by decide)) 87) 120),(zp true [7,26] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zp true [11,59] [16] 1 0 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R Z959 u23 23),(zp true [19,21,62] [] 0 0 (by decide)),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u100 Z1883 100),(R (R (zp false [5,15,23] [] 0 0 (by decide)) u16 16) u88 88),(R u100 Z1883 100),(R u100 Z1883 100)⟩,(R (R (zl 57 0 [56,59,61,49,25] (by decide)) u26 26) u62 62)⟩,⟨⟨bk1.2.2.1.1.2.2,(zp true [28,41] [32] 0 1 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1104,(zp true [28,41,59] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨bk43.1.2.2.2.2.1,(R (R (zp false [6,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,(R u64 (zu 62 0 [63,54,30] (by decide)) 64)⟩,⟨⟨Z392,(zp true [7,28,31] [] 0 0 (by decide)),Z392,Z392⟩,⟨Z1361,(zp false [9,30] [40] 1 0 (by decide)),Z1361,Z1361⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zb 17 5 (by decide))⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [13,21,31] [] 0 0 (by decide)) u78 78),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1588,(R (zp false [29,30] [40] 1 0 (by decide)) u94 94),Z1588,Z1588⟩,(R (R (zl 51 0 [50,49,55,35,19] (by decide)) u36 36) u56 56),(zb 47 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(R (zp true [13,59] [32] 0 1 (by decide)) u78 78),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z994,(zp true [19,47,59] [] 0 0 (by decide)),Z994,Z994⟩,⟨(R u38 Z1962 38),(R (zp false [5,18,23] [] 0 0 (by decide)) u88 88),(R u38 Z1962 38),(R u38 Z1962 38)⟩,bk43.2.2.2.1.2.1⟩,⟨⟨(R u38 Z267 38),(zp true [38,59] [32] 0 1 (by decide)),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R (R Z1142 u88 88) u94 94),(zp true [38,41,59] [] 0 0 (by decide)),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨bk107.1.2.1.2.2.1,(R (R (zp false [9,23,29] [] 0 0 (by decide)) u88 88) u94 94),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(zb 0 2 (by decide))⟩,⟨⟨Z466,(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),Z466,Z466⟩,⟨(R Z1411 u92 92),(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk49.1.1.1.1.1,(R (zp false [20,23,33] [] 0 0 (by decide)) u88 88),bk49.1.1.1.1.1,bk49.1.1.1.1.1⟩,(zb 23 5 (by decide))⟩,⟨⟨(R Z749 u16 16),(R (zp true [13,31,38] [] 0 0 (by decide)) u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u87 Z1613 87),(R (zp false [3,5,29] [] 0 0 (by decide)) u94 94),(R u87 Z1613 87),(R u87 Z1613 87)⟩,bk49.2.2.1.2.2.1,(zb 54 5 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(zp true [19,47] [16] 1 0 (by decide)),bk1.2.1.2.1.2.1,bk1.2.1.2.1.2.1⟩,⟨Z1018,(zp true [21,31,59] [] 0 0 (by decide)),Z1018,Z1018⟩,⟨Z2044,(R (zp false [5,23,30] [] 0 0 (by decide)) u88 88),Z2044,Z2044⟩,(zu 59 0 [57,51,27] (by decide))⟩,⟨⟨Z331,(zp true [7,11,19] [] 0 0 (by decide)),Z331,Z331⟩,⟨(R (R u87 Z1198 87) u88 88),(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨bk107.2.1.2.2.1.2,(R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u94 94),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,(zb 6 2 (by decide))⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [11,21,59] [] 0 0 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1468,(zp false [18,57] [40] 1 0 (by decide)),Z1468,Z1468⟩,⟨bk49.1.2.1.2.1,(R (R (zp false [23,27,51] [] 0 0 (by decide)) u88 88) u92 92),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 29 3 (by decide))⟩,⟨⟨Z820,(zp true [14,21,26] [] 0 0 (by decide)),Z820,Z820⟩,⟨(R u64 Z1640 64),(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),(R u64 Z1640 64),(R u64 Z1640 64)⟩,(R (R (zl 54 0 [55,52,50,62,22] (by decide)) u23 23) u56 56),(m.conC 6 (by decide))⟩⟩,⟨⟨⟨Z172,(zp true [21,62] [16] 1 0 (by decide)),Z172,Z172⟩,⟨(R u87 Z1071 87),(zp true [26,31,62] [] 0 0 (by decide)),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u120 Z2095 120),(R (zp false [5,29,51] [] 0 0 (by decide)) u94 94),(R u120 Z2095 120),(R u120 Z2095 120)⟩,(R u126 bk109.2.2.1.2.2.2 126)⟩,⟨⟨Z365,(zp true [7,19,21] [] 0 0 (by decide)),Z365,Z365⟩,⟨(R Z1279 u26 26),(R (zp false [5,29] [46] 0 1 (by decide)) u94 94),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨bk109.1.2.1.2.2.1,(R (R (zp false [17,23,27] [] 0 0 (by decide)) u88 88) u92 92),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zb 13 0 (by decide))⟩,⟨⟨Z596,(zp true [11,59,62] [] 0 0 (by decide)),Z596,Z596⟩,⟨Z1521,(R (zp false [24,27] [40] 1 0 (by decide)) u92 92),Z1521,Z1521⟩,⟨bk113.1.2.1.2.1,(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 41 2 (by decide))⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [14,31,59] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R Z1755 u36 36),(zp false [3,39,53] [] 0 0 (by decide)),(R Z1755 u36 36),(R Z1755 u36 36)⟩,(R u120 (zu 55 1 [54,53,51] (by decide)) 120),(zp true [7,41] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(R (zp true [13,21] [16] 1 0 (by decide)) u78 78),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R u87 Z969 87),(zp true [19,26,47] [] 0 0 (by decide)),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u100 Z1887 100),(R (zp false [5,15,30] [] 0 0 (by decide)) u16 16),(R u100 Z1887 100),(R u100 Z1887 100)⟩,(R u90 (zu 57 1 [56,59,25] (by decide)) 90)⟩,⟨⟨bk65.2.2.1.1.2.2,(zp true [28,59] [32] 0 1 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1108,(zp true [28,59,62] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(R (zl 62 1 [63,60,54,46,30] (by decide)) u128 128)⟩,⟨⟨Z401,(zp true [7,31,41] [] 0 0 (by decide)),Z401,Z401⟩,⟨Z1383,(zp false [9,53] [40] 1 0 (by decide)),Z1383,Z1383⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [18,23,51] [] 0 0 (by decide)) u88 88),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(zb 18 3 (by decide))⟩,⟨⟨(R Z665 u78 78),(R (zp true [13,21,59] [] 0 0 (by decide)) u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1601,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),Z1601,Z1601⟩,(R u120 (R u100 (zu 51 1 [50,55,35] (by decide)) 100) 120),(zb 48 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zp true [14,28] [32] 0 1 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z998,(zp true [21,26,31] [] 0 0 (by decide)),Z998,Z998⟩,⟨(R u38 Z1969 38),(zp false [5,20,24] [] 0 0 (by decide)),(R u38 Z1969 38),(R u38 Z1969 38)⟩,bk107.2.2.2.1.2.2⟩,⟨⟨(R Z294 u78 78),(zp true [41,59] [16] 1 0 (by decide)),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u87 Z1185 87),(zp true [41,47,59] [] 0 0 (by decide)),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨bk43.2.1.2.1.2.2,(R (R (zp false [15,20,23] [] 0 0 (by decide)) u16 16) u88 88),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(m.conC 4 (by decide))⟩,⟨⟨(R Z483 u26 26),(zp true [11,14,59] [] 0 0 (by decide)),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1421,(zp false [17,51] [40] 1 0 (by decide)),Z1421,Z1421⟩,⟨bk49.1.2.1.1.2.1,(R (zp false [20,23,54] [] 0 0 (by decide)) u88 88),bk49.1.2.1.1.2.1,bk49.1.2.1.1.2.1⟩,(zb 24 3 (by decide))⟩,⟨⟨Z764,(R (zp true [13,31,62] [] 0 0 (by decide)) u78 78),Z764,Z764⟩,⟨Z1617,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),Z1617,Z1617⟩,bk113.2.2.1.2.2.1,(zb 57 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zp true [21,26] [16] 1 0 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R (R Z1036 u88 88) u92 92),(zp true [21,41,47] [] 0 0 (by decide)),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z2049,(R (zp false [5,23,53] [] 0 0 (by decide)) u88 88),Z2049,Z2049⟩,(R (R (zl 59 1 [58,57,63,51,27] (by decide)) u92 92) u128 128)⟩,⟨⟨(R u87 Z336 87),(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1215,(zp false [3,53] [40] 1 0 (by decide)),Z1215,Z1215⟩,⟨bk45.1.2.2.2.1,(R (zp false [17,18,23] [] 0 0 (by decide)) u88 88),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(zb 7 3 (by decide))⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [11,26,59] [] 0 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1473,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),Z1473,Z1473⟩,⟨bk49.1.2.2.2.2.2,(R (R (zp false [23,29,39] [] 0 0 (by decide)) u88 88) u94 94),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(m.conC 11 (by decide))⟩,⟨⟨(R Z824 u78 78),(zp true [14,21,59] [] 0 0 (by decide)),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R (R (R (R Z1673 u88 88) u92 92) u94 94) u128 128),(zp false [3,24,39] [] 0 0 (by decide)),(R (R (R (R Z1673 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1673 u88 88) u92 92) u94 94) u128 128)⟩,(R u120 (zu 54 1 [55,52,62] (by decide)) 120),(zb 63 5 (by decide))⟩⟩,⟨⟨⟨(R u100 Z177 100),(zp true [26,38] [32] 0 1 (by decide)),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R u87 Z1082 87),(zp true [26,41,59] [] 0 0 (by decide)),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [5,39,51] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,bk109.2.2.1.2.2.1⟩,⟨⟨(R Z374 u16 16),(zp true [7,19,47] [] 0 0 (by decide)),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u90 Z1286 90),(zp false [6,20] [40] 1 0 (by decide)),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2329,(R (zp false [17,23,53] [] 0 0 (by decide)) u88 88),Z2329,Z2329⟩,(zb 13 5 (by decide))⟩,⟨⟨Z613,(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),Z613,Z613⟩,⟨(R Z1540 u26 26),(zp false [24,51] [40] 1 0 (by decide)),(R Z1540 u26 26),(R Z1540 u26 26)⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 42 3 (by decide))⟩,⟨⟨Z906,(zp true [14,41,59] [] 0 0 (by decide)),Z906,Z906⟩,⟨(R u107 (R u100 Z1818 100) 107),(R (zp false [5,6,23] [] 0 0 (by decide)) u88 88),(R u107 (R u100 Z1818 100) 107),(R u107 (R u100 Z1818 100) 107)⟩,(R (R u120 (R (zl 55 1 [54,53,51,63,23] (by decide)) u88 88) 120) u128 128),(R (zp true [11,13] [32] 0 1 (by decide)) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
