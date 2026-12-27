import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s37925 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522869) (lf 57349) (lf 57349)) (node (lf 101166412497032) (lf 8486529178191163850776) (lf 101166412497032) (lf 101166412497032)) (node (lf 5302181903) (lf 9298276011418640646208) (lf 5302181903) (lf 5302181903)) (node (lf 69826572574823) (lf 882780300735184904) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 11342651529) (lf 3391859) (lf 11342651529) (lf 11342651529)) (node (lf 11363716799950966136882) (lf 9150422815860589019164) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 6510256153) (lf 693629112828510216) (lf 6510256153) (lf 6510256153)) (node (lf 2007157) (lf 999877189581914126) (lf 2007157) (lf 2007157))) (node (node (lf 12416393353) (lf 1116999921246863400) (lf 12416393353) (lf 12416393353)) (node (lf 33539064438813) (lf 8855446048566051340318) (lf 33539064438813) (lf 33539064438813)) (node (lf 122610245099679) (lf 1071955127940530202) (lf 122610245099679) (lf 122610245099679)) (node (lf 141304224768221) (lf 8781532974780047196196) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 1297089471254331416) (lf 1080981571400237142) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 8657575997) (lf 9150539918246993887276) (lf 8657575997) (lf 8657575997)) (node (lf 131407143526567) (lf 999920075568562268) (lf 131407143526567) (lf 131407143526567)) (node (lf 141304359002361) (lf 9445732872617296904260) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1335443) (lf 3293509) (lf 1335443) (lf 1335443)) (node (lf 7315234853) (lf 8264852999531353325596) (lf 7315234853) (lf 7315234853)) (node (lf 1695945) (lf 1035953272043389028) (lf 1695945) (lf 1695945)) (node (lf 132507192058031) (lf 8707863076682223829000) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11745353871) (lf 3359103) (lf 11745353871) (lf 11745353871)) (node (lf 1564851) (lf 1144024266984898588) (lf 1564851) (lf 1564851)) (node (lf 14832853147) (lf 990890333439754248) (lf 14832853147) (lf 14832853147)) (node (lf 16980549845) (lf 8707601877799440515098) (lf 16980549845) (lf 16980549845))) (node (node (lf 981886983818403986) (lf 109964250431534) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 106115557187741) (lf 9150449844055423057960) (lf 106115557187741) (lf 106115557187741)) (node (lf 8657838173) (lf 90167940284452) (lf 8657838173) (lf 8657838173)) (node (lf 9445872513900345131196) (lf 1062939679261524004) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 88253503491431971867082756) (lf 1135033563021803622) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1859779) (lf 7084387489496965791790) (lf 1859779) (lf 1859779)) (node (lf 66527500738601) (lf 130853897093224) (lf 66527500738601) (lf 66527500738601)) (node (lf 141303419248833) (lf 1062958370959196230) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 13221798021) (lf 3178845) (lf 13221798021) (lf 13221798021)) (node (lf 11142328850567594819598) (lf 9371702679952213475356) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1744981) (lf 9298185950421209350228) (lf 1744981) (lf 1744981)) (node (lf 7584211053) (lf 7231862345302922264590) (lf 7584211053) (lf 7584211053))) (node (node (lf 14295474323) (lf 1116999920173121560) (lf 14295474323) (lf 14295474323)) (node (lf 4362543129) (lf 9371972895929856196636) (lf 4362543129) (lf 4362543129)) (node (lf 123709890978005) (lf 846775145766289422) (lf 123709890978005) (lf 123709890978005)) (node (lf 8658034793) (lf 9445615755937240875034) (lf 8658034793) (lf 8658034793))) (node (node (lf 14832607389) (lf 1035935129162006586) (lf 14832607389) (lf 14832607389)) (node (lf 139100905971869) (lf 8855446054063609479208) (lf 139100905971869) (lf 139100905971869)) (node (lf 1876069) (lf 891820483057057843) (lf 1876069) (lf 1876069)) (node (lf 140204578824383) (lf 8707755018878469062716) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 125906229436549) (lf 7822176175558769311768) (lf 125906229436549) (lf 125906229436549)) (node (lf 12027664488512300269574) (lf 8264979113515059462196) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16846282987) (lf 8781289765007005958152) (lf 16846282987) (lf 16846282987)) (node (lf 3178765) (lf 1062971565098729566) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13356032135) (lf 3359079) (lf 13356032135) (lf 13356032135)) (node (lf 7583670313) (lf 7895990175650529263644) (lf 7583670313) (lf 7583670313)) (node (lf 52232641470535) (lf 9298240000213807661152) (lf 52232641470535) (lf 52232641470535)) (node (lf 2023669) (lf 8191237152325639897102) (lf 2023669) (lf 2023669))) (node (node (lf 5838675991) (lf 109964250300446) (lf 5838675991) (lf 5838675991)) (node (lf 11585104751532957909018) (lf 8264916051025648255006) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 69825498701911) (lf 1112518859862933518) (lf 69825498701911) (lf 69825498701911)) (node (lf 17114816731) (lf 1062934181703385114) (lf 17114816731) (lf 17114816731))) (node (node (lf 855771350710796430) (lf 123158725681248) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8523341855) (lf 7084360466799689891884) (lf 8523341855) (lf 8523341855)) (node (lf 125909316706469) (lf 1153029265336860723) (lf 125909316706469) (lf 125909316706469)) (node (lf 70927023743041) (lf 9445795918614033694780) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 11745419399) (lf 9371810764144247308312) (lf 11745419399) (lf 11745419399)) (node (lf 110514207752328) (lf 1144024269400817728) (lf 110514207752328) (lf 110514207752328)) (node (lf 132507057873069) (lf 8191093033839028895752) (lf 132507057873069) (lf 132507057873069)) (lf 3178785)))) (node (node (node (node (lf 155655) (lf 3473719) (lf 155655) (lf 155655)) (node (lf 12550774947) (lf 9150620972045170425880) (lf 12550774947) (lf 12550774947)) (node (lf 1695943) (lf 1144030867007455316) (lf 1695943) (lf 1695943)) (node (lf 61030076833839) (lf 8117459179931387346952) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 7379454317793297612932) (lf 3252619) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12416622757) (lf 8265006121918684200988) (lf 12416622757) (lf 12416622757)) (node (lf 1549291054145634328) (lf 806234502379896840) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 8121131061) (lf 1062927584633618446) (lf 8121131061) (lf 8121131061))) (node (node (lf 10404368998033204142098) (lf 878300894926897196) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 35738221977629) (lf 8264916056523206393896) (lf 35738221977629) (lf 35738221977629)) (node (lf 8265145767599913156766) (lf 882803944261713956) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 139105067049149) (lf 891802893152731172) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1335331) (lf 1035951072684589152) (lf 1335331) (lf 1335331)) (node (lf 141300197728441) (lf 8855446056262632734764) (lf 141300197728441) (lf 141300197728441)) (node (lf 1108016365720846502) (lf 1062970470351863900) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 141304358969585) (lf 8781713136357328388164) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 1089541) (lf 3227975) (lf 1089541) (lf 1089541)) (node (lf 4094009381) (lf 6346436651858344083484) (lf 4094009381) (lf 4094009381)) (node (lf 16175079625) (lf 1080990367828803686) (lf 16175079625) (lf 16175079625)) (node (lf 131407411994799) (lf 1071931485487693832) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1163400) (lf 3473791) (lf 1163400) (lf 1163400)) (node (lf 1564823) (lf 9298113862040845713436) (lf 1564823) (lf 1564823)) (node (lf 14698569883) (lf 1112511162878771208) (lf 14698569883) (lf 14698569883)) (node (lf 16443416757) (lf 8117414153830718210074) (lf 16443416757) (lf 16443416757))) (node (node (lf 4093878299) (lf 1135014320159031342) (lf 4093878299) (lf 4093878299)) (node (lf 139100906021045) (lf 1026930677478359080) (lf 139100906021045) (lf 139100906021045)) (node (lf 15101321437) (lf 882808893070671932) (lf 15101321437) (lf 15101321437)) (node (lf 9445872510601273245884) (lf 9445795905419894161444) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 95119098552483) (lf 1144046259834699888) (lf 95119098552483) (lf 95119098552483)) (node (lf 1459221259480481796) (lf 9298023799943902789678) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13282196226605860044840) (lf 1112519965682810988) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 9482770504547611443392) (lf 9445795924111591833670) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 2617319431) (lf 3293533) (lf 2617319431) (lf 2617319431)) (node (lf 16040583343) (lf 7084324429206577840156) (lf 16040583343) (lf 16040583343)) (node (lf 7852499029) (lf 9150593984532266614870) (lf 7852499029) (lf 7852499029)) (node (lf 70926084186217) (lf 738668411193950222) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 14295474329) (lf 878300893853155356) (lf 14295474329) (lf 14295474329)) (node (lf 12953526453) (lf 9298239962830412316700) (lf 12953526453) (lf 12953526453)) (node (lf 121510733455517) (lf 1112496869630050318) (lf 121510733455517) (lf 121510733455517)) (node (lf 1153058410315284664) (lf 8707755000186771390490) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 2080595983) (lf 109964250579008) (lf 2080595983) (lf 2080595983)) (node (lf 9298023808194401697948) (lf 8486529186987256873000) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 59930430971973) (lf 999906881429028932) (lf 59930430971973) (lf 59930430971973)) (node (lf 9445881521099733975230) (lf 990895279094595644) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8412526037914533249156) (lf 8486258962213521129496) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127008023060679) (lf 8855446060660679245876) (lf 127008023060679) (lf 127008023060679)) (node (lf 1941613) (lf 7231817306008113594376) (lf 1941613) (lf 1941613)) (node (lf 3293453) (lf 9445795937305731367006) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1188972292462395396) (lf 3178861) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1369155862459154472) (lf 8855220867485170778140) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 1108007568553951430) (lf 9372081019704308629600) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2007219) (lf 9445615749340171108366) (lf 2007219) (lf 2007219))) (node (node (lf 10268893319) (lf 774711499381112872) (lf 10268893319) (lf 10268893319)) (node (lf 138001394393243) (lf 8264925058224903012382) (lf 138001394393243) (lf 138001394393243)) (node (lf 105785658228184424664186958) (lf 1153057303823384590) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 9372081034554964132026) (lf 9445804907121590779930) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 999903581552427150) (lf 136352865214584) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 17114341567) (lf 9297996777246626889772) (lf 17114341567) (lf 17114341567)) (node (lf 134705543946405) (lf 990900775847247923) (lf 134705543946405) (lf 134705543946405)) (node (lf 70926889590849) (lf 891820485338775620) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 1384489) (lf 1080973871933161496) (lf 1384489) (lf 1384489)) (node (lf 876635) (lf 8486466149786613104704) (lf 876635) (lf 876635)) (node (lf 139104396091621) (lf 9445471630853560107016) (lf 139104396091621) (lf 139104396091621)) (lf 3227941)))) (node (node (node (node (lf 548883) (lf 3277117) (lf 548883) (lf 548883)) (node (lf 102266259734690) (lf 9372062965723380514840) (lf 102266259734690) (lf 102266259734690)) (node (lf 14966972615) (lf 1117010368754810966) (lf 14966972615) (lf 14966972615)) (node (lf 110621361578709332567834702) (lf 8781541966586139164680) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 147337511141380) (lf 3449251) (lf 147337511141380) (lf 147337511141380)) (node (lf 16443154597) (lf 9371810766343270563868) (lf 16443154597) (lf 16443154597)) (node (lf 6376104027) (lf 846751504722788360) (lf 6376104027) (lf 6376104027)) (node (lf 7852564565) (lf 9445795893325266255886) (lf 7852564565) (lf 7852564565))) (node (node (lf 120407194837147) (lf 1008913530458210348) (lf 120407194837147) (lf 120407194837147)) (node (lf 33538661785629) (lf 900815594260381736) (lf 33538661785629) (lf 33538661785629)) (node (lf 9371950412022486253726) (lf 990882084149420068) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304224653533) (lf 990882084955062308) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1368227) (lf 1144037463741677664) (lf 1368227) (lf 1368227)) (node (lf 140750441922748) (lf 8486529189186280128556) (lf 140750441922748) (lf 140750441922748)) (node (lf 62129454243941) (lf 1153057309057876060) (lf 62129454243941) (lf 62129454243941)) (node (lf 141304358772929) (lf 990900776652734534) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 303109) (lf 3162443) (lf 303109) (lf 303109)) (node (lf 15906218149) (lf 7822176177757792567324) (lf 15906218149) (lf 15906218149)) (node (lf 131956429406408) (lf 1144046260170244208) (lf 131956429406408) (lf 131956429406408)) (node (lf 9372026984762366017710) (lf 9445804897225986129928) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1269907) (lf 878288798956634136) (lf 1269907) (lf 1269907)) (node (lf 2023575) (lf 8412724189696705167388) (lf 2023575) (lf 2023575)) (node (lf 68725987057749) (lf 1112518859460280328) (lf 68725987057749) (lf 68725987057749)) (node (lf 974951) (lf 8781496940485470027802) (lf 974951) (lf 974951))) (node (node (lf 51131384569883) (lf 109964250480692) (lf 51131384569883) (lf 51131384569883)) (node (lf 106115557138605) (lf 1135017068535447592) (lf 106115557138605) (lf 106115557138605)) (node (lf 140752589668572) (lf 999902483382517820) (lf 140752589668572) (lf 140752589668572)) (node (lf 115457138711704186634747966) (lf 8191237177614407335996) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 125906229436579) (lf 5829873772398985314328) (lf 125906229436579) (lf 125906229436579)) (node (lf 125907571875973) (lf 1080973873409556526) (lf 125907571875973) (lf 125907571875973)) (node (lf 8255283307) (lf 6051171642093026263048) (lf 8255283307) (lf 8255283307)) (node (lf 3547567) (lf 8781650099156684619868) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9597689991) (lf 3244383) (lf 9597689991) (lf 9597689991)) (node (lf 1071961176664227982) (lf 8412490002516081475612) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134705007206597) (lf 9372026971011221946454) (lf 134705007206597) (lf 134705007206597)) (node (lf 13577380161132323242088) (lf 7231970431693979353102) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 14295670941) (lf 1008913529384468508) (lf 14295670941) (lf 14295670941)) (node (lf 12953526441) (lf 9372080982320913285148) (lf 12953526441) (lf 12953526441)) (node (lf 139103322218653) (lf 990890333842407438) (lf 139103322218653) (lf 139103322218653)) (node (lf 8523849851) (lf 990876587396923418) (lf 8523849851) (lf 8523849851))) (node (node (lf 52228882915351) (lf 1026927930309902400) (lf 52228882915351) (lf 52228882915351)) (node (lf 4362592315) (lf 9150620980841263448104) (lf 4362592315) (lf 4362592315)) (node (lf 59930162274341) (lf 107760126328900) (lf 59930162274341) (lf 59930162274341)) (node (lf 70927023841401) (lf 999902478349353020) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 6912548903) (lf 8264916047727113371672) (lf 6912548903) (lf 6912548903)) (node (lf 7896134315035445444742) (lf 8855446063959214129210) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 68726792429613) (lf 693629116385280008) (lf 68726792429613) (lf 68726792429613)) (node (lf 3244303) (lf 9445804952201567518828) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11342520455) (lf 3342701) (lf 11342520455) (lf 11342520455)) (node (lf 434227) (lf 6862999529118679597084) (lf 434227) (lf 434227)) (node (lf 9076798001593970114710) (lf 9150666050922397696102) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023603) (lf 8707754993589701623822) (lf 2023603) (lf 2023603))) (node (node (lf 10671546503) (lf 878307491728326696) (lf 10671546503) (lf 10671546503)) (node (lf 1548349) (lf 8855301933377975222302) (lf 1548349) (lf 1548349)) (node (lf 123710025195735) (lf 846775146571595802) (lf 123710025195735) (lf 123710025195735)) (node (lf 70926889492573) (lf 846766896878944292) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 4362330137) (lf 1008922877850550356) (lf 4362330137) (lf 4362330137)) (node (lf 12819226783) (lf 9150449846254446313516) (lf 12819226783) (lf 12819226783)) (node (lf 1099004218327990436) (lf 108863664488518) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 70926621089889) (lf 8191345268403510935620) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 7046897705) (lf 8265096191712208519192) (lf 7046897705) (lf 7046897705)) (node (lf 1925327) (lf 9150593972437638709312) (lf 1925327) (lf 1925327)) (node (lf 1135039063399416036) (lf 8191201120230085984264) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3211569)))) (node (node (node (node (lf 1597573) (lf 3178821) (lf 1597573) (lf 1597573)) (node (lf 128655344124066) (lf 6420178592157042720796) (lf 128655344124066) (lf 128655344124066)) (node (lf 14966972559) (lf 1080987069293920352) (lf 14966972559) (lf 14966972559)) (node (lf 110621361574202983892762670) (lf 8707854069482969071624) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1216014783430647814) (lf 3375485) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1564857) (lf 1035937875927810076) (lf 1564857) (lf 1564857)) (node (lf 6376087579) (lf 882780301741817864) (lf 6376087579) (lf 6376087579)) (node (lf 16712114405) (lf 7305649328194964455450) (lf 16712114405) (lf 16712114405))) (node (node (lf 120409073868947) (lf 1116999921515298860) (lf 120409073868947) (lf 120409073868947)) (node (lf 95509714830349899919622172) (lf 900825489865179176) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 6510338141) (lf 999889283538378788) (lf 6510338141) (lf 6510338141)) (node (lf 139104664527037) (lf 999889284209819684) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 29140078370853) (lf 1135032463510175844) (lf 29140078370853) (lf 29140078370853)) (node (lf 581699) (lf 9298239971626505338924) (lf 581699) (lf 581699)) (node (lf 62129454243881) (lf 1071978769118249054) (lf 62129454243881) (lf 62129454243881)) (node (lf 141304224686273) (lf 999907975907491910) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 11074084997) (lf 3293515) (lf 11074084997) (lf 11074084997)) (node (lf 1433647) (lf 8486258964412544385052) (lf 1433647) (lf 1433647)) (node (lf 14698602707) (lf 8265105231896812109908) (lf 14698602707) (lf 14698602707)) (node (lf 9372022478413690945710) (lf 8117261024846317568014) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10537345171) (lf 963877532842246168) (lf 10537345171) (lf 10537345171)) (node (lf 3825639465) (lf 9371954881531346681884) (lf 3825639465) (lf 3825639465)) (node (lf 12839366271999406669852) (lf 1112519958971924488) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2023655) (lf 8191237158922709663770) (lf 2023655) (lf 2023655))) (node (node (lf 6241624093) (lf 1080971125033140276) (lf 6241624093) (lf 6241624093)) (node (lf 139101174472877) (lf 9298113868637915480104) (lf 139101174472877) (lf 139101174472877)) (node (lf 15369789603) (lf 1112518862949941308) (lf 15369789603) (lf 15369789603)) (node (lf 141304358887647) (lf 9445615774628938547260) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 125906229469349) (lf 900806797093486616) (lf 125906229469349) (lf 125906229469349)) (node (lf 8412670170696942895236) (lf 9150593962542034059310) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906726115) (lf 8117206978352254140424) (lf 15906726115) (lf 15906726115)) (node (lf 3227913) (lf 1153042459476688988) (lf 3227913) (lf 3227913)))) (node (node (node (lf 10134610055) (lf 3375461) (lf 10134610055) (lf 10134610055)) (node (lf 4362461225) (lf 9371720694350722990108) (lf 4362461225) (lf 4362461225)) (node (lf 1098999269653364932) (lf 9150621011627589025888) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17248952557) (lf 8707709957593427836942) (lf 17248952557) (lf 17248952557))) (node (node (lf 954862087250788484) (lf 1116999920441557020) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 16711622825) (lf 8264898036627138740254) (lf 16711622825) (lf 16711622825)) (node (lf 1135030266232520860) (lf 1112511163281424398) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16980599019) (lf 999883786651680794) (lf 16980599019) (lf 16980599019))) (node (node (lf 122606218076303) (lf 1135014321366990912) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228341807) (lf 9372062974519473537064) (lf 4228341807) (lf 4228341807)) (node (lf 107598678058756990325784612) (lf 1062957272185798724) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 70927023808625) (lf 1062952873401057340) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 11342766215) (lf 900825488791437336) (lf 11342766215) (lf 11342766215)) (node (lf 13490512069) (lf 1035937878343729216) (lf 13490512069) (lf 13490512069)) (node (lf 13429788191944845590572) (lf 6936714436824497684488) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3162395))) (node (node (node (lf 11342520453) (lf 3342703) (lf 11342520453) (lf 11342520453)) (node (lf 1466531) (lf 7822257242551085383708) (lf 1466531) (lf 1466531)) (node (lf 8120967255) (lf 9372081028500401651824) (lf 8120967255) (lf 8120967255)) (node (lf 1859795) (lf 990869990327156750) (lf 1859795) (lf 1859795))) (node (node (lf 1253401) (lf 1026927928699289640) (lf 1253401) (lf 1253401)) (node (lf 68723839311931) (lf 1117002669354844190) (lf 68723839311931) (lf 68723839311931)) (node (lf 123710025162911) (lf 1062934181702950938) (lf 123710025162911) (lf 123710025162911)) (node (lf 68726792364093) (lf 8117450188125295378468) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6509797401) (lf 1117009268907638868) (lf 6509797401) (lf 6509797401)) (node (lf 1581121) (lf 1035937877001551916) (lf 1581121) (lf 1581121)) (node (lf 61029942616135) (lf 1071965574978715718) (lf 61029942616135) (lf 61029942616135)) (node (lf 116061638510497148659695712) (lf 9445723865418042146884) (lf 116061638510497148659695712) (lf 116061638510497148659695712))) (node (node (lf 828755251310133384) (lf 8855446045267516456984) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 128657491869890) (lf 8855473088855513284672) (lf 128657491869890) (lf 128657491869890)) (node (lf 1135039063399366828) (lf 9445579717244617195528) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3326257))))) (node (node (node (node (node (lf 155653) (lf 3359031) (lf 155653) (lf 155653)) (node (lf 11745468579) (lf 8855464059666025971736) (lf 11745468579) (lf 11745468579)) (node (lf 7449862223) (lf 9372062987713613070400) (lf 7449862223) (lf 7449862223)) (node (lf 62129856897071) (lf 8707745983091911983112) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 13490135177) (lf 3424627) (lf 13490135177) (lf 13490135177)) (node (lf 11363716797751741530148) (lf 9297996768450533867548) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 8120868889) (lf 806229004821676040) (lf 8120868889) (lf 8120868889)) (node (lf 8389599349) (lf 8707863079980758712334) (lf 8389599349) (lf 8389599349))) (node (node (lf 101165338640520) (lf 1135014319756378152) (lf 101165338640520) (lf 101165338640520)) (node (lf 68723570860077) (lf 7084324435803647606824) (lf 68723570860077) (lf 68723570860077)) (node (lf 140202699612319) (lf 1112519960179884058) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304224768189) (lf 9445615761434799013924) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 1297089473536049180) (lf 1117010368419266646) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 532537) (lf 8265105209906579554348) (lf 532537) (lf 532537)) (node (lf 127008828350631) (lf 1112511168515915868) (lf 127008828350631) (lf 127008828350631)) (node (lf 141304359002353) (lf 1062957271447568452) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1597587) (lf 3342661) (lf 1597587) (lf 1597587)) (node (lf 499757) (lf 8412426952121298173980) (lf 499757) (lf 499757)) (node (lf 16175079631) (lf 1080989268317175908) (lf 16175079631) (lf 16175079631)) (node (lf 140203907735759) (lf 8781650052977196253192) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 13892837519) (lf 3383707) (lf 13892837519) (lf 13892837519)) (node (lf 1466535) (lf 8265096193911231774748) (lf 1466535) (lf 1466535)) (node (lf 14967070931) (lf 990866692798906376) (lf 14967070931) (lf 14967070931)) (node (lf 16980549813) (lf 9445471640749164757018) (lf 16980549813) (lf 16980549813))) (node (node (lf 981886983952621714) (lf 1035935128356700206) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 139101174472891) (lf 9371810772940340330536) (lf 139101174472891) (lf 139101174472891)) (node (lf 794717) (lf 135800692736036) (lf 794717) (lf 794717)) (node (lf 9445872513900345000124) (lf 1071946878650482724) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 88255274414894044227608610) (lf 1144040762276560998) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1613893) (lf 900825490267832366) (lf 1613893) (lf 1613893)) (node (lf 66528037642281) (lf 140749501890664) (lf 66528037642281) (lf 66528037642281)) (node (lf 9482770506747171700960) (lf 1071965570348154950) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 1105927) (lf 3195229) (lf 1105927) (lf 1105927)) (node (lf 11745419407) (lf 6420241642551826022428) (lf 11745419407) (lf 11745419407)) (node (lf 6241820755) (lf 8855473099850629562452) (lf 6241820755) (lf 6241820755)) (node (lf 70926084202601) (lf 7305649321597894688782) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 14295670931) (lf 1135014318682636312) (lf 14295670931) (lf 14295670931)) (node (lf 8120705081) (lf 8855473069064303984668) (lf 8120705081) (lf 8120705081)) (node (lf 139103322218715) (lf 882783596854009870) (lf 139103322218715) (lf 139103322218715)) (node (lf 113643749955258445950943288) (lf 8117459189826991996954) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 120958896808090) (lf 1080971125435793466) (lf 120958896808090) (lf 120958896808090)) (node (lf 139100905906333) (lf 9150593959243499175976) (lf 139100905906333) (lf 139100905906333)) (node (lf 59930430972003) (lf 891820490371940420) (lf 59930430972003) (lf 59930430972003)) (node (lf 140203773386943) (lf 8781541995173441486908) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 6641602578041397330052) (lf 7895963151853741735960) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12027736546106338197510) (lf 9297996781644673400884) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1958123) (lf 9445372551661757775880) (lf 1958123) (lf 1958123)) (node (lf 3195149) (lf 1071978764487688286) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1122313) (lf 3408231) (lf 1122313) (lf 1122313)) (node (lf 7583834157) (lf 8264925057125391384604) (lf 7583834157) (lf 7583834157)) (node (lf 122609976631495) (lf 9372026976508780085344) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056437) (lf 882783599270068238) (lf 2056437) (lf 2056437))) (node (node (lf 5838725143) (lf 1008913529518686238) (lf 5838725143) (lf 5838725143)) (node (lf 12819341499) (lf 8855211861385427648542) (lf 12819341499) (lf 12819341499)) (node (lf 53332690001951) (lf 1071955127135223822) (lf 53332690001951) (lf 53332690001951)) (node (lf 17114816699) (lf 1071941381092343834) (lf 17114816699) (lf 17114816699))) (node (node (lf 999886538786652302) (lf 125357748936804) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953575611) (lf 8264952087519248678956) (lf 12953575611) (lf 12953575611)) (node (lf 134706081079493) (lf 1153029268759904324) (lf 134706081079493) (lf 134706081079493)) (node (lf 70927023611969) (lf 9445804925813288452156) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 15503581351) (lf 954873082366558232) (lf 15503581351) (lf 15503581351)) (node (lf 647235) (lf 8265096213702441074752) (lf 647235) (lf 647235)) (node (lf 139104127639781) (lf 738665112659066888) (lf 139104127639781) (lf 139104127639781)) (lf 3211553)))) (node (node (node (node (lf 286727) (lf 3522871) (lf 286727) (lf 286727)) (node (lf 15772115117) (lf 9150666008041444212760) (lf 15772115117) (lf 15772115117)) (node (lf 1827023) (lf 1008923977697722454) (lf 1827023) (lf 1827023)) (node (lf 69826438324271) (lf 8191246156226359771144) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 17985404932) (lf 3375481) (lf 17985404932) (lf 17985404932)) (node (lf 12685058213) (lf 8855301932278463594524) (lf 12685058213) (lf 12685058213)) (node (lf 1549304248956272664) (lf 1112479277041090568) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 8389566565) (lf 1071934784022577166) (lf 8389566565) (lf 8389566565))) (node (node (lf 10404369013426501156891) (lf 878304193461829676) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 68723839311925) (lf 8412490009113151242280) (lf 68723839311925) (lf 68723839311925)) (node (lf 9371954918371161194654) (lf 1112496871106445348) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304224719085) (lf 8707755005684329529380) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 11208532131) (lf 1080987068958376032) (lf 11208532131) (lf 11208532131)) (node (lf 106115624304824) (lf 9150593961442522431532) (lf 106115624304824) (lf 106115624304824)) (node (lf 1108012517094375590) (lf 1112518865097424988) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 141304358969569) (lf 9445795923012080205892) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 73733) (lf 3260743) (lf 73733) (lf 73733)) (node (lf 7315234853) (lf 6420223628153316507676) (lf 7315234853) (lf 7315234853)) (node (lf 1843401) (lf 1117019164847833190) (lf 1843401) (lf 1843401)) (node (lf 140203773485231) (lf 1152996279988322312) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1204243) (lf 3539327) (lf 1204243) (lf 1204243)) (node (lf 2023615) (lf 8265105201110486532124) (lf 2023615) (lf 2023615)) (node (lf 16846119067) (lf 98415418343432) (lf 16846119067) (lf 16846119067)) (node (lf 9298276040562678857908) (lf 8191201130125690634266) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 6241361947) (lf 1144021519413788718) (lf 6241361947) (lf 6241361947)) (node (lf 103916399599773) (lf 1035937876733116456) (lf 103916399599773) (lf 103916399599773)) (node (lf 141302345490653) (lf 891816092325429308) (lf 141302345490653) (lf 141302345490653)) (node (lf 2089087) (lf 9445804912619148918820) (lf 2089087) (lf 2089087))) (node (node (lf 99517145063587) (lf 1135043458626453624) (lf 99517145063587) (lf 99517145063587)) (node (lf 11953940565910645915652) (lf 1008916279371497518) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1925227) (lf 1153051258992459884) (lf 1925227) (lf 1925227)) (node (lf 9482761497348356702400) (lf 9445804931310846591046) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 4764803079) (lf 3342685) (lf 4764803079) (lf 4764803079)) (node (lf 16040452239) (lf 900814493943431196) (lf 16040452239) (lf 16040452239)) (node (lf 121510330785989) (lf 9371954913417183887446) (lf 121510330785989) (lf 121510330785989)) (node (lf 7584194665) (lf 8707601871202370748430) (lf 7584194665) (lf 7584194665))) (node (node (lf 12147957893) (lf 878307490923020316) (lf 12147957893) (lf 12147957893)) (node (lf 12416622761) (lf 9372026939125384740892) (lf 12416622761) (lf 12416622761)) (node (lf 139103053766813) (lf 891811142040076302) (lf 139103053766813) (lf 139103053766813)) (node (lf 136905708437688) (lf 8781541976481743814682) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 4228112411) (lf 954870336271843392) (lf 4228112411) (lf 4228112411)) (node (lf 9298010295745849426076) (lf 8855464068462118993960) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 59930430971941) (lf 1112511166905303108) (lf 59930430971941) (lf 59930430971941)) (node (lf 9445881518900173848766) (lf 8707854098070271393852) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 8412526040113556504708) (lf 8855193843688383250456) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127007083520135) (lf 9298167918430513791028) (lf 127007083520135) (lf 127007083520135)) (node (lf 68727060930661) (lf 7305604282303086018568) (lf 68727060930661) (lf 68727060930661)) (node (lf 3326221) (lf 9445804944504986124382) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1188972293469052934) (lf 3195245) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1369155863667130412) (lf 9150368772665060474908) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 1108007568553951382) (lf 8855473108646722584676) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056439) (lf 8117459183229922230286) (lf 2056439) (lf 2056439))) (node (node (lf 14429659287) (lf 878296496611885096) (lf 14429659287) (lf 14429659287)) (node (lf 12819325083) (lf 8855220868584682405918) (lf 12819325083) (lf 12819325083)) (node (lf 105784551419033653416149022) (lf 738675004706947098) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 2072701) (lf 7231970443788607258660) (lf 2072701) (lf 2072701))) (node (node (lf 2080612377) (lf 138551888470140) (lf 2080612377) (lf 2080612377)) (node (lf 12819325103) (lf 900825490133614636) (lf 12819325103) (lf 12819325103)) (node (lf 1099008066820260036) (lf 990900781685899334) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 70926889525345) (lf 8707755023276515573828) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 2751766537) (lf 1117002668952191000) (lf 2751766537) (lf 2751766537)) (node (lf 1486246157188972610) (lf 8855401031261475225664) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 132507057823917) (lf 7231970428395444469768) (lf 132507057823917) (lf 132507057823917)) (lf 3309861)))) (node (node (node (node (lf 1106053) (lf 3309885) (lf 1106053) (lf 1106053)) (node (lf 128654538801314) (lf 9372080980121890029592) (lf 128654538801314) (lf 128654538801314)) (node (lf 16040714439) (lf 1144031966519083094) (lf 16040714439) (lf 16040714439)) (node (lf 110620845065368920025317422) (lf 9445624753240890982408) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1171471) (lf 3473785) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424759972) (lf 954873082634993692) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6241869907) (lf 1112492471180820488) (lf 6241869907) (lf 6241869907)) (node (lf 7852564533) (lf 9445804900524521013262) (lf 7852564533) (lf 7852564533))) (node (node (lf 120409073885339) (lf 1026927928967725100) (lf 120409073885339) (lf 120409073885339)) (node (lf 68723570810925) (lf 8264925063722461151272) (lf 68723570810925) (lf 68723570810925)) (node (lf 1843297) (lf 990890335318802468) (lf 1843297) (lf 1843297)) (node (lf 141304224653501) (lf 8707854084876131860516) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 15235080355) (lf 1035953271707844708) (lf 15235080355) (lf 15235080355)) (node (lf 140750441922744) (lf 9150611975841031946284) (lf 140750441922744) (lf 140750441922744)) (node (lf 66527500755045) (lf 122057804021854) (lf 66527500755045) (lf 66527500755045)) (node (lf 141304224751857) (lf 8707854103567829532742) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 565253) (lf 3195211) (lf 565253) (lf 565253)) (node (lf 15906349229) (lf 7895963154052764991516) (lf 15906349229) (lf 15906349229)) (node (lf 5839167571) (lf 1135043458961997944) (lf 5839167571) (lf 5839167571)) (node (lf 8855513644349823500462) (lf 6936669404126758780942) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1728659) (lf 878307490654584856) (lf 1728659) (lf 1728659)) (node (lf 9076653869361316282518) (lf 8855446047466539712540) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 53332555767837) (lf 1071931485487259656) (lf 53332555767837) (lf 53332555767837)) (node (lf 974935) (lf 9445579727140221845530) (lf 974935) (lf 974935))) (node (node (lf 499741) (lf 1008913530995081268) (lf 499741) (lf 499741)) (node (lf 106115557138589) (lf 7896161319033439420456) (lf 106115557138589) (lf 106115557138589)) (node (lf 6913040483) (lf 1112511166368432188) (lf 6913040483) (lf 6913040483)) (node (lf 115457138711704186634616894) (lf 882808888037507132) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 99517413531813) (lf 7084252369413516525592) (lf 99517413531813) (lf 99517413531813)) (node (lf 1026937276696404162) (lf 1117002670428586030) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7449960547) (lf 6936615357632695353352) (lf 7449960547) (lf 7449960547)) (node (lf 3383707) (lf 9445732885811436437596) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10134560903) (lf 3277151) (lf 10134560903) (lf 10134560903)) (node (lf 3154485289) (lf 8855211860285916020764) (lf 3154485289) (lf 3154485289)) (node (lf 14832804037) (lf 8855464099248444571744) (lf 14832804037) (lf 14832804037)) (node (lf 141303419363565) (lf 8117414147233648443406) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 810733705035399300) (lf 1026927927893983260) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 12953526425) (lf 6346436652957855711262) (lf 12953526425) (lf 12953526425)) (node (lf 139103053717661) (lf 990869991333789710) (lf 139103053717661) (lf 139103053717661)) (node (lf 8389615675) (lf 8707854079378573721626) (lf 8389615675) (lf 8389615675))) (node (node (lf 52228882915343) (lf 1035935129564659776) (lf 52228882915343) (lf 52228882915343)) (node (lf 4362592303) (lf 9150666016837537234984) (lf 4362592303) (lf 4362592303)) (node (lf 107598678076773038304280644) (lf 135802840219716) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 70927023841393) (lf 8707863105269526151228) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 6912598055) (lf 9150359763266782461976) (lf 6912598055) (lf 6912598055)) (node (lf 8486430125394151096454) (lf 9298167921729048674362) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13429788193594314408036) (lf 8707556831907562078216) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3260687))) (node (node (node (lf 13490004103) (lf 3211631) (lf 13490004103) (lf 13490004103)) (node (lf 483379) (lf 7084360458003596869660) (lf 483379) (lf 483379)) (node (lf 6510272597) (lf 9372081023002843512934) (lf 6510272597) (lf 6510272597)) (node (lf 2056419) (lf 8781541969884674048014) (lf 2056419) (lf 2056419))) (node (node (lf 14429708439) (lf 109964250382376) (lf 14429708439) (lf 14429708439)) (node (lf 35738222026805) (lf 963880282023968798) (lf 35738222026805) (lf 35738222026805)) (node (lf 140202833862875) (lf 846761400327438362) (lf 140202833862875) (lf 140202833862875)) (node (lf 70926889492541) (lf 8707709969688055742500) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 6509813785) (lf 1026937276360065108) (lf 6509813785) (lf 6509813785)) (node (lf 17114325167) (lf 9298023798844391161900) (lf 17114325167) (lf 17114325167)) (node (lf 9003074083391570215076) (lf 135802974437446) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 70926621089857) (lf 990899677141106756) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 7046766601) (lf 9150539907251877609496) (lf 7046766601) (lf 7046766601)) (node (lf 1794243) (lf 9298167925027583557696) (lf 1794243) (lf 1794243)) (node (lf 1080994218402152620) (lf 846751503716155400) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3244337)))) (node (node (node (node (lf 1204359) (lf 3195205) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 7084261378811794538524) (lf 1417261) (lf 1417261)) (node (lf 16040714383) (lf 1117015866312949856) (lf 16040714383) (lf 16040714383)) (node (lf 132507192090855) (lf 8781641045777941495816) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1216014783430770703) (lf 3391869) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1515687) (lf 1080973872201596956) (lf 1515687) (lf 1515687)) (node (lf 14967087323) (lf 1112496869227397128) (lf 14967087323) (lf 14967087323)) (node (lf 16712114389) (lf 8117306067439661121562) (lf 16712114389) (lf 16712114389))) (node (node (lf 837756402579759250) (lf 1135014320024813612) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 95509714830349899516968988) (lf 7822284270745919422504) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 8657838175) (lf 999889285216452644) (lf 8657838175) (lf 8657838175)) (node (lf 139104664395965) (lf 8707863092075386617892) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 55528357437477) (lf 1144039662764933220) (lf 55528357437477) (lf 55528357437477)) (node (lf 1614019) (lf 9372026947921477763116) (lf 1614019) (lf 1614019)) (node (lf 66527500754985) (lf 1112519964743286878) (lf 66527500754985) (lf 66527500754985)) (node (lf 141304224555201) (lf 8707863110767084290118) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 13221568645) (lf 3342667) (lf 13221568645) (lf 13221568645)) (node (lf 7449468967) (lf 8855193845887406506012) (lf 7449468967) (lf 7449468967)) (node (lf 14430134419) (lf 9150548947436481200212) (lf 14430134419) (lf 14430134419)) (node (lf 1974385) (lf 693632414920163342) (lf 1974385) (lf 1974385))) (node (node (lf 12147957907) (lf 1008913529116033048) (lf 12147957907) (lf 12147957907)) (node (lf 3825639449) (lf 8855464061865049227292) (lf 3825639449) (lf 3825639449)) (node (lf 12839492374438441861148) (lf 1153019920025387016) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2023639) (lf 882790196339834906) (lf 2023639) (lf 2023639))) (node (node (lf 12684861595) (lf 1135014320561684532) (lf 12684861595) (lf 12684861595)) (node (lf 139101174472861) (lf 8265105207707556298792) (lf 139101174472861) (lf 139101174472861)) (node (lf 15772475619) (lf 1071960077420576828) (lf 15772475619) (lf 15772475619)) (node (lf 141304358887615) (lf 8117459208518689669180) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 125905424130181) (lf 7895918115857467949080) (lf 125905424130181) (lf 125905424130181)) (node (lf 1026937276495052932) (lf 9298167915131978907694) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16846266603) (lf 8190993954647226564616) (lf 16846266603) (lf 16846266603)) (node (lf 3260681) (lf 8781713149551467921500) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11208351879) (lf 3391845) (lf 11208351879) (lf 11208351879)) (node (lf 7583686697) (lf 6862972507520915324956) (lf 7583686697) (lf 7583686697)) (node (lf 1761367) (lf 9298194964217533874272) (lf 1761367) (lf 1761367)) (node (lf 140753663541484) (lf 9445579720543152078862) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 954862087519223940) (lf 1135014318951071772) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 16711622809) (lf 8855193846986918133790) (lf 16711622809) (lf 16711622809)) (node (lf 1135028616763703452) (lf 98415820996622) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 16980599003) (lf 8707863086577828479002) (lf 16980599003) (lf 16980599003))) (node (node (lf 122608365592731) (lf 1144021520621748288) (lf 122608365592731) (lf 122608365592731)) (node (lf 4228341791) (lf 9372080988917983051816) (lf 4228341791) (lf 4228341791)) (node (lf 107598678076773038304034852) (lf 1112518863486812228) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 70927023808609) (lf 1071960072790016060) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 15503532199) (lf 8265006119719660945432) (lf 15503532199) (lf 15503532199)) (node (lf 110514274869385) (lf 1080973874617516096) (lf 110514274869385) (lf 110514274869385)) (node (lf 13429788193594314358828) (lf 7231862342004387381256) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3195163))) (node (node (node (lf 13490004101) (lf 3457393) (lf 13490004101) (lf 13490004101)) (node (lf 1466515) (lf 8264979100320919928860) (lf 1466515) (lf 1466515)) (node (lf 6510272537) (lf 9372081032898448162936) (lf 6510272537) (lf 6510272537)) (node (lf 1859763) (lf 8707854072781503954958) (lf 1859763) (lf 1859763))) (node (node (lf 204809) (lf 1035935127954047016) (lf 204809) (lf 204809)) (node (lf 33539064504365) (lf 1144024267119116318) (lf 33539064504365) (lf 33539064504365)) (node (lf 140202833862863) (lf 1062947928685772826) (lf 140202833862863) (lf 140202833862863)) (node (lf 114852675792889672658419772) (lf 8191237164420267802660) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6510092317) (lf 1135023667417153620) (lf 6510092317) (lf 6510092317)) (node (lf 532543) (lf 1080973873275338796) (lf 532543) (lf 532543)) (node (lf 108203214782563847118798886) (lf 1112519963132674118) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 116061638510497148122693696) (lf 999906876395864132) (lf 116061638510497148122693696) (lf 116061638510497148122693696))) (node (node (lf 101166412513444) (lf 9150593950447406153752) (lf 101166412513444) (lf 101166412513444)) (node (lf 1695823) (lf 9150666030031676768320) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 7305793433487435923464) (lf 1957999) (lf 1957999)) (lf 3375413))))) (node (node (node (node (node (lf 286725) (lf 3408183) (lf 286725) (lf 286725)) (node (lf 12550791341) (lf 9150611964845915668504) (lf 12550791341) (lf 12550791341)) (node (lf 6375989263) (lf 9372081002112122585152) (lf 6375989263) (lf 6375989263)) (node (lf 69826572574767) (lf 8781532959386884407304) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 13490266249) (lf 3473779) (lf 13490266249) (lf 13490266249)) (node (lf 103916265447589) (lf 900825489059872796) (lf 103916265447589) (lf 103916265447589)) (node (lf 8120967193) (lf 693629117391912968) (lf 8120967193) (lf 8120967193)) (node (lf 8121131109) (lf 8781650056275731136526) (lf 8121131109) (lf 8121131109))) (node (node (lf 32437673631771) (lf 1144021519011135528) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723570860061) (lf 900814494748737576) (lf 68723570860061) (lf 68723570860061)) (node (lf 140202699579551) (lf 846766893926080548) (lf 140202699579551) (lf 140202699579551)) (node (lf 139105067180253) (lf 8117459195324550135844) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1297089473536049176) (lf 1135024766928781398) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 1056833) (lf 9371909854331165917228) (lf 1056833) (lf 1056833)) (node (lf 131407143297191) (lf 120958292394076) (lf 131407143297191) (lf 131407143297191)) (node (lf 141304359002337) (lf 1071964470836527172) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1597603) (lf 3162439) (lf 1597603) (lf 1597603)) (node (lf 7315365933) (lf 8855148809891132719132) (lf 7315365933) (lf 7315365933)) (node (lf 1843407) (lf 1117018065336205412) (lf 1843407) (lf 1843407)) (node (lf 140203907735727) (lf 9445732839631948070920) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 927837191354310790) (lf 3408255) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1466519) (lf 8412670146501176623132) (lf 1466519) (lf 1466519)) (node (lf 16846151899) (lf 1112510063367127048) (lf 16846151899) (lf 16846151899)) (node (lf 16443547861) (lf 7231970438291049119770) (lf 16443547861) (lf 16443547861))) (node (node (lf 1286173) (lf 1080971124630487086) (lf 1286173) (lf 1286173)) (node (lf 103916399665325) (lf 963880282695057448) (lf 103916399665325) (lf 103916399665325)) (node (lf 8657838173) (lf 1062947929356861476) (lf 8657838173) (lf 8657838173)) (node (lf 9445872513899808129212) (lf 1153011673151111204) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 88255274378863047984037892) (lf 1117024662070427760) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1459221260487139394) (lf 7822284274044454305838) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 13282196226605860044900) (lf 140754065293416) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 9482770506747171700928) (lf 1153030364848783430) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 1006706695) (lf 3244381) (lf 1006706695) (lf 1006706695)) (node (lf 16040452263) (lf 6641602571436743295004) (lf 16040452263) (lf 16040452263)) (node (lf 51132995625029) (lf 8486511197877514797142) (lf 51132995625029) (lf 51132995625029)) (node (lf 7584211049) (lf 8117306060842591354894) (lf 7584211049) (lf 7584211049))) (node (node (lf 10537345157) (lf 878294296783290396) (lf 10537345157) (lf 10537345157)) (node (lf 8120639529) (lf 9150620974244193681436) (lf 8120639529) (lf 8120639529)) (node (lf 123709890977949) (lf 882803942785318926) (lf 123709890977949) (lf 123709890977949)) (node (lf 140754200477940) (lf 8191246166121964421146) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1302559) (lf 1135014320964337722) (lf 1302559) (lf 1302559)) (node (lf 7084401006900703232156) (lf 9298167911833444024360) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 55531981545509) (lf 1112497972765573188) (lf 55531981545509) (lf 55531981545509)) (node (lf 9445881521099734106334) (lf 9445624781828193304636) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 8412526040113757855906) (lf 8264898033328603856920) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 98531217821735768159698950) (lf 8265006135112823734324) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925347) (lf 6051225685288554807304) (lf 1925347) (lf 1925347)) (node (lf 3244301) (lf 1153043558988316766) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9740061028098481635332) (lf 3457383) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 7583834153) (lf 8412499009715336232988) (lf 7583834153) (lf 7583834153)) (node (lf 118211661586583) (lf 9298276029010826690656) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007267) (lf 8707745986390446866446) (lf 2007267) (lf 2007267))) (node (node (lf 10268893331) (lf 1080971123556745246) (lf 10268893331) (lf 10268893331)) (node (lf 12685107355) (lf 9371720695450234617886) (lf 12685107355) (lf 12685107355)) (node (lf 69825498701855) (lf 1112519959374577678) (lf 69825498701855) (lf 69825498701855)) (node (lf 16846250171) (lf 8781713113267584204826) (lf 16846250171) (lf 16846250171))) (node (node (lf 999903581552459926) (lf 126457260564582) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575599) (lf 9297969755648862617644) (lf 12953575599) (lf 12953575599)) (node (lf 134706081079461) (lf 1153029265337278532) (lf 134706081079461) (lf 134706081079461)) (node (lf 70926889590897) (lf 8117459212916736180292) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 15503515783) (lf 963880281621315608) (lf 15503515783) (lf 15503515783)) (node (lf 745551) (lf 8486457142587358347328) (lf 745551) (lf 745551)) (node (lf 130307900350637) (lf 8707601867903835865096) (lf 130307900350637) (lf 130307900350637)) (lf 3277089)))) (node (node (node (node (lf 548871) (lf 3359035) (lf 548871) (lf 548871)) (node (lf 15772016803) (lf 9298239960631389061144) (lf 15772016803) (lf 15772016803)) (node (lf 1958095) (lf 1035945575461994582) (lf 1958095) (lf 1958095)) (node (lf 69826438291503) (lf 891787499989942280) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 17985536004) (lf 3408249) (lf 17985536004) (lf 17985536004)) (node (lf 134702859460773) (lf 9150449837458353291292) (lf 134702859460773) (lf 134702859460773)) (node (lf 1549304248956256280) (lf 846751500763291656) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 8389566549) (lf 1152999578523205646) (lf 8389566549) (lf 8389566549))) (node (node (lf 10404369013426366930962) (lf 878307491996762156) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 35738221912093) (lf 8855211866882985787432) (lf 35738221912093) (lf 35738221912093)) (node (lf 9371954918371161129118) (lf 891811143516471332) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304224719069) (lf 9445624768634053771300) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1351843) (lf 1117015865977405536) (lf 1351843) (lf 1351843)) (node (lf 1153027620231151800) (lf 9298167914032467279916) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1108016365720617126) (lf 1071977669606621276) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 141304358969537) (lf 9445804930211334963268) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 2483101701) (lf 3293511) (lf 2483101701) (lf 2483101701)) (node (lf 7315365933) (lf 7084306414808068325404) (lf 7315365933) (lf 7315365933)) (node (lf 1974473) (lf 1117024662405972080) (lf 1974473) (lf 1974473)) (node (lf 140203773452463) (lf 8781713103371979554824) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1812127763) (lf 3211649) (lf 1812127763) (lf 1812127763)) (node (lf 1368215) (lf 8855401011470265925660) (lf 1368215) (lf 1368215)) (node (lf 9224371956933029675162) (lf 135798813687816) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 991351) (lf 846761399320805402) (lf 991351) (lf 991351))) (node (node (lf 4093878299) (lf 878304193998700596) (lf 4093878299) (lf 4093878299)) (node (lf 139100906021037) (lf 1080973873006903336) (lf 139100906021037) (lf 139100906021037)) (node (lf 17248821471) (lf 990895284127760444) (lf 17248821471) (lf 17248821471)) (node (lf 70927023726687) (lf 7305793462074738245692) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 125905424130211) (lf 1144050657881211000) (lf 125905424130211) (lf 125905424130211)) (node (lf 125908377215173) (lf 1026930677881012270) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449976939) (lf 1153057310265835630) (lf 7449976939) (lf 7449976939)) (node (lf 3252619) (lf 999920070535397468) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1543626759) (lf 3162463) (lf 1543626759) (lf 1543626759)) (node (lf 131403384938639) (lf 7822194192156302082076) (lf 131403384938639) (lf 131403384938639)) (node (lf 14832804051) (lf 8855473100950141190230) (lf 14832804051) (lf 14832804051)) (node (lf 8657969261) (lf 8781388847497343172622) (lf 8657969261) (lf 8657969261))) (node (node (lf 14295441541) (lf 109964250284060) (lf 14295441541) (lf 14295441541)) (node (lf 12416622745) (lf 9298275991627431346204) (lf 12416622745) (lf 12416622745)) (node (lf 139103322218709) (lf 1112497969141694478) (lf 139103322218709) (lf 139103322218709)) (node (lf 140754200477880) (lf 9445624763136495632410) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 6375596059) (lf 963877535526600768) (lf 6375596059) (lf 6375596059)) (node (lf 9298023808193998979228) (lf 9150611973642008690728) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 57731139018789) (lf 107759119401011) (lf 57731139018789) (lf 57731139018789)) (node (lf 9408965512754617893054) (lf 8781641074365243818044) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8412526040113757855876) (lf 9150341748868272947224) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 127008023044231) (lf 8265006138411358617658) (lf 127008023044231) (lf 127008023044231)) (node (lf 62129722662957) (lf 8117261021547782684680) (lf 62129722662957) (lf 62129722662957)) (node (lf 3162383) (lf 1071986461069115496) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1188972293469052932) (lf 3244397) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1369155863667130408) (lf 9297942725255005323292) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 1108003719927611542) (lf 9150621013826612281444) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2023651) (lf 8191246159524894654478) (lf 2023651) (lf 2023651))) (node (node (lf 10671546515) (lf 878300894658461736) (lf 10671546515) (lf 10671546515)) (node (lf 16845856923) (lf 900825489194090526) (lf 16845856923) (lf 16845856923)) (node (lf 105785658228184424664186910) (lf 738675009270349850) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 70926889607277) (lf 8117414159328276348964) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 4362330141) (lf 139651400097918) (lf 4362330141) (lf 4362330141)) (node (lf 12819325087) (lf 7896071249239915102252) (lf 12819325087) (lf 12819325087)) (node (lf 1099008066820260004) (lf 990900777659367494) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 70926889525313) (lf 8781541999571487998020) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 7046766629) (lf 1144024266716463128) (lf 7046766629) (lf 7046766629)) (node (lf 1695939) (lf 8486511185782886891584) (lf 1695939) (lf 1695939)) (node (lf 139104396091565) (lf 7305757404690416893960) (lf 139104396091565) (lf 139104396091565)) (lf 3440943)))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 1204357) (lf 1204357)) (node (lf 128655344124076) (lf 6198817663272125448220) (lf 128655344124076) (lf 128655344124076)) (node (lf 13893165199) (lf 1026943873765376096) (lf 13893165199) (lf 13893165199)) (node (lf 110621361578709332567638062) (lf 8191345235418162102280) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1215997190170861574) (lf 3187075) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 93696104730989123072213014) (lf 1008916278163537948) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8255152219) (lf 882780298319126536) (lf 8255152219) (lf 8255152219)) (node (lf 7852433461) (lf 6936714446720102334490) (lf 7852433461) (lf 7852433461))) (node (node (lf 102815008776339) (lf 1035935128222482476) (lf 102815008776339) (lf 102815008776339)) (node (lf 68723570810909) (lf 8412499016312405999656) (lf 68723570810909) (lf 68723570810909)) (node (lf 6510338141) (lf 990882085961695268) (lf 6510338141) (lf 6510338141)) (node (lf 141304224522429) (lf 8781641061171104284708) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1859747) (lf 1080989267981631588) (lf 1859747) (lf 1859747)) (node (lf 140750441906360) (lf 8855473077860397006892) (lf 140750441906360) (lf 140750441906360)) (node (lf 57731273498665) (lf 1062971569863491678) (lf 57731273498665) (lf 57731273498665)) (node (lf 141304224751841) (lf 8781641079862801956934) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 4630814725) (lf 3244363) (lf 4630814725) (lf 4630814725)) (node (lf 130304812884133) (lf 8264898035527627112476) (lf 130304812884133) (lf 130304812884133)) (node (lf 14430150867) (lf 1144050658216755320) (lf 14430150867) (lf 14430150867)) (node (lf 9372026984762365821102) (lf 7231817309306648477710) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10403111059) (lf 109964250251288) (lf 10403111059) (lf 10403111059)) (node (lf 1515577) (lf 9150593952646429409308) (lf 1515577) (lf 1515577)) (node (lf 68725987057693) (lf 1071955126732570632) (lf 68725987057693) (lf 68725987057693)) (node (lf 2040055) (lf 7305793443383040573466) (lf 2040055) (lf 2040055))) (node (node (lf 761885) (lf 1026927929504596020) (lf 761885) (lf 761885)) (node (lf 139101174472885) (lf 8265096200508301541416) (lf 139101174472885) (lf 139101174472885)) (node (lf 15504023779) (lf 103366106349628) (lf 15504023779) (lf 15504023779)) (node (lf 141304358985967) (lf 8707746011679214305340) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 95119098552453) (lf 8264843990133075312664) (lf 95119098552453) (lf 95119098552453)) (node (lf 954873085387358340) (lf 8265096203806836424750) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 8255299691) (lf 7231763262812585050120) (lf 8255299691) (lf 8255299691)) (node (lf 3178761) (lf 1062970465587101788) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208302727) (lf 3318163) (lf 11208302727) (lf 11208302727)) (node (lf 4362461229) (lf 9150359765465805717532) (lf 4362461229) (lf 4362461229)) (node (lf 16443482325) (lf 9298185957018279116896) (lf 16443482325) (lf 16443482325)) (node (lf 16175194349) (lf 8191201123528620867598) (lf 16175194349) (lf 16175194349))) (node (node (lf 954848893111255172) (lf 1080949679992627228) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 16711688377) (lf 6420223629252828135454) (lf 16711688377) (lf 16711688377)) (node (lf 1135030266232520916) (lf 1112510063769780238) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 8523833403) (lf 8781641055673546145818) (lf 8523833403) (lf 8523833403))) (node (node (lf 87421577519247) (lf 1080971125838446656) (lf 87421577519247) (lf 87421577519247)) (node (lf 4362592287) (lf 9372026945722454507560) (lf 4362592287) (lf 4362592287)) (node (lf 107598678076773038304280612) (lf 1062957271447273523) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 70927023841377) (lf 8781650081564498575420) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 11342766243) (lf 8264925054926368129048) (lf 11342766243) (lf 11342766243)) (node (lf 8486466154191170060422) (lf 963880284305670208) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13429734148749317144620) (lf 8781343808202534502408) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3293455))) (node (node (node (lf 92919001325703) (lf 3285391) (lf 92919001325703) (lf 92919001325703)) (node (lf 1482931) (lf 9297969746852769595420) (lf 1482931) (lf 1482931)) (node (lf 8120885333) (lf 9298276037806919712880) (lf 8120885333) (lf 8120885333)) (node (lf 2056403) (lf 9445624756539425865742) (lf 2056403) (lf 2056403))) (node (node (lf 14429642887) (lf 963877533915988008) (lf 14429642887) (lf 14429642887)) (node (lf 35738222026797) (lf 1008916278297755678) (lf 35738222026797) (lf 35738222026797)) (node (lf 123710025162959) (lf 98416626303002) (lf 123710025162959) (lf 123710025162959)) (node (lf 70926889361469) (lf 9445579732637779984420) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 6510092319) (lf 1035944475614822484) (lf 6510092319) (lf 6510092319)) (node (lf 17114325151) (lf 9371810775139363586092) (lf 17114325151) (lf 17114325151)) (node (lf 1099008066820014244) (lf 1062958375723958342) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 70926620958785) (lf 8707854102468317904964) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 92919941079177) (lf 8265105198911463276568) (lf 92919941079177) (lf 92919941079177)) (node (lf 1925315) (lf 9371954901322555981888) (lf 1925315) (lf 1925315)) (node (lf 1135039063399415980) (lf 8707709954294892953608) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3260721)))) (node (node (node (node (lf 1335431) (lf 3227973) (lf 1335431) (lf 1335431)) (node (lf 4094009381) (lf 900806797361922076) (lf 4094009381) (lf 4094009381)) (node (lf 15101190345) (lf 1135030264822464608) (lf 15101190345) (lf 15101190345)) (node (lf 140203907735787) (lf 9445723832432693313544) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10671480967) (lf 3416479) (lf 10671480967) (lf 10671480967)) (node (lf 1515671) (lf 1117002669220626460) (lf 1515671) (lf 1515671)) (node (lf 14832853203) (lf 891811141637423112) (lf 14832853203) (lf 14832853203)) (node (lf 16712114357) (lf 8191093043734633545754) (lf 16712114357) (lf 16712114357))) (node (node (lf 981871590655615122) (lf 1144021519279570988) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 106115557187765) (lf 8265006128515753967656) (lf 106115557187765) (lf 106115557187765)) (node (lf 794719) (lf 90166933217316) (lf 794719) (lf 794719)) (node (lf 139104127525053) (lf 8781650068370359042084) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 55528894308389) (lf 1080990367493259366) (lf 55528894308389) (lf 55528894308389)) (node (lf 1630403) (lf 9372062976718496792620) (lf 1630403) (lf 1630403)) (node (lf 66528037642341) (lf 129754385449064) (lf 66528037642341) (lf 66528037642341)) (node (lf 141303956250817) (lf 8781650087062056714310) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 1351813) (lf 3227993) (lf 1351813) (lf 1351813)) (node (lf 7449600047) (lf 9150341751067296202780) (lf 7449600047) (lf 7449600047)) (node (lf 14698569875) (lf 8412724220483030745172) (lf 14698569875) (lf 14698569875)) (node (lf 62129856946281) (lf 8707556835206096961550) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14295441555) (lf 1035935126880305176) (lf 14295441555) (lf 14295441555)) (node (lf 8120639541) (lf 9150611967044938924060) (lf 8120639541) (lf 8120639541)) (node (lf 12839492372788973043740) (lf 1153057303420731400) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2039929) (lf 8707745992987516633114) (lf 2039929) (lf 2039929))) (node (node (lf 14832345243) (lf 878307492936286266) (lf 14832345243) (lf 14832345243)) (node (lf 103915996946589) (lf 9150548923247225389096) (lf 103915996946589) (lf 103915996946589)) (node (lf 15504007331) (lf 1153024870713393212) (lf 15504007331) (lf 15504007331)) (node (lf 141304358756543) (lf 8191246184813662093372) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 99517413499013) (lf 8264852997332330070040) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630279) (lf 9298276001523035996206) (lf 1630279) (lf 1630279)) (node (lf 1941739) (lf 639585920856735752) (lf 1941739) (lf 1941739)) (node (lf 3293449) (lf 9445795936206219739228) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355835527) (lf 3457381) (lf 13355835527) (lf 13355835527)) (node (lf 7583834159) (lf 7084333436405832597532) (lf 7583834159) (lf 7583834159)) (node (lf 6376054855) (lf 9371981940512506298464) (lf 6376054855) (lf 6376054855)) (node (lf 958563) (lf 7305793436785970806798) (lf 958563) (lf 958563))) (node (node (lf 954862087519273092) (lf 878294296917508126) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 1531963) (lf 7084324430306089467934) (lf 1531963) (lf 1531963)) (node (lf 1135030266232471708) (lf 135799216341006) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 16980598971) (lf 8781650062872800903194) (lf 16980598971) (lf 16980598971))) (node (node (lf 122606218043535) (lf 116561655914580) (lf 122606218043535) (lf 122606218043535)) (node (lf 8523341883) (lf 900815594528817196) (lf 8523341883) (lf 8523341883)) (node (lf 130307497681093) (lf 1071964475467087940) (lf 130307497681093) (lf 130307497681093)) (node (lf 70927023808577) (lf 1153024867290644540) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 11745419427) (lf 8855301930079440338968) (lf 11745419427) (lf 11745419427)) (node (lf 13490512009) (lf 1117002671636545600) (lf 13490512009) (lf 13490512009)) (node (lf 132507057873125) (lf 7305649318299359805448) (lf 132507057873125) (lf 132507057873125)) (lf 3244315))) (node (node (node (lf 92919001325701) (lf 3482023) (lf 92919001325701) (lf 92919001325701)) (node (lf 1482805) (lf 8412553052910864777244) (lf 1482805) (lf 1482805)) (node (lf 8120885273) (lf 806222407751811080) (lf 8120885273) (lf 8120885273)) (node (lf 1728691) (lf 8781641049076476379150) (lf 1728691) (lf 1728691))) (node (node (lf 466969) (lf 1080956277062393896) (lf 466969) (lf 466969)) (node (lf 33539064504349) (lf 8265105202209998159902) (lf 33539064504349) (lf 33539064504349)) (node (lf 140202833862815) (lf 1062934182441615386) (lf 140202833862815) (lf 140202833862815)) (node (lf 114852675792889672658288700) (lf 882795693897973796) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6510092313) (lf 1008923977362178134) (lf 6510092313) (lf 6510092313)) (node (lf 532541) (lf 1117002670294368300) (lf 532541) (lf 532541)) (node (lf 108203214755541699262988326) (lf 1153030368271532102) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 116061638510494949099438144) (lf 8707863109667572662340) (lf 116061638510494949099438144) (lf 116061638510494949099438144))) (node (node (lf 92919873962120) (lf 9298167903037351002136) (lf 92919873962120) (lf 92919873962120)) (node (lf 6375989319) (lf 9298239982621621616704) (lf 6375989319) (lf 6375989319)) (node (lf 69826572574827) (lf 8117450172732132589576) (lf 69826572574827) (lf 69826572574827)) (lf 3391797))))) (node (node (node (node (node (lf 548869) (lf 3424567) (lf 548869) (lf 548869)) (node (lf 15772016813) (lf 8855473066865280729112) (lf 15772016813) (lf 15772016813)) (node (lf 7449731087) (lf 1080980472224153684) (lf 7449731087) (lf 7449731087)) (node (lf 69826438324327) (lf 9445615746041636225032) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 110512261243017) (lf 3539315) (lf 110512261243017) (lf 110512261243017)) (node (lf 12685090997) (lf 7896071240443822080028) (lf 12685090997) (lf 12685090997)) (node (lf 1549304248956272724) (lf 1112473779482869768) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 8121131093) (lf 9445732842930482954254) (lf 8121131093) (lf 8121131093))) (node (node (lf 50031738740763) (lf 878297596391964716) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738221977645) (lf 7895981175048344272936) (lf 35738221977645) (lf 35738221977645)) (node (lf 9371954918371161194702) (lf 846766897885577252) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 139105067180221) (lf 8191246171619522560036) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1297089473536032792) (lf 1026943873429831776) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 141300197744829) (lf 8412724198492798189612) (lf 141300197744829) (lf 141300197744829)) (node (lf 1108016365720846534) (lf 135804450832476) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 141304359002305) (lf 1153029265337155652) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 873787397950718084) (lf 3211591) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 892973) (lf 9371657643955939688476) (lf 892973) (lf 892973)) (node (lf 1974479) (lf 1144039663100477540) (lf 1974479) (lf 1974479)) (node (lf 140203773485287) (lf 1062924286098735112) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1171593) (lf 3441023) (lf 1171593) (lf 1171593)) (node (lf 1564839) (lf 8855392004271011168284) (lf 1564839) (lf 1564839)) (node (lf 14967070875) (lf 999897532694511624) (lf 14967070875) (lf 14967070875)) (node (lf 16443547829) (lf 7305757414586021543962) (lf 16443547829) (lf 16443547829))) (node (node (lf 237595) (lf 1116999921649516590) (lf 237595) (lf 237595)) (node (lf 103916399665309) (lf 1008916278968844328) (lf 103916399665309) (lf 103916399665309)) (node (lf 1056865) (lf 1071955128611618852) (lf 1056865) (lf 1056865)) (node (lf 9335178535360133824700) (lf 8781713118765142343716) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 88255274414894044227608580) (lf 1135039060579942512) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1459212463387459588) (lf 8265006131814288850990) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 13282160193960349040680) (lf 1071986465699643500) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 9482770506746634698944) (lf 8781713137456840015942) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 1543577607) (lf 3277149) (lf 1543577607) (lf 1543577607)) (node (lf 12819226767) (lf 6862963500321660567580) (lf 12819226767) (lf 12819226767)) (node (lf 6241820741) (lf 8855446079352376918102) (lf 6241820741) (lf 6241820741)) (node (lf 8657969263) (lf 8191093037137563779086) (lf 8657969263) (lf 8657969263))) (node (node (lf 12147990681) (lf 878296495806578716) (lf 12147990681) (lf 12147990681)) (node (lf 8120639513) (lf 9150666010240467468316) (lf 8120639513) (lf 8120639513)) (node (lf 139103053766869) (lf 882783600276701198) (lf 139103053766869) (lf 139103053766869)) (node (lf 1153058410315284664) (lf 891797395594592282) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 2080595991) (lf 1144021520219095098) (lf 2080595991) (lf 2080595991)) (node (lf 9298023808194401697964) (lf 9371954888128416448552) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 64328745951333) (lf 990899682174271556) (lf 64328745951333) (lf 64328745951333)) (node (lf 9445881521099734106302) (lf 8191345264005464424508) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 8412490009117514285188) (lf 8412471985918548705304) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127007486189767) (lf 9298023803242437673012) (lf 127007486189767) (lf 127007486189767)) (node (lf 2056427) (lf 6936669400828223897608) (lf 2056427) (lf 2056427)) (node (lf 3260685) (lf 8781713150650979549278) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1188963496369373188) (lf 3309929) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1369129474180087848) (lf 8486285986010308657180) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 122609976533143) (lf 9372063005305799114848) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007251) (lf 8781532962685419290638) (lf 2007251) (lf 2007251))) (node (node (lf 10671562903) (lf 1116999920575774750) (lf 10671562903) (lf 10671562903)) (node (lf 16845873339) (lf 7084333437505344225310) (lf 16845873339) (lf 16845873339)) (node (lf 69825364418591) (lf 1153019920428040206) (lf 69825364418591) (lf 69825364418591)) (node (lf 16846119099) (lf 9445795899922336022554) (lf 16846119099) (lf 16846119099))) (node (node (lf 999903581552459918) (lf 131954818703472) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953575583) (lf 7084387488397454164012) (lf 12953575583) (lf 12953575583)) (node (lf 130307497435301) (lf 1153057307447263300) (lf 130307497435301) (lf 130307497435301)) (node (lf 70926889590881) (lf 8191246189211708604484) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 8486285992611741450374) (lf 1008916277895102488) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 876623) (lf 8855392024062220468288) (lf 876623) (lf 876623)) (node (lf 139104127639725) (lf 8781388844198808289288) (lf 139104127639725) (lf 139104127639725)) (lf 3195173)))) (node (node (node (node (lf 286739) (lf 3522875) (lf 286739) (lf 286739)) (node (lf 15772115107) (lf 9298275989428408090648) (lf 15772115107) (lf 15772115107)) (node (lf 1695887) (lf 1080981571735781462) (lf 1695887) (lf 1695887)) (node (lf 69826438094895) (lf 8707754990291166740488) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 17985536028) (lf 3424633) (lf 17985536028) (lf 17985536028)) (node (lf 16443220149) (lf 9298023790048298139676) (lf 16443220149) (lf 16443220149)) (node (lf 1794139) (lf 846775145363636232) (lf 1794139) (lf 1794139)) (node (lf 8389566517) (lf 8781713106670514438158) (lf 8389566517) (lf 8389566517))) (node (node (lf 102815008792731) (lf 109964250415148) (lf 102815008792731) (lf 102815008792731)) (node (lf 68723839311917) (lf 9371720700947792756776) (lf 68723839311917) (lf 68723839311917)) (node (lf 9371954918370892693662) (lf 1112497970618089508) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304224719037) (lf 8191345250811324891172) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 15235063971) (lf 1135030264486920288) (lf 15235063971) (lf 15235063971)) (node (lf 1153027620231151800) (lf 9371954890327439704108) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9076870067985174806694) (lf 1112519964609069148) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 141304358904001) (lf 8191345269503022563398) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 4630585349) (lf 3342663) (lf 4630585349) (lf 4630585349)) (node (lf 12684992677) (lf 900812294920142876) (lf 12684992677) (lf 12684992677)) (node (lf 1974497) (lf 1135039060915486832) (lf 1974497) (lf 1974497)) (node (lf 9372026984762366017742) (lf 9445795890026731372552) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1237139) (lf 3309953) (lf 1237139) (lf 1237139)) (node (lf 2023591) (lf 9371909845535072895004) (lf 2023591) (lf 2023591)) (node (lf 1810525) (lf 1062947927477813256) (lf 1810525) (lf 1810525)) (node (lf 1040503) (lf 8707709964190497603610) (lf 1040503) (lf 1040503))) (node (node (lf 6241361947) (lf 878307492533633076) (lf 6241361947) (lf 6241361947)) (node (lf 139100906021021) (lf 1117002670025932840) (lf 139100906021021) (lf 139100906021021)) (node (lf 17248821469) (lf 1112510066856788028) (lf 17248821469) (lf 17248821469)) (node (lf 115457138711704186634747998) (lf 8117450201319434911804) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 99517413499043) (lf 1144052856904466556) (lf 99517413499043) (lf 99517413499043)) (node (lf 117111478853765) (lf 1035937877135769646) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315742819) (lf 5682236760618164142088) (lf 7315742819) (lf 7315742819)) (node (lf 3318163) (lf 8707863122861712195676) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764852231) (lf 3211615) (lf 4764852231) (lf 4764852231)) (node (lf 131404458745999) (lf 8264916049926136627228) (lf 131404458745999) (lf 131404458745999)) (node (lf 14295916741) (lf 9150666042126304673878) (lf 14295916741) (lf 14295916741)) (node (lf 8657969257) (lf 9445471634152094990350) (lf 8657969257) (lf 8657969257))) (node (node (lf 14295670937) (lf 954870333855924252) (lf 14295670937) (lf 14295670937)) (node (lf 16711622837) (lf 9372062967922403770396) (lf 16711622837) (lf 16711622837)) (node (lf 123709890928797) (lf 990869989521514510) (lf 123709890928797) (lf 123709890928797)) (node (lf 2056315) (lf 8191345245313766752282) (lf 2056315) (lf 2056315))) (node (node (lf 6375596047) (lf 1008913531800387648) (lf 6375596047) (lf 6375596047)) (node (lf 1564735) (lf 8855473075661373751336) (lf 1564735) (lf 1564735)) (node (lf 64328745918533) (lf 107764152860740) (lf 64328745918533) (lf 64328745918533)) (node (lf 2105473) (lf 9445723861019995635772) (lf 2105473) (lf 2105473))) (node (node (lf 3154452519) (lf 7822194189957278826520) (lf 3154452519) (lf 3154452519)) (node (lf 8486466157489772093634) (lf 9298023806540972556346) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 68727060930605) (lf 8191047997842755108872) (lf 68727060930605) (lf 68727060930605)) (node (lf 3211535) (lf 1153051255569743976) (lf 3211535) (lf 3211535)))) (node (node (node (lf 10268778631) (lf 3309933) (lf 10268778631) (lf 10268778631)) (node (lf 1369155863667114024) (lf 9371729701549977747484) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 1108007568553853078) (lf 9150666049822886068324) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2023635) (lf 891790798524825614) (lf 2023635) (lf 2023635))) (node (node (lf 14429642899) (lf 878304193193394216) (lf 14429642899) (lf 14429642899)) (node (lf 9224227824150620029082) (lf 8265006123018195828766) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 105785658228184424664121374) (lf 846761396367941658) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 68727732019293) (lf 8191201135623248773156) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 6509813789) (lf 963886881576763476) (lf 6509813789) (lf 6509813789)) (node (lf 17114325179) (lf 8265006130714777223212) (lf 17114325179) (lf 17114325179)) (node (lf 1062975421309026468) (lf 1112510067527876678) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 70926889394241) (lf 9445624786226239815748) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 57727112224777) (lf 7896161310237346398232) (lf 57727112224777) (lf 57727112224777)) (node (lf 1794255) (lf 8855446067257749012544) (lf 1794255) (lf 1794255)) (node (lf 139104127590573) (lf 8117414143935113560072) (lf 139104127590573) (lf 139104127590573)) (lf 3178801)))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 1335429) (lf 1335429)) (node (lf 128655344107682) (lf 6346391615862070296604) (lf 128655344107682) (lf 128655344107682)) (node (lf 16040845519) (lf 1035951073020133472) (lf 16040845519) (lf 16040845519)) (node (lf 110621361578709332299202606) (lf 990866691792273416) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1216014782356905990) (lf 3219847) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1515699) (lf 1026930676673052700) (lf 1515699) (lf 1515699)) (node (lf 6241869851) (lf 882803942382665736) (lf 6241869851) (lf 6241869851)) (node (lf 16980582645) (lf 7231862351899992031258) (lf 16980582645) (lf 16980582645))) (node (node (lf 120409073901723) (lf 1080971124496269356) (lf 120409073901723) (lf 120409073901723)) (node (lf 95507501207548606221221916) (lf 8855247895680004816936) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 70925010329693) (lf 1112510065246175268) (lf 70925010329693) (lf 70925010329693)) (node (lf 139104664527069) (lf 9445723847825856102436) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1351717) (lf 1117018065000661092) (lf 1351717) (lf 1351717)) (node (lf 565315) (lf 9150666019036560490540) (lf 565315) (lf 565315)) (node (lf 66528037642343) (lf 1112518865231642718) (lf 66528037642343) (lf 66528037642343)) (node (lf 141304224751809) (lf 9445723866517553774662) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1122437) (lf 3260747) (lf 1122437) (lf 1122437)) (node (lf 129754989961380) (lf 8412471988117571960860) (lf 129754989961380) (lf 129754989961380)) (node (lf 14698586323) (lf 1144052857240010876) (lf 14698586323) (lf 14698586323)) (node (lf 9372026984762097385646) (lf 7305604285601620901902) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14161240211) (lf 954870333587488792) (lf 14161240211) (lf 14161240211)) (node (lf 4362543157) (lf 9298167905236374257692) (lf 4362543157) (lf 4362543157)) (node (lf 68725718556701) (lf 1071931486091722760) (lf 68725718556701) (lf 68725718556701)) (node (lf 2089207) (lf 8117450182627737239578) (lf 2089207) (lf 2089207))) (node (node (lf 6241624093) (lf 1035935128759353396) (lf 6241624093) (lf 6241624093)) (node (lf 106115557073053) (lf 9150539916047970631720) (lf 106115557073053) (lf 106115557073053)) (node (lf 15772459235) (lf 1062952878165819452) (lf 15772459235) (lf 15772459235)) (node (lf 141304358985951) (lf 8781532987974186729532) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 125905692598437) (lf 7084261376612771282968) (lf 125905692598437) (lf 125905692598437)) (node (lf 1026930679425286276) (lf 8855446057362144362542) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040960235) (lf 7305550239107557474312) (lf 16040960235) (lf 16040960235)) (node (lf 3211529) (lf 1071977664976060508) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355786375) (lf 3342687) (lf 13355786375) (lf 13355786375)) (node (lf 7583686701) (lf 9297933718055750565916) (lf 7583686701) (lf 7583686701)) (node (lf 16443416773) (lf 8855473106447699329120) (lf 16443416773) (lf 16443416773)) (node (lf 17248952559) (lf 846754802251038734) (lf 17248952559) (lf 17248952559))) (node (node (lf 954862087519273106) (lf 1080971123422527516) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 12416524441) (lf 7084306415907579953182) (lf 12416524441) (lf 12416524441)) (node (lf 1008927827197329564) (lf 999897533097164814) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 17114833147) (lf 9445723842328297963546) (lf 17114833147) (lf 17114833147))) (node (node (lf 105014032031887) (lf 1116999922857476160) (lf 105014032031887) (lf 105014032031887)) (node (lf 8523358271) (lf 9298275998224501112872) (lf 8523358271) (lf 8523358271)) (node (lf 107598382910851810972958756) (lf 1062957276212330564) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 70927023841345) (lf 9445732868219250393148) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 11745435815) (lf 9150368770466037219352) (lf 11745435815) (lf 11745435815)) (node (lf 8486466157489704943750) (lf 1008916280579457088) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13429788193594314407980) (lf 9445426594857286320136) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3326223))) (node (node (node (lf 110511187370119) (lf 3309935) (lf 110511187370119) (lf 110511187370119)) (node (lf 1532083) (lf 7084387479601361141788) (lf 1532083) (lf 1532083)) (node (lf 5839167513) (lf 9372063014101892137072) (lf 5839167513) (lf 5839167513)) (node (lf 2056371) (lf 8191345238716696985614) (lf 2056371) (lf 2056371))) (node (node (lf 7895918115861830975622) (lf 1008913530189774888) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35738222026781) (lf 1080973872335814686) (lf 35738222026781) (lf 35738222026781)) (node (lf 140202833862871) (lf 135800021647386) (lf 140202833862871) (lf 140202833862871)) (node (lf 68727329366109) (lf 7305793448880598712356) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 4362313753) (lf 1080980471888609364) (lf 4362313753) (lf 4362313753)) (node (lf 9371810785588751483038) (lf 1008916279237279788) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1892455) (lf 1112518863621029958) (lf 1892455) (lf 1892455)) (node (lf 70926084087873) (lf 8781641078763290329156) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 101716168319113) (lf 9150548914451132366872) (lf 101716168319113) (lf 101716168319113)) (node (lf 1925339) (lf 8855464081656258527296) (lf 1925339) (lf 1925339)) (node (lf 1135037413930598572) (lf 8781496930589865377800) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3309873)))) (node (node (node (node (lf 1597575) (lf 3260741) (lf 1597575) (lf 1597575)) (node (lf 368677) (lf 7895918118056491204636) (lf 368677) (lf 368677)) (node (lf 16174932169) (lf 1144037464077221984) (lf 16174932169) (lf 16174932169)) (node (lf 140203907735783) (lf 999873891047030792) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 11745222791) (lf 3441021) (lf 11745222791) (lf 11745222791)) (node (lf 2023609) (lf 1135017067730141212) (lf 2023609) (lf 2023609)) (node (lf 16846135515) (lf 990866690986631176) (lf 16846135515) (lf 16846135515)) (node (lf 16980549861) (lf 738675008263716890) (lf 16980549861) (lf 16980549861))) (node (node (lf 981886983952629915) (lf 878307492130979886) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 106115557187757) (lf 8855301938875533361192) (lf 106115557187757) (lf 106115557187757)) (node (lf 8657838175) (lf 98417297391652) (lf 8657838175) (lf 8657838175)) (node (lf 9445872513900345131228) (lf 9445732855025110859812) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 55528894341157) (lf 1117019164512288870) (lf 55528894341157) (lf 55528894341157)) (node (lf 1728707) (lf 7084360467899201519662) (lf 1728707) (lf 1728707)) (node (lf 62129454227497) (lf 135805524607080) (lf 62129454227497) (lf 62129454227497)) (node (lf 141303956119745) (lf 9445732873716808532038) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 1613957) (lf 3277145) (lf 1613957) (lf 1613957)) (node (lf 7449468943) (lf 9297915703657241051164) (lf 7449468943) (lf 7449468943)) (node (lf 8043744303020015894674) (lf 9150593983432754987092) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 70926084202605) (lf 8781343811501069385742) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 12147990675) (lf 1080971123154092056) (lf 12147990675) (lf 12147990675)) (node (lf 4362543145) (lf 9298185919634883772444) (lf 4362543145) (lf 4362543145)) (node (lf 12839492374438441811996) (lf 806234502782550030) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 8121131113) (lf 8781532969282489057306) (lf 8121131113) (lf 8121131113))) (node (node (lf 121508719730843) (lf 109964250529850) (lf 121508719730843) (lf 121508719730843)) (node (lf 139100905971885) (lf 8486511172588747358248) (lf 139100905971885) (lf 139100905971885)) (node (lf 8634112179769926238370) (lf 1153057306910392380) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 140204578824415) (lf 891816087292264508) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 125906229502117) (lf 9150296712871999160344) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027736550504854511682) (lf 7084387492795500675124) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040943843) (lf 8707502788712033533960) (lf 16040943843) (lf 16040943843)) (node (lf 3326217) (lf 9445804943405474496604) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355901063) (lf 3539301) (lf 13355901063) (lf 13355901063)) (node (lf 4362444841) (lf 7822203199355556839452) (lf 4362444841) (lf 4362444841)) (node (lf 5839052823) (lf 9150666047623862812768) (lf 5839052823) (lf 5839052823)) (node (lf 111830139851395718072385586) (lf 8117450176030667472910) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2080579607) (lf 878307491057238046) (lf 2080579607) (lf 2080579607)) (node (lf 11585104751533025091634) (lf 7895981169550786134046) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1826911) (lf 1062947927880466446) (lf 1826911) (lf 1826911)) (node (lf 17114816747) (lf 9445732849527552720922) (lf 17114816747) (lf 17114816747))) (node (node (lf 122608365592719) (lf 117661167542358) (lf 122608365592719) (lf 122608365592719)) (node (lf 8523341871) (lf 6862999537914772619308) (lf 8523341871) (lf 8523341871)) (node (lf 130307497681061) (lf 1112519962998456388) (lf 130307497681061) (lf 130307497681061)) (node (lf 70927023743073) (lf 8781713131959281877052) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 15503515811) (lf 9150449835259330035736) (lf 15503515811) (lf 15503515811)) (node (lf 13490495625) (lf 1135017070146060352) (lf 13490495625) (lf 13490495625)) (node (lf 139104396091627) (lf 8117306057544056471560) (lf 139104396091627) (lf 139104396091627)) (lf 3277083))) (node (node (node (lf 110511187370117) (lf 3359091) (lf 110511187370117) (lf 110511187370117)) (node (lf 93091568025198314593337380) (lf 8855274910680699322396) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8120967253) (lf 1112467182413004808) (lf 8120967253) (lf 8120967253)) (node (lf 9224480056518695862450) (lf 9445723835731228196878) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10268893321) (lf 1080971124227833896) (lf 10268893321) (lf 10268893321)) (node (lf 68723570860085) (lf 8412724190796216795166) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202699612375) (lf 1112518860668239898) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304224768237) (lf 8707745998485074772004) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 1297071879068287000) (lf 1035945575126450262) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 8657575997) (lf 8265096202707324796972) (lf 8657575997) (lf 8657575997)) (node (lf 131407143526599) (lf 1153057307581481030) (lf 131407143526599) (lf 131407143526599)) (node (lf 116061638501487749844697152) (lf 8781650085962545086532) (lf 116061638501487749844697152) (lf 116061638501487749844697152))) (node (node (lf 101166412513416) (lf 9371954879332323426328) (lf 101166412513416) (lf 101166412513416)) (node (lf 7449731143) (lf 9372026958916594040896) (lf 7449731143) (lf 7449731143)) (node (lf 62129856929839) (lf 8191237149027105013768) (lf 62129856929839) (lf 62129856929839)) (lf 3473717))))))
set_option maxRecDepth 524288 in
private def p37925 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43e623e8a8690d721ac44b90f8a2cf11348b2d13b0cfd458e2a085d4a2c300cc2a487ac87770e6c1dd515f8a4612e28aec5270305456e1c29159885e10ac5ed515783e6455607d806aa2a7049c8a8c14d229f1474871c0fb03011ee60ac90e280db22243dc806b80da0004035514d888e427a8a5c2a907154266228844b22690f8e01983e309b213540928441213202428a4c45322870e6c8a1514781ce3f8a8a2c7c70fca061a8a1c03f07754506020913ca27f141c35d80f308d944f60c681c8a2770e842e283f8a273171c2e2867ea1eb092c87a5137a26a0fe284dc6bb213544d62e085bf0cfd44ce1be8182a263086400e80a4a25f0b241c5512d83920a24159512b84d6060c11c8145014944a625285c107f1449e01183f8a24b129c08f5123832a0862890c2dd0429447e32b911d8e7218d288dc6970e4d44661d0867ea22f126c87851158042034a889c0f900c944460c68210a21f147407d8186a21b06340e1510b85a60e2a28bc5170975442608082b2a20f0de413551058a3a060a881c39b07be42e2880c4a70245204643a88108f9720543e550ff84fa03e406950fd870a060a87dc0fb02fd1f9643a87e4a1f31fc413550f78b86433610c90cd042943d62e18634a1e7170c10c802507f143c62e183f8a1df126c39c852b0a1943b612590eb8b86414a874c0b10e51439e01590dca1cb170c10c50e381624386253811ca1bf00ac04650dd87ce430a86dc6bb0d6e144286cc6bb0d6e141a86bc15f06e6029286ac18d004d434e151867b0b11219e43383a8a1a300ac03450cf81aa0ccc06c47df90ea1f7a866c18d046d432e0c68218a19300ec04447038e061c3c33f50c783da40b2862c041045e06340e350c3a17a0232860c6f9045a04e42eb8feb011d42fe13d8279004d42f67f585d6a05700ac0f9902aa17703e40be808903d209ba3fbc8550fed42e601f8453076942de0e8857a90df2154437450f85ae040a285c50f07de142a85ac3f107ee142230ec6230c3a0fe2859c0ef08d5417e35b836f20bd1d2635b8748a1631b4435787530c0a1cc23e6c7cd112a1ed241dc83b07d542be3e2806920fb22243dc503b8d6a40ea366c6b50d99228683e88a0a15b225c43546c985b61b22855c3690f1e0e4a854c29d05320582451c8a311411b1e35a82d90d8d429e24c8153021142961548392a147425c046481b912e206a850c7d90f81427e1cb909d80664264045509b886a11b284cc3a7212f1f2c40a8822a12b0ab40b05093905222243e8480d91462032848c5330aa5423e0ed858aa11b059c140508b8d6a1b1a844c6b50d91421e34f85e90e3d42161b38392a1071ad416c86c8a1030dcc319480185a20da41c647b18f622002140c271050141fe35b86d70e89418635c9060a0fb228c445488f9122223a83dc2231de141e634f8722a0ef1adc1b4874682cf1ff4446416382c60aa40b35075830241ce3e19071912e1f8a837c69f0bd215ac836c6730e3d41ae3518722a0d30da41c95067824e3b42832c5350ad5219643e8864a0c71ad434c906105361b1a43fc6b50d3a0b3c36347b38f6621fc32f50618a6a162a3fec89d0ff9417e371874890071ecc401829490c3228c430487b90fa21ea82ec6d70cfd416e13b86b70dc619fa149c2750525416636982df84e60b7a82bc6d70e8d41562de9053831a084a4e7c9d308fe273a394c4a102391c9639486630e49414635d80eb086a11aa827c6b50d3227d2826c6730ad9412e35a904a967b1a8439345758d6a2cf22b7c6b903be14f42c443958ade19942ba4391872a0a641c84b2196462c743ad8b20a0970b6434d86caa0932fd4631877318cd411e5fd8c750eae31da822c0b10239410e352856aa0830b5c0ff48679042169c3d7c7af10cd40fe436881d9112207281ec2a7071940ee16a86cc87a70e741e950398d6a0b6436650378d7618741fc843909fe1b8423582a90e9140d6331867508b127de39c852d0c6a0fdc283420183b616320fec1fd053608024fac2d90d9527ce4fa89f313ee11cc4fd503385b61b3259ec2db0d952cde8198b3d168611cc59b5033a0662cec23a8b34a06711e423f8b3293eb27bc4fa847513e127be23c847f13dd40c60f185350b1140be34c86c4a05b00c410f902b811a40a613490278f86225c3f85025872e152401783a88f5b02343e287ad103a0ea2811c5490ba94086164838ea03f1f1c80ec875108d406e1cb8551006a0ea280cc69f0cfd405e2de83f8a02b16dc1fc5013832a19fa808c8210fd721543f5500f894619fa806c1390975402e32a85b70be540260279007847e0262802c4a707f11fa601887e90119083e10783f8a0071be42ec5001806a07ac7ffc04b00d11b2634b86c89ffb0b4c1c94ffb913a2202412c89510493fe632085d49fef0a543fd88a310053fd60128017076d3fce027809896f315e45bc4fe786ea1b5c7f34ff18f823fbe44a87cc8fb322543ec4fed8fb6225c3e74feb90de21543e447e9834a1f1444487e89fd312c434686fc9fcf1adc27e87850e91031605c80c5004d3f961b786e305dd06ee20d80a4835b06b40dd80269fc70b4c0814fe18d6e18b47efc1e30b1d2d467ef8c710b3e2d427efc5910b2a2d4a7eec59118593f6e0ed85889fb3164429985549faf03ac2354fd580be0f5a2bdc5330af53f4e0d481b5004d) (ReplayFast.packedGroup 6 0x16ec1fc52978552415a94ac24b04314a4e1cd83f8a52312ac1768120a51f00fc1db528d816610fa8f6c5b723d94a2e2b391b4a5130f0c8498ff2a50f00ac10f81eb21be1f243e287eb20fa2074868806b074e002c07c844101bb068413e80d781ba005406b52858462071a941c49f250312848ca51e583d2479293fc55d0ac60eb48e684db24fb178c1fc527b895219fa93cc24b20a949de2f891b78e2e1c148e691b70cfd49d68de808aa4e7087c80091bd21bd49c62de85f2a4df159c8a4526d8e2217c2935c7cf24d346ec04752678e9a1e9a932c04500d1498e0208567077549863d587a90dae1d3292fc36f0dc61d3292ec6452055496e29a8588906f155442e8836a4b31e04391525787e217ca432c8650529495611c8268a15f42bc048525380b20aca928c43508d5484e2039212a43f124490f524f904649363e5808aa497209440c52498a9a0ea2923c7c520fa3ffa922c0c90769490e11c9054a4830dac8ca523f822612a42559013042d48f62b185f70d420eea91dc5f724731a843915237904a1ed291ac81d241121b62ea886d103a0ea2919c7390a0d48c637382eea45f0acc916c0ed01e2009a915cfef012d48a63ef87d3012d489e37585d8a44b1bc432685daa00b105c8025223a32a448a910c6a50ad9487e28a84b8a43b015c0135163a2c60eda90dc6f10c9a175a90cc02d03d601a290bc45d0f6a20941e05215908212e2909c045200d48461fb862ea41f124441d520d882a017411c80a4a41700cc904c447074d481e0c580269157113c33f480f901e22aa902c5d724070fa425d52018ac215a433f43c58aee0f128ffc8770c2547f63ec84970212004440451fb8af20f0a8fcc877105947de015808aa3eb00f401351f380660e9a8cfc045012d45ae11390dea2cf01140335161808a026288fc41500ba029288ac0b101a943d602790ef88ba0f02873c23f1fe542de0a990a7206f002404b4fdda22a43924fbc5ad047e18524f7c04f078122be02b839d23d11bf643188750df9227620d916a913709dc8b34867872e219a311c623206d225e1cb9160912b089c8734891882e27da3d6c3970f59222620d919e910f105c88f48858d6242da441c48513dd15ee358857a8afb1ac42be43a7872e0e9a1d5c39707550e961cb83a487530e5c1d442e184e60b82361c6ad0d851cce35787328e5f1abc39747318d5e1cc21e2c39907890efe1cc83be87870e641e1487d8b263f7213fc27104fd0a0e138828287830e641e04839883643d240bc41721dd203e40b880e902b224441c48079122201a3ebc8150fad20ce44b88328fcf225c3f3485d90fa2172440c89d110121d644e889a90b7227442d485590aa22ba409c855102520fe43a883e907b222441e4829911220a2404c8951011213644a884c8cbf221c32f48399106197a41bc8850cbd0fae41b83ea906b20d41f5483390660faa418c83907d5202641883ea852b202414a4807900e0a527f9c4011fe5434e01d83b68d931ad436450b18f3a40ea1afc35f2161423e35c908ea16710ec85950578d6e415a400c78f100140ce35a9032a05f1ad481749f58d6a27d2818c6b92061080635c820087af0e741eb43cf873a0f3a7eac39d1fa91d1635b87448e9b1adc3a647478d6e1d1a21fc39f087d1b2e35a86ca8d8b1ad4362474b8d6e1d2a2c5c6b90b153f7e35c8fde8b1f1ae42c745878d72161a7edc6b91fb5162635c85888b1b1ae42c643d5873a0f521e8c39d07a114fe1d0853e87670e6c1d943b987360ee21dbc39b076d3f5e35d8fd688d31aec23444718d7611c2235c6bb08d511be35d846e8ce319c486951f18f26420a82ac23120a947be22084d690a721d4429519d90361eda3e1c7c3112e46728f6c41307f147ae3968c76a39b127c8e651e9807243528f3c539004d21de42a8876a3cb06348f1c03d038d1eb6019822b0aa21eb28f0c6dd042d477e02980550565477623b8066a1730e6c85c47bf902a1efa8edc2390425476637c84baa3af012c8684ffb81f6148c0c348058096460a0e6c2950cbe3fec40241c5839a005c0e251d58d3e1c9a8e9c2d301a5474621b84aca39f055415951cd893a19fa8e5c0330f59210e42188970fc6060a405c295102e202a88dc7a722361ea28e4c03d22791f6e44b87daa38f0b441c551238b8a448a8e2c4bb030e41c68388842876b0e6c1da51c3885a25228e0c127026a3aa28dfc1f300d546f63db91bb912e1f0a8dcc1b703f946de1cf83f8a36b0e6c02083b6a36700ac8ba51b19e5e1bc479c4fe584ee3f928d7c94f12b61d6c4ab4847908e21d440f51ad8936135a8d5c6e10e9146a637c85d6a34f00ac0f9808d204e09ba5abcb57168a1d6c5ad51a5840e0fe28d1d02704d5468612382b2a33f1cec1278634a33b1edc033516789b2135c36e86a122cd46461b3919102d10bbe13b836d05dd466e2178bfca333092c0dd51978a4a12ea8cac27705dd464e12585c30425464614e838a88db1aec236518f8cfe44d41d083f8a31b03e413e80d8a31704f426c518986fa09aa8c3c7c3112e46163db918381f6019a8c0c5c70cfd45fe1bf8318a2fb063410b517b8b8608523fcc8150ff145e621a867ea2ef199c390517583e63ffa8b9c237049645c62e190ca9103220432f516f814a006c091516d803a071a8b5c24b0b8644c28b4c7a114a5)) (q (ReplayFast.packedGroup 6 0x91612282490565509e38a84dca84b07b45a554238ad608c42b84ef3844e3bca8f4c3f323d150867328f7d1d7a42de3ec8fef080a42daa0fc653276150762a092d180664b42a0dc0ef004d506613c819523993bce111821f1de5505e0228094a82b0dc41b690e4a8271a6c36549e593ca504c4f3847913d5504e23e847b1835279660589e5090a3042a08c2970d953f562bf8fd4a81f07cc0f68de4a81b089c95c540b87ee194c2f8534b8d124d2aa04c59b1585501e2d1859918554ae601990a3074d429e1fb83ef1fdb1ae435b862e9893017c1e94c3f807a034a61dc26b270a3fca61ccfef1fe527ce95c8fed214d220e4f98883187211ec23b8c3e987330ec2408c489107120c441847d187147fe01e80d701aa09d48ff5405a3be0222a01d403280a308c2d08c2ca80b167c2d18c24a8072cb4597859d165150067b591b31c054ffe3e0808ca7fb4ae46e853fb881a195c21853f9844e19042eb53f7828a14229b1d3630f8d4fd681b8108a46b48d43e253f3825e125c08453f1a03e12e29f7c04f07854fb61258f228fdf09ac3f887ef23763fbc046800101294cce11f9332a7d7049c113808ea7d30fdc08b8218a7cf0bac1768746a7cb00cc9ca50bda17a02429f1c5bd042d4f861fe845d262d211e1d3884709714346022916104a643429efc101050e034a9eec7c90faa02340008096a7b704849ecc021042d4f5e02583c0a7ab04bc9e9c03301154f4605893cf85ca04829e6c87f03854f2e3a587450532198c84553c98c424f1e0f18588a78b075c0fd53c3804e42fc0ee82b28db71b6436d83f8a78302840b453bfa09e412c1dc53bd8f521e9c34b89f4a71700c42a5938aa3970e5c8e553bb86c646529dcc6d10e614ede35186dd232a0a641b5905505254ed630e8746821f043c17753b3a7662cbc595859316514ece9d985a10b3630829d9cc2b0b2a30929d8c5b70be94ebe36b87488a2f124428b53ad8936105c1fc53ab80624ea6115808ca74f000404553a58a961fa241ac399106920b62bc85a70f5e20b29d1c3750e994e861f890b50a0e0dd43a3539f8b6e17c2970c5b725c20fe29a1d34320894e761fb85f2a7371c443d5539987ee135a295c52b246522ae22b88aaa72f00ac9cac135011548ce20b9232a45748ac3da539388824e46097849709714aa62fc85f30db24aa299dd21f09224cea9c7c44b0cfd20d68fd85ad10694e3620c8508a71717547f5808ca71305b4135538784d2026c9c2cfef0fdd0f561ce85390a6a009c1ea83d3082242ca89bc39d226d4e0e7f79364a703006c044537f894e05a29bec02f24114dee3e7881b074d4de62db8634a6ef0ed41e8844b08d54d563539354a52b170c94a51ff815e0aca418d1ff10614dd60058068a00300bc8005373888e4d3a9b8c02d242d404680881a4a6df00bc223932b108e0e9a9aec7bf00d140069ae9000a6db00240325335894a4cd29b5c4a509464cf29b4c86f10614d9e01a855107554d960278401012d20d64148834a6c7407499551218fb244840855361901a0b7a9afd32b108221143ec881d0212000c1d3535d8f6e154440d83a8a6b71014027845d26b313ac42b93578fae4b8a9aac1bf05254bb607d92eca6a713ac22d83d0a26f104c89b5351847e026a9a7d34f074d401e2039006a69f211c90f534d8de2149425f534b857a1b0a9a4c14502114d1e26c84d70d421b6433f534588820e9a1b7c6e306de1d1a9a1c36d02414d0641f882aa67f12ac254933d8aba158c33f533ba03a0faa99cd21f25c64cde3eb884aa66b171c1fc53338292101c04d861310ee1f52998c47307814cbe0a4919ea5db0114976532d892e4cae223915ea65315447fc5327806e114c8a480d501b61a9c0808292a64b117427553238f960242990c0f308dd3fe62d68ff8a63f0ed435285370896460290ac497260214643ec9214a63b1a7c2b6531b8936405a98cc40310114c5e0938499029a13ac42788510fb620a4084800907814abe9578090a62b04d495d5313889a4aaa942c18d2509468612191a0a62311dc0c0415d82ba057c159530f887611b2986c13d01620482985d1f71009485e402804b07fa485a984c49b09a947de3db91bb23ed4c1e0598463087d4c160d88026a6070a640b25301829a126408452ff80b2016c15951fb87fe47ea8e7c157239d4bf61ce9016a5f74aac1fc52f98b560fe297bc045230d48a624b81492452042295dc39925754bd600e81c8a5e744d480252f188824272977d1bd100947b61ce91eca5db053c28e92e325d70604974c7e50fa54b9e3da8fef25c5445609e9114a5cb03fc15952e3880a053c04b52e1874249da96fc04f0802052409392dd812e3fc404552db8e2e115426d52d98b6e401296bc2cd02054b5607d9166a5a700cc2a492d1a55e022a967c5c320094b36109821703ae4b2e1b582508f9b1f3403452c9843e0232963c5ab04314b160ca853ea5874ab47f952c188ba4aca95fc45d0af2303295ec2d103f54aee223909ca57310140a9809aa56f02c406981ab004d4ad606986a901a94ace1ff8579077d4a9e019821f254d4ac604692afa12e0ea2956c7cf23760232955c5bb255316e433f51eb8d8247aa953d0a324914a9606980d525471aa414952a1832a15c294fc3c3047215dc319529d9052211294dc7c520fa475a94cd1cd0cfe) (q (ReplayFast.packedGroup 6 0x4db2387c38300564b243e2907d0f921fac1bc83530472087c0f582f11ab2355410882150312170c0d281a11f121a4c13e8281047652843fd817d1006011c03243459eea1fcc01580630c760a2c01e818d0396070c0f48f83068a049409d808b1d7a1f043e287d920fa500488982dd042e08442e185c50472196c2b5826d0e1e5392889c39d092e0434a5d80ab1cca41be02e8026868b00f40c6828b038607a40e58f7500564f4475e812f092e022c3e087c50fb241f41a282dd021a02ac004911301a50d161a2834b0f3241ba3f9c02b0fe246eca7887f31eea0234045821b044604940978f351d7a52f4a4147f3a9f653c401587f1237602341118f350116049410d87f320fa018c1458f83280253f438a94f7069553f61ce865b081243c2a7dc02b0fe246ec04584a129e953e626c84d707f21c6c384844d223153de17294f5824e3af2a79c5290a19535e11194d7012153c63f891bb00564b2477f54efa42608fca7554ed85ca3cd28cfc405233d53ae9c28268a9d319fc89a83a12759539e20386571f1153961bc8346a9c70fd431c54b386fe52caa70c2d703f1537e83e9154a9bb170c31c46158c2a0262a6dc04f23f5536607c8186a9af049409681391d7a43a47ba54d587ea009a915d22b00cd534e26680daa9a34ad422c80d4a99f0a2c1a654cd86f2060aa65c76317b945b6009916c8c2b1f5443b8614a99300742b783d287870ffc1e154c78b0e1634339912322760a9c2539194a98b15dc2bc8f6b298710241ee805707a5530629a8586a97f5234a5ec2e501620fdc09054bb892e052408554b980963ffc91b91faa96f08fca5ad029011d52ce37a8318a96305240c187e30fc21f6c7f7809b012a0f940048108a95f04dc89954ad8516070aa55d4ab0436087c8298efea9570234047803102723bfc79a94a9845e414aa53c13b0f7152960fa818b0385528e05780ff01b152861a383450dd60494a4fc4bb293b407c047549b846a16f4a4154998aca157c33f5497857a0a0aa4ac40907c1524e37c85ad217915f60e885330af9524619c8724a91f106c02e857f07a552361728214a24f12ac174912693df10044f74837846245f22dac5ad0b6a20da94fc04f1fde209494f8098a9170df41375357a1ea013c9ab882ea91304ac0845487826e146424891d8a90b04cc04853f787b20eca9a9c491109a3fbc28c92e3029e010c9a949ef904a3fbc02789ef012e116c9fb5483831a0b9410b548187ee177c26d43c380960f0aa3fc227011951f699a867ea8f70e14a2854798aba158c8e684d4a3df04948f7547783de208c3df806aa1bb089c86e5475805604d49855473826a4dbaa38c3d128df10d4a36c0f308d551ae1ec83b4a8d304d4a33c4bb249b493442553f18a5a19642184845a7e202421d2c845103a0e92a32d0a10115518e38985f8a8c304d4a2fd3f1011d1cbe368872ea82b50540b4545d82b2048aa2dc04b00cd01260248802a8b3008400b80d896ff2e2c2418b7ea8af06340e55455a27a08daa29c02f25a951462938186a8930da4a2441cd8a660732a27c12727a5513602e841507a15126169838ea88f03ac236544585520a640815443884a0f428d2c3911509459e0cd819d063501e638b870d22ce38bc8d2944300f21a7c34b9444a24f449c0905445810610bca225167a34a130ca2180f900f21c6c38b870d0d461a7c0319166a34b1c6c386869f0e2e1a8c03c9443288e4692a1cc01325e9469671780f91ec250e4015813301221f1c3f29167093612847e48ee7029a51228b3cf61026638bc015943901221f1483e91a522ce3a428d2c02b1ec250e409980910f8e1f943e2907d081e0df40bf814500d6019c0f5804300963ca40528fa9038a0e748d2544986fa05faa23d44300f21c6c38b870d0d461a7c34b8083288a45247c580f91ec204cca1c803301221f243e087c50fee209440e94471f525134a2480a71d21513609980330122512e3e387e506fa061aa24c39d0c7601bc041851d1f92109c24d83d307f20df4135861b047e3f42a23c0331ec20e9c05383911d220df4027840126622f5aa22d4031f9d510e35186a101ae1c5c386869f024a510c79491491f164b442a68fcea88701e435186a10d3e00f406c943f80420722a1cc21b0452071479440798e361c5c38686a30d421a7ca1c8078a86f10044f740798dd650dc717808500f20ee47c5943f024a035aa20c23f04d150fe019808b0f92204c3fb81e91ec2029c748822306fa0c6413382dd047208fc87b8fd0a86f45247c5802f286e1edc8dd943ea86f03eca1b543f81ae50f6092808aa8731c6c38b870d0d3e0204a1c91491f1550ee03687c4a8733d840999438a33f054c8cf543981f238bca1b87b7237600bc045543783d201aaa1ac229012150ce38e871b0ad550c60a080d6a85f1334a03c6a10e3d2dce27e83750e952da65b48e411c9215247254b6996d215342a88e8896d339942a58e62819b0a9c1c940bd819a02f40134b5f88d6220a188d201061b01041dd4301861a0c441808bbe948b2d7c5b08a4505e629225b0cb5f05ee0bf45b04b67a80e2cbc2cb8b2a96bf291c5af830916cd2d96a178b7316ca0bcc5b4542fa85e2d9c17f8b60a85f0be41858b5ea85b07cc59b542b9fca18d25eacbd717ba11e45ea40e981d203940135429805e019a124c0330119) (ReplayFast.packedGroup 6 0x4ea609594b0a6db00cc9d4909726cd4be61b993aea3ef125ca4490a1011d4576015804523ee01a234ec59f25a10b3e34e82cea0ef41dc08442cf859e1b2a87fc2cf0d3a0a4a879c401253d204640887c6a0ef0f9404b4bab8e2617d23f3d07d00c91f5638e85f48c2b0e741cf9446821f1e0484440498092380c9b6809317563e2c1c286151efa053c28f810f1d7a049c0c194210fc1043e30a8f7d17563e2c28f810f0fce10bc3ea47e7821e18547be814f17563e2ca3883850c760b943f393cf043e3bfca4187f587ee44823f3c239047e08542e18f888fab2eac7c583851e6a0e441118b6e821f18547be814f17563e2c28f83850c76086c3f78239047e3e243ea8f35072243dc09982ed085e2a240878aee8fab3e0c10d8bab1f160e1431d82e5045e439477f80210312005c01881ed04de1fc43fa91bb0fce1f9404881a1030a049487f46159756196c3ea8ebd17563e2c1c285c3024e185410d821f1dfe414c11c8527296118563ea8ebd0c2a049c5d58f8b070a023c3e387e522b91f5630a840b17563e2c1c280491c0618ec253842d20ee170c967839d003e00640128f6b0802013c04b87d50fa61fdc3f292f904d609bc11c81e921e6022417280f91e6a04cc0bf52f98436088ca768216a0ef2eac32d4615a0ee3dac027840102923af4253814508164be4217850d0c4a185297cd0771ed6013c20081491d7a129c0a2840b17563e2c1c2842f0a1a185496790f305ca0e44293894e8c2b1cac5d5863b1f124f9c11f81230c2a008c97c507782923af425381450816024c5d58f8b070a0124701839d0a4e52ec9678f89047e10bc99a850d20ee2e9aa5dc40b07ba015c1e984a70c4252841b9842f0a192eae0248e03014e109c2168e65175652ec7b5805707a64f2489d94bd0292053c75e84a71ef952f632b80491c06029c5d58427085a52ec7b594c900ae0f4c9e4853b29420dac10b821b1f12399411f94e71f0618ec9c393cf03da0df477f822f1e6952ee32b80491c06029c7c48e6529ce3e0ca6294ba9757195c7c480491c06029c73294e71f0653145d58f6b297740243e8882927dd2eae21684270092380c02b83d107a60e7432b8f89014e399411f94e7085e3e0ca62863b1aae356c5d5851d0a463df47ba846309364be499986131d7a21cc43c91bb0fae0fe404c809b0a7600040a2934729ae04fc79a4bab885a012470186571f12029c732823f085e2eaaa5bc26f204e023aa55c69b0ae952860f18250a917424c8fd54718092380c202936c90af1f5c42b540185ae0aca9e8c33707214f3e04d938504d54db60538e64a64b124499251a7826a023a816c039050a07dc0e14b3184d20afc1354b0584463cd23f9c03125911a5610d90ec858312849e740498fe618ec7c181f300923cd4111948a809300ac7c181f3009210342048f8929723daa024c049234e0b0438a86948583469c217863b0fe63bfc160806303fa10b47c181f300562c147b594b9164e2cc47c4876f0cae3e2a582c04926da2c148d3842d205a4f4434ac6951f154f461ce83f9093608e432b8f89299208fc10c8e650656017426e947101494db602483f70b86196c297934982821362582d1a71dfe087c03181fd085a3e0c0f98b04a34f40b411c8f8303e60124015818d045e084410983f70b8617147c4865b297208fc38a852f1ed6399426c84d500ba0c9c821842d038a3f6c1e9502d80921fcc31d8f8303e609b41bc82690436087c77f902d1cca43b432d87150282533a816c7f31f0607cc31d826d205a3e2432b83851f15444e38d867ea05b01147c181f300561f363e692129ab3126c20594f29aab049c04546958fe618ec77f838505810d4e14581c4868b0acc8d082e304210b060f5821f04dd01267c1863b00923cd4111837d234d02b6172811a80933dd41a2804903d608bc77f40498fe6086c31d826904de0d4c11c90df0f8e40743e2907d0f821f643e487eb05e200ac6ac8d55045e3bfc024911322423af40978497205a086487283f11f1252dc11d8e65015a0194021800926920292056c4970fb20b0405688030ff6037c0d0800f02e2042206fc2810d2a1a3c25e40ad815a037c084512182764f42889c2f1005635646aa80210312005c3f481a104fa0adc34982810ff6011c03280f92226034c24b813b1d7901261178eff04360bc40158d591aaa0fdc247902d043200840c480170fd2068413e82b70d260a043fd911300ca011e0238048a22703e406980d9024a11040be945ea05b00ac16e82e51d7a04bc889470f8a26517a1a2cf750056018c31d834507ee52848908f6b00961c3c8168eff29063af40978f83011646f4a00470fa9421fcc015863b0472414c10994ab1dfe00840c480170f921f1410f87eb20fa09bc0d080650e1e43fa890c48f07ee0fcc1f7936d0472448410a948d2956399416e8ebd0f8204bca5d536da94200ac31d936d205a007402e8eff042e3994a4182dd1d7a04bc04587c129771f64a5d54a183d207ac77f828b007a44329b6c02b0c7640b477f803d031a520c10b80271d7a0b74055812f28ca0432890c05d005602940a2936d025e022c89087c0a6db523475e43459eea1fcc31d83451dfe10b40f5821f205a09bc38793d11d7a04bc525470f80564b243e2907d0f821f640f5812502763af424b870f05ba444e085810d02e2)))) (q (q (ReplayFast.packedGroup 6 0x50a617293d902354fbe42684ee88cb03ac23294d0a6531a9c2b55081a10218ba8f7c6c11821457e01b839d0162532401350e98a6a3f6a056c0b101593d8601e94ac9ebb47cc8f793d29eaf19642fa4f4f827a43a27a2c3db21a53ce61ef90d29deb4cd48284eb38c96175272dc04b285137e611093289a7f128409f84da9a7b16f4171821480f301e46fc8e5b1e720f7ca848e5b1e7201e46fc83df2a023acc20590d300760ed41cd8d3f1a7a04d4a7f87c90f8e21bc80e95031dea457c7b0936b202d3ace03c8df91cb63ce401d83df076a11047ab8eb31e9e04d490f884b0f9653fa759c0791bf2396c8818f389cb701e46fc8d3f006650f4a458e5b1eba4f940458f4f024a049c01b8eb30162128408e812106da3d8c7ab8169080a0a7407380f126ae02249528f45073a4ada7b1c40b0a52226a7aed48b1cb600cc7ae87c10f8a3fbc412881d2a723d14200804f1fe60ea49f792e323f608e42a485771eae3d8c7b0840b0caa16dc319553988120e743e2881d00663d741d491f30a92111c7b08f4f263650f403c8df900ae10241e895391dea34fc85988aeaa731f1440e803324923d72a45c079014e37e2a1ed48b00f237e41ee8f45006605140538e5b25be053c7598f572a72129c41190450f9650f2a45c0791bf20f747a2948b1d6654e440c8fef014e4d9472d553b8a3a11741fe84eaaa7302c403c8df9006e00cc7ae8d3f1a7a49241d491f31dea152422084471ec23d3c09e84a101b6035439484d702420b3407f852906da0acc0b4824320a9522e03c8df907ba3d1401992df2a714026027840129164022a9cc0a71cb554ce16d908a90cf15e4433551188120f428eec41107f10f068ee83c0a973111c90f541788825032940d43b0119490e05d8026a32b130c1fc500588824ae203cd0051e7200bc03c8f61232a086c04687c5103a40947ae51f588b6122a8f2c04525c5465603c8f61200a3ce40179195011a1f1440e907d200a3ce401780fb0f5a0ea40358ef50a8247928cac079044e3d8203cc0791eb9046624884ba80f3401479c8079254e3bd203cc5bd00f2401479c802f1a7e34f41189055106e17cc2fa823906d6150434f855f0dba0ea49688723239a19fc8ca8819024a0e7c05b8fef023a0fe40a2840f282e396a03cc079200a3ce4017863b2a663d740f992a729723bd47a2839d0812490c815821b0b7a063410b905506d604641fc8e5b0dce4a04a884119873a01741fc86e7232a04648fa55339ec2401479c802f044e02343e2881d2a7254cc7a75539a00a4df479c55339ec2401479c802f044e02343e080790b5a0e5ca99848f093620242018f56aa67401479c8f61044e4ae42208079005e02342d6863b0f9221bc2eb86eb085e135203cd0051e723d8c03c86551eba3d84904c227112d01e67b1840d200a3ce40178d3f1a7a54cc7b085b72412208c3e5808b011a4e5c093821b1e9e3acc9d8870500f21284a9bc3f922330e7c88c5209aa663d842db840d200a3ce401783a90a8217cc2f8821b011a1f1483e80fb241220140358f4f1e8a01e41ce86c507f24eb47ae84c31eae16842cf851d18bd54d60f994dfa9be1f12a99d0051e72089c44b8f5ca5cf01149739182a6bb07cc9ae9024aa631a6c362552f87d21752a96d0f30f6948c61cd90f0a00b00ac8028f6128fe1f1483e9230aa5715047fc55299ff2150494751bd805646cc8de947eaa4f0e6424883fd1011549627e8748aa471cac3175231a2ae3d72802d2311e8a40147ab9523105e1efc8d98f5caa4748c47a29521809643ba802d0051e9e54661cd849b0816405a802d5211eae3d7480295191ec5401601592311e8a0e6c2db90051d6604bc04587c520fa46caa90d2311e8a012c7ae90ef105e1efc8d95519805648c47a2923b83e652e2918d519081248c491d839b0b7a17cc2fa85630db61c8a91dd23107b21024a8c839b1a7e34f432a94c90b7a085c1fc821306d61b9c8ca84a9267a48ec1d9551d8b7a084a918c3d908120e6c10d951d0c7619542f585e11eba3d8ca6483b700260fe48158239047e086472d80a527d248c2a8fc40526a554761cd84092a320f642de83f9091e3d3c2188513043604d4a2f84412a3700fca355519a292546469f8d3d0ac6157495591cd08124a4aa8cc39b093a545e2049016aa2b00ec1ed83b4aa270f642184117822e48c2808d01107514d660a784050a3212449ac55119e9e54369cb87c520fa5432a87c0b10245543601592d4aa1711048f9535da6ba208aa83c43508d14c662489318a59316b431e85d4a48f491c046515f80620f7c86985412a020e6c96487c90f8e21bc80e8ff91ec61034a83915f2a1342e47a7515f87be00ec1da8441026a457aa83cff91ec6541624790f0aa0711042a0928b1ec23d7432585d507d2457aa80c227043e3d849458ef4a9ff4f949cb91a71e7237e4113821f07be434c7b085671de9203e10f80908c6f0d7436a82df101e1cc2318c63707e218c20b3d4cf02ce4d2aa7ec0b10235481e1ce8061240d43be1fe90eea9f71a2c36985cb0df553de3498280a9e704cc8e054f183a6180c2bd54ed8d0a1684a73c2c50d8541664069058a9cb1a0c2d186c2a9af1a3c14054cf8d1209faa62c2c9297b1a8c14954bb8f2e0b5484454898d2e1b12a38c3730e9550863ab87338da21cca9e7d0390391) (ReplayFast.packedGroup 6 0x5a3695d8f08ad1709d413c81c2858304fc1605689826604d46f7512d807a574400e805922595a1e375831aad0b201478454538f8a41f4a29561d84ea58727b1c4a11ec55a0e7a78145245703ec9155681a84e3c92b3fc32101a559f6839808aacf7134c393567984ee09e410c53bda4c24ef44fa86630e9921b62d685490c7a21b2b3bc6eb212d579e37995e6aceb21fc0e4567387d6407425e56718cea1c7ab37c329042d59b66568cab056559ae2d6863d0ba548ae022922aacd30a2cafc56678042005c06d5665888e3e5ab31c4911be157e6afc8f60acc3126c4f75235a46a0242af3c63f2bcd4ac62a092b0acbf556c091565d895619fab2dc7d1105243d29abc13926ad596622392b89ebb46ec40d8f5cacaf14bc9fd565580ba0f42b29c135232d5946093814d2b3d465e3789196a12f00cc26a84d90882049484b564f894204fc26c564d8dd612c43d58379030d564e1459592ac970f747d143c180960f02b24d4811add460610c912323014c262949308ac8f049ca0e40dd80160372b22cfe51139590e0f5943b0fe5590628e8b12a62311cc988563f844e472ab1ec127030158ee1fb843f226958e609a81198a3204628c4c239231158de0a084dcac6b049caaf8ea0a84f0504a1350238b5a18f48115633803658c600980d8a8cb049ca32961eac5f1f2c3f9562d870a061ab15c3a1031e009ab14c51f2c4f0e140c2562585ca08daa81c64d2a052aee2d08abaac47078c2c656218942048ab0fc127260117f62fe84e8914322843985029a05251fa2dac21f1e1516ce2d985b4ac3b0b24159561b84ee09e487256198b5a585e201956cac2b02cc22c561388b60514a5656118512035ab07c2250df2176a098c6f9026212eab06cfe521ed582e3c39056ac130d341028348ac0f0d941c656058012460ab01c5ad2631580637584dcabff05147a755fd8d4a1162afdc2e70cfd043616e810cabf3008461f53758b5a0ffc40448338b5a0ffc4195011805e406c2a8822103d6208c80887bf26e957de3d08390ab43568427655f586d21d2aa74c7010e1a53a2af9d2c50cfd57c641187bf22a957be0c7853eabdb0514085477b870a1cb43bd55eb814218c2af4c2590309579e2d685d6a40b089437c8137240957960e4802101b5578e06d8021039557862a09456a90722044318884850b0634117828503951fd63fa9482a9bb106c35b86b904965372ae9c5ad0c82574aaefc37d025256acaeec48102fd56ee08095baabb70cf40e455d990de176aaebc367066e0e2aaeac0b5004d574e01a8551044221b2ae8c27504f20722ae7c27b04ea0362ae6c00327e5572e2d585d6a42b000c90a55c984ea09e4334867b0ad60722ae3c03701fe02bc06a55c588ba0efaae1c2a702c907de0fb81f50565570609d80acab7f115433f55bd82760482589c45d2b2d095612f8255162556ee1448c3eab7308948c455b5831a56d28fdc82523f556de01380af234104560768114ab6b08bc7b055b3829a56aaad8c14109ad56be11790eca6bf111c24b812b26bd483613581452419515e1179456ab5b0a2ca1855ab825244caad4c24f223d520620a9480ab4f1ce441c51a9844a46a2ad2d0b3004d568e08b8218ab431cac41c50ada15a176aacfc3850a3e060aacec01721c9566e0c682e52b3308bc1085597829a126427550ad84de42b43f855958e5a2ffaac9c0b1027630faa87c4a72a1d56462a882210ba9563e9a383f8ab1b42cc457558b86ce0e2a08ac36d022a0592ac4c38504dd41c609b8519290e41c489955878266060a986c4a12619561629295838702060aac0c051007242faabfc05100ba0f82982c1c1260955f6a878142aaf700cc0979579203e0242abcc497025e12eaabbc3f70be9520635c86bb00ba0f5a8e0c5f9290217da3dcc125026647043dc8f46aaeb10d422c50978122425c1d35573892e12446e75571826a487aab7c5f107ee13529ebc3ff27ad55b624c8808aad712640a6810aaad309ec13b8120aacf16f42f853498a52126c9a448118122204418b5565831a4902ab1c7c7203a52e21e1c579078555860a084daaabf1284890555d816204ec01e828b01b5556e255927aa483085c9208212aab3072c9db85f6aaaf05647a754298b7a50a2a2bc03d0516515aaaac6c10919554e00c8025038555463538292aa9f198c3398570aa9b1aec07982b2aa9717cc2b8869f0be9524e09a92d088cb03bc2325011806a40429abc22d29250f5633683d4a45304ac914523f87ee48fa95bc03d256d4c5e1fe9316a3ef04bc8fb4b6188024d5a180c30116c14e2e115938aa42b04ac90a5549805e460a4fbc64113ed059e15e8166a9cb1d94a7250f5880243d2a42c02b29094f7e01b93dea7830dc49e05249806a4922aa3c02d2491224632b88909a7b08cc69e54f18b2253c2a51c0372945533e15e94cea94b00e4a52542186ae50822bec5950af9525e3449496a7e3102c9f85483845e520a7eac4131fa94ede19493b6910b165444250d78832435aa62c335298920de2de8836a58b1714962554581d6426a859c6bb2165550e34c86c6aa830fc42fa553f8caa17d2a9ec39d07f154e60738168a5e30e5c978551788220e7498d55098e221362a81c38504d5540638e85f6a9ff190430954d18b7a17d2a56c49109d5522e1ce9516a87b04d49b1d36327c9)) (q (ReplayFast.packedGroup 6 0xf64015947f044e3bf43e492b9212e21bc22086eb260e22549fc864d1e4653a4792574987b24dbc77e532b8c760f8c79083e707ca029c2168de3044e437c3e4886f0baa15049958f1128e64a3c77e532b8c76029c6f183e31e42225437582272e924c22977cf0907c63c840538de325c300ac977947e87c70fec6918d1f26563c241fe83ff1e323c8c2db8655014e378ca3a8f1109365c94b9a852925c22e4c77e85ef04360f8a995d7531e32100c791865523da16dc1f28d231a3e029c6f192fd1d3e128425484ab1e2204d49cb87c7203a046437585f1267a4cac77e5753873a0fecba9931b1e215d4e09a80a71bc64e5c07d914d0f8e3bf43f283d92c5a4fc479257518a0618d2ba7d36b25255816abc884110961f643e59733000600ac9f98de3014e05247245345a68a5d429b0cf110e3a4c229a2c1271ff65d3c3e2907d2c094bf67fd82f1024e17240a6849925fa55ac98080032e9e1f143e3881d0fca4074acf8f25268a3c4428c84b90976060c369868d06f61bec9b08898a68b348c68f927f0a5e3bf49a29426ae9f348c68f93d32e663bf493f8f10a5fb049c3ec87e1014e45446f14ffb9de23fec78c907b2ea64284ba74ffb9de2049c97e8f1120f60df4ba987c7014e1f947fd8de2a5fb126c778840f20f65d4c3e2907d2ea200ac40292fd1e115d56093840f07364c6c7fd8f10aea75214ba8c0a71bc55d3e093930100060244ba6c7c70fca5d2e28e95b2ae93110422992b91df95d1e0158090ae8b077c29e858aab6f05249b25203811e1f243e3886f203a480c2ec53d5831a56da222c12f072e4f5484e844525a15d0e3ce908a80ff03ac1e48103261e162c03b807f03be009aba0c6c50d9a199414d8588a9071ac42999482ae7f10b42fa50d5816256ec3378a77206a00e48ef90d5019e03fc15981f70316072401386a522314356058866f14ee40d495a911921a919be330866e94ef19f43348458948b159c79c4301948a0c0453b8a7105ea29ca53bc30705f629dab9ed73d2e7e2fc43b08c66ae7f1d7c3bb8c02ae7b1dcc3b8875917e95cee01e828b03955ce62dc853eae6f1bc4861573587364eb297ac03925ea022216fc6d505bd13ee27d84f307f15cce097808aac5b1494b1657318d36422ab97c05d082a0f4ab96c7db02115cae334867d04ea09ec22c80daae53105c88e572784f209ec1ce906eae4b16dc9d65723847208fcb8e57218bd64f8ab3cc5bd2cf1586e11c961aae3f09e413b9294ae3b09e413b90e51b4d5c6e11a8346ae331d343d14cf184ee04d40938d2d261a33c2b8bc21b27c55c5611993e384f209dc9f15705852e0a9413a827b2e095c4e1be890cae230a8c150827904ee084410b85c304a15c3eb87817302d62a22b87c9db02de26cab86d3852b7112f61f484bcac4304cc047556984ee09ecb10510184ee09ec67d91011b294dfe15082a504ee09ec08d937f2ad14e0e9c187c0ae1708e48725709807e009a90ec27904f60e7490e5701873a015cb80405180a25b52b83ca8f05fe29dab81c13f2e0501ce039807b217d5c1608180d2ae071284ab45701806e42fab7fc0d5059a036ab7ec117223d598e0938ec2ab4b017420a839d2b495956b318deeab7b049cade55a5acaa5324ad252278a82489c26a477f8d821dfab7dc7e1030156f63ec961700224c02174c0b105d256f2b6dc1372db5579e11695e6a3eb15dc2cd91f507ad5be692884daadef14ec2c445b3a03e12fa222c7c10d2211142d98808adeb0b74abe56f3ab6a37aa436c86d204600048fdd1fb10d15bc60938eb6addf02cc06d527f8736050438e90b908a6452493f83ef09b5083e012820eaddb05640524b9197221f129c6c4a702b24e321d3c71d074d5bae388956eadd316f494956e788324c6ab72c2dd02455b8e415885309d15b86253815902395b7e0ac950eadbb02c4ade483587fe20d2991d32310e145fe379917eadb71be425f56d98cce11aab6bc4790b515b561cd803b217d50d60189434ada7147422e8c44a3fb47f44204b0b8a962c2ab68c909033a244ab67c6750e415b365b18b09033a2e1ab65c0eb08dd5b2618f8120ad5311740a69597093204a4428c84f10a21f6c41496a90211552e2a68fb497270e841fa954a90cf15344334b91903a0eaa585cb911616166c5c956c78a3a4f82b4dc1352d355b160938ed4ad87039c95251c19b4e36a415943a7806646ec40d808b07520e9c09291c08f7304d43dc56c18ae21a9c3529458ad7f13e423551138e2a593a384c70922255af609a81331ca55aee22680b301a9578e14595e2ad7304d40938dcc96cf2d9c6168c290b362cb2af1c03d2bc55ade35284590cf215c2b5ac6eb26115ace09381331d5d5ac69bf8120ad5f0cf406c537b88824dea81bc149206e4fcab56c133026a3d2aaf1c3a9074e150422095e2ad5714a47ae551180ae0f74a8851c18a8211048e056a9801243ba9e1d3c303c20acab53c139229950762fc9577283a1362b52c2e502455a8e8f09240aa7b120c3bf5495a92a54f41f05661881614a4b304c4b88ba146c3968c4aad43332c666867ead3f0fdc26d569d83220862a0ec125283946b629491acad37049c7695699826a4532b4bc401080a3cf2b4ac4a722415a4e3df91828cdf19bc22c53b78b7a035c9db82170042005c06a569186d218d2b47c36d02d1) (q (ReplayFast.packedGroup 6 0x31ea417c7730eba20ba5c8c7590ea22ff2417c76918f113ae3a8875b17e51116152867d08d50f8e1689606878300cc5c88090874f00cc92783aa813353ac04c409787820e9c78880971dfa1f1440e920a8783025c77e83a727ca3c4204bc3c11c92025c78c83e309d6347c6f1844507b23c2487a8827105e46ec3df87d721a20232222c3a71e220f0472480971e3200fc2224d1f874e3c4404b8f19078239241ef803b088913ae1d38f110782392404b8f19005200ac6f183df088b0ed42209036874f0e9c019802b2d263bf21d3c0971e320f04724814f07c60e9c9158de2874f025c78c83c11c92053c2228b610a3a3c241ce840900ae0f4422d84eb074e4372275c0971e320f8c3e7884f26a213aca828f22874f11148dd9117011a3c8410d83a720f511161e08e49012e3c6468f8de307ba111268fc3c10a7b018c05443c187823bf40538de30056025c78c92171e120f6429e8f2128fe1f1c80e94e88a7b025c1e08efd014e378c0158f19242e3c241ec944d2166017420783d30736348c68f92fd1d3e00fc1da80272b4a115c227853d2cba47b21e0cef1026a3c44093813307823a7a778c0971e324f4c3e3901d1de252e47884ef1a7a61f043ec8397014e378c01580971e320f8c9788ef10a264a7c74f956d0a264a7c74f80971e32147c980956b1e4a4d1416e94271e4216b4791824b22e645ea778d3d30f8e1f940538de3012e3c64778852f1e4a0e148874ef1a5e24f4c3e387e5012e3c6494f8e9f2b665944b408ef0a53f128409e84d68c5318a40f196f6a06f55c409a9339109600047fdc7cb27290ba625582e89a3b3d141ed805707aa4caa222cb611e110f06aaf8ef0820f00ec86983b50d4a4fb204bc09707823bf204bc1071bc6029c72480971e42089c1f1803b07be3ce41da86a50ada14d4a618f09009e111404c87cf2376445c8d38f10888b041c6f183df0736029c724840b012e3c8411f8f2321e2210c24d84448783041c6f180a71c92025c7908227006602343e287c7103a1f941e044459e220f9479243c1a3e611042238f11093614a426b95b1027a3bc474f81492bbd041e04b8f21044e0f8c86f802b0f921f043e287c70f96204c412907d103a1f942228efd072e102c9be92b91e2211041e0849b0a524c2426b95b11e121bac092813d1de20e7474f95df06fa0fe418c85ab020e20ea222c0971e42089c86f87c520fa00acb4280630152025c790822721be1f1483e802b1ff61f1c3f287c910de5134b97846301f61114a948f22888b025c7908d231a3e15fc4218f2507ca0e142938f11030e126c2949735024a4d1a04bc0971d3e347478884451dfa58143e387e50f8a41f43e087d91fde0f8c81b8e49014e378c0158ffb27e23c941c297549ff70f64b424d1d888a546477e44458066025c74f96050f8a20742228f230b6e195468e8e491ff60ea42a085f30be2086c375871d0e263c4479285252af534762228f230caa102c04b8e9f2c0a1f043ec8fef07c634746f190372b6e3c4478485291a430f742184d1d888a3c8c32a85b7081658143e2881d0f820f8c94f8f09073a5c949be8f10888b58143e08fef012e3a7cb278de30f8a20741f18d1d1a4247cc220932f1c923fec2229360ac9f0f8c0538e4902924d42892d57d2249025e2539121094e58143e487f7012e3924b6f8159083216f4778929307f2007c0528239040a41ec5c9837d0c7609aa04bc5bd23ba3c240278096a3bb129c1ce91dc812f58143e08fef07c6025c0a28f4f1e22129c82281250b7a593c77e840b07f20e74b46564f894e102c9495605ad563c448d396051d3e129c890907aac0b5aac788964f00663bf42919749000600041f18d231a3e48a4b028e490dd610642de974f0bed5d26b558f110436469ab55d64f2d5600cc77e56abac9e00acb49d1031bc5594e7f79006ac9f022c092964f272a3c42b27c40b1a46347c24d852909ae1364350870522324c6aad8c5292b61111624b8444ab43004c030925b076d51ce2de93ed8b8a15b28d4c5ad0c8246a2977c1590a19453e9be802f008a5a4c4115099a1325cd288bc227011a00cc86ed0b91df92256389941e87cb089c8d387c90f8e21bc80e921b07d2594a1f1c3e31c92101c7918895080a3c644218f25070a4374788852508023c241ce83fb259e170c74f814902560f94a588f210472195421884fb0c69210e29693fa87cb0f9429283851086465a86ec3e31c921004784839d080e3c8c20291171e3122561f18e4908023c241ee8de307b23bf40178045080a3c641f2918328e61edc788849b2d550f8e1f283e31e424bbc44a8f1927da029c88f8de3028a00ac113947f0f8e1f9486e83d908563bf48a792b928e6049409384411e22135c2508e9ea1bb225478c92ef27da0f8c79080a71bc600aca3f87c1109a447c0a284031e460f94a26845b21ba144c21795a0a1bb225478c83e31e42029c6f1802b28fe1f1c3f287c910de089c2018f2307f60f9c21893fb0c763c9486e86f3243659443758ef11e22593c74f55158a264feaa74d0b9007e3c44a3584412ae14fb644a8f1908064fb288bc3fb222d4cae7a292212a29225644a8f1126564bbc1f18f2107f60f9c1f280a71bc604d49cb82272e921f24218886f0a5a486c7924895a6564bbc1f18f2107f60f9c6918d1f093614a405384311bc6) (ReplayFast.packedGroup 6 0x7cc0c68041043600ac1cd8d391a6e499402287b51fde401c7ff8f5f1e82103487885c31dea51aa394c89b1e6a0e6c69c8d3700760f7c79c83b50d4a1ca410d8ef30ac206347578f5f081a43c42e18ef5886e085c373867e8e53226c79a803b07be0ed42208d391a6e029c72c839b0e523abc7af840d1dea3d045b090f10b86017cb9a848f1e964276291945e9deb34e444d8f351a6e3abc7af840d00760f7c1da8f390d4a0e6c02b94c307a214d421a932b0cfe22bc99a90b29d5f3d6444d8f3500760f7c1da8f390d4a34e469b80a71cb20e6c2fd90091e82102402b94c307a214d4874843521923bd433f489b872e00cc44d8eaf2d664f4c84e87c10f8a111c83e8f4b21d63d041ce840922ba396485b92d500be37d4294849b07ba530c21883f90c7615dc2d5861b26663d7a8aec89b2d664f4c3e2907d014e37d407d91bf1eb143ae44d96b327a61f1483e8eaf00664b7c4028e59014e37d244dcd3922ba0494b5684a1261a491c94f889b0882103c20491f31cb23d048758818a48f4574b56852f00f20e441c291590c9e3d628aec39727a642743e38441088e1f947a5929f1e9e14a4297814500be567c03c50d581624d0c86a50eb904a598487a805ea1a74d4c9ac87c1274d3d5639a862e8e5300ec092839b1eaa5accb5693270e524524229930d2b76036c1b691df260941be01992de9fff3fcc873823921d63d7a7aac0b12d653d4e31a862f047215dc9444f518056485a7a3c52d00bd3cf61cc93749e63056c175950e9ddf063c2bf97389d5702cc9004e558b5a4da47fc4df18cf215b22d9c62f210246aa25ec21b2571017e7a884bd1be2017c7a381f30b663cc49538eef007a48247a98eab043616f40c688371eaa3cf41ce840907f21b9c09a924122ba02c48378e549eab37c40158fff026a49d2755c5b31d563cc22d9c4bd1be200ac2d98f5521a63d4c113864b28fe46f43e48f3d10de0f649238041236a0ed42a084412602176a923cf530c9637c40f9805f1e8e3bbc0fe82370a962c34912865700f1434e25e8df103e6434c77794df0fe5434e2d98f550caa16dc25e8df103e600ac945856707b217cc79e821b248d1c3e1c280788b6712f46f8802b0bf6191491d8f3d08120f64a6485b31ea64a2c77790c7047208fc72a85bd223e568c94945b3897a37c4015923b1e7a0f6432282270b5a51fc9c587c91dde21bca9591b4897b3d4402f8f47026a16cc7a984bd07be4b4c79845b380be3d1c09a870f22ee148c79883df007629141da8eef088216cc3f944bd844e1c3c02f8f47026a469c3e487c710de407425e91771e6117662d693f8897b434c01d8541076a176422084bc8e1f3d449788f3107be00ec1da8441014e395486985410736017c7a3813526023d4c5228eef043e07b43f987e90f82002c7f790071eaa103432a90f10862123c387530180be3d1c09a82270de2192c8d380790f9221bc2ea8ff907d23d54a8a945ea5fb191411f90c6a5e3017cb4c8f46a49f0fc42f851838c9e56228bbc447026a4f9429185b29d57017cb2c8f469a6708ac31f85ad2e6d34c6817953122852086229951a903f101c9a8411fa8a64f4a02fcf51023e395402f8eab0292058c093881f1e6200cc9e992d325be1f147a992d11e7a41f42a6839d08123bbc01e92d51be2015c1ee8a1d07a242cc01394c923da19542628430903f047c72a805f1d560524229803f217251ac1ef96971be200ac915411f80be3aac093811f1e62029c229803f1be251ac015930b1e79047e0538df1023e3d42246c38501f6514208fc05f1d56049c076d53527a502de310903080bf04f425080ed1caa103c699930d113614bc03c85131e9e051405b8f310066017c79e80a71be2012c07d91830f761f94b1340ed80be3cf405b8f310942024c0768df100663d3c058813d268605140b4936526f6571a076c05f2d2e02dc798802f2d0502de25080b7252603b42e18f5481db03b46f8805f1e7a012c01591830f6a20941e18f5081db128405b92931a6634c401d8f3907be4c7a05bc05f1e7a103c2068e551eaa40247a840b58a6e17a498e405f827a12846988d3301da3cc402f83dd1be23d4407d8409073a405c8788f531eaa40942a48821103e21bc41f966b0dd6136c26c84410a2614bc24686c100f1017e1ce84a108120fe402f81210dca02d202fc40900be006c05b846b07a102d6204805f073a12841fc9177023e0f4c29d80b509ae10d49a340b588120e7429780b4823f006c02e811ea2ef017ca2683d10036047eb478728816b128480b917680bf017c05a83d101e61ca2076c39d094210241fc83d9249e14bc07686e5023e0054009872907a2405c0799177a4a211ac8bb84da823f0f641db946b0d4a14dc9c740ed8942047c0908015003603b49bb524f87b20e7420483f909b2135c35086db089619fc29d9235a9865cbc05451f989f249422dac2270b6945f6117917ca2e745cc7c1864f1f1545ce326864b1f0d445e43f80d2a1bb00c404650d1a9b647e483dc63d0af216b41ff86129e4b410c352867908b13c8e19082169e4300cc91a4f19abb6071a788c6251e130dcc3a34efd8d3e41b42b94c39987221a2778c21f044e3c4a74fc67d08d939261b582169bc7120c4f44d23905e411c68fc82f1a3d2e466919047105e2e42691c7590ec21d4c6004d1f8eda))))) (q (q (q (ReplayFast.packedGroup 6 0x1b4c53e8a2315822a9455e8aa302a228dc0d99345010e2a5a369c2cd019e0d3c9aa835d0d161b545638a7f144a2b2c0a8873114750546369827302a11b5616680cf069e4d541ae86d50e62096c520487b80c6040a398c1b301024d1236ac5cb0c0a0d7c328c8a910f619421aeca8315a229b45548abf15922b3436a86910c0a1cc4453888f29ce28fc0818087153d0c0e9fc95291842031ca298a5106ba088c52880cf27f2308406394532a520d7453c8a5b059a231c181847f149e57dc529825b14522266040810286bb033c5408a4314ae293452c8a4714aa1b4c3a8807906ba22647f494fb1881290e0d19246918f43fc16688c7148645a451481ab248601d40ff516984b6294c3ce839094a3031c610952927f22942540d11121fd2946166950514ca29441298a37010207fa181ca81159a0c0c52a4c41a2d2293a52dca5b14da0c0c5214aa38d0e1a3456648a18daa2ae45318aa3156a2acc51a86870c0a22842d194e6953b29ac563825b14790b863b38755159d05460e786af058a539c445880d1146200c17081510e6528be5178a9c984b309454b4c21a7da0d9c9fc812529fa310243ec87d1841310662083910f361e84a9493f9019e0b3409294f32d3e43349368c55a6aa17d2620c12527da0d9ca9493f9019e0b34a7e94f309ba4e64a954c3d987a12cc25a8c40987b30f425b8c54aadb0a4405d80cb04ea490cb1583f307ea1854a3e5537966a12dc5a2552ba19652f2a94c2cd06ca0e2aa8cc36702c954563ad8ad0956f2ad455b8751157154168889550a9f3062c0e34a79949a29e41818aa8a9d7049c0998eaca9d31ad435b87a2a36353a48d88728a9d31bd43798f74a81358ec31a5207958a481c2c44ac58b0a16dc20994530c6928e656294091472165c51d54098b465022562ca3d158e16645624a9986ce50a2517ca2f0b362a62a72c077020551f621f86e90cfd514e35b83692c39514605d962b24860e742c5542998de05821e5c53518da0f2c2c5487d90fa30ac2ce8c2896a3020c7f14b4d8a822d445a653a78ea22d1a612ca2f0b422a72610cc251842165c6114c6fad62046a636c1df274d2d462d0859d11fd2d3648089a50b3e265a5a4cb4916a231bc5a68c6ca7f30d8c9f6c2cd07154f0625b84b512e14e9e0f2924296572cb42ca8c2896532cac594859918412ca65948b2b8b22167c5954d2f845a1be49014aaf826a04cc6974a27944e2abc55584e715712abe27284e3155d289e5108a1f09c2289a9adc3c908d92c161138b04a60b4c14aa852438196490a0eac1d903a942d60a490b72df53fee0a7851909224d6a315c3f70a2242d431583730a5a1d1a425cffb1095145e3788516a55b00cc95692e2a71f16f41188837031a17cc2fa85650abe5a8c36e91190cfe12a41fc535189424d427a9c04f08023d4a9bdc6c5205e1a5c2f85145a72e04d48a25377829e207a94cc1b3253107560ea8026a6eb1b7c3a252d58aa24b529b4c65508614c8e0eb8250a02b00cc9919022834f106c80a41a38b7a0852032c02d00c900160d380050345492e3739240a3e7492c8f98ddea49707b40f58e16a1eb15442a58f72a03743d4925901aa6c30ff4b544b139db6053c71e48518a3a12640a683fd10a22c4a826c66320994d765e582f317e54d4e33c8673095912fe16a86ca874b111c1d284be97db19e4332845897d3039c27e816497cb2fb45f2847317d12d362cc8b4ca6a30e749a84c6b829e052476c4b49969231ac5a58593169d31ae2d0859b18d52d262d185970b3a2d229a8c40907f10f368598027079a03d42375347833a025a9a2c2a7053207e29a1c02f26b94bee1cd936b25f54ce638285df0e2e54da999c5b7082e4a4a997c03f0736102c1ef8f39076a1a949b5844f25f54cae1ec928aa64f18d431781e30b154c7e24d914908a60e6c20595b126124a4c34f86db0bc61c82869c405026a434a987c03f267a0eda8f2c127216e1f04a274829829a049c83a944e8fa347943e888292a410d76406835ca6170514b525307a4b62d9a980c52925e3102c21852d584560f02127c5bd2ac906ee12781baa5330b2ca5e528987921634156909aa50309d416582b2a4eb06cc87f508d8ec231a25dfc31306062efa823c40f08612e16344908d26952e0e3ae876116a52b965728b8315c2139c5c74ae5970a2b7c2708ae4970b138c2728b8497870bd41878307178520be5c89047105e2ffa932c29b055a040a923c2270e5148c61cd855d2531347601d8d1c87b700ec1ed8057011145768ae91f983d647ce0f98096a2bb37cc0f68dd8a1d7154404b4b918e562e42275c75d09d52e4e1cd8b92a19308cca1449f7880e27da7ffc40d24613bbe2af8eee9ebf0b54ba14f5981624d0a678c13319e10d761ae82de9e97128c9834f418d3655d279ac2c529c93bd607393c09d5f03cc8fc40ef81de4c3a72cc14129f137d61fb93469a731b7c1fc489b8f9e46ec3f9406d83e601b2394c7291bea00ac44d8f5903e64a0439480fb1be934de0f5802b0fe61f9e3f487c500161f9a44dc72911363cd41cd821b1de601040c68d370776071c0e582cb03fe076406180269a6f226c79a8ef31eb2010410d87291bea00ac1cd8d391a6e15a42b08eaf1cb2103c8768f5f24763d041ec944d28d6569421a947c9d5f3bcc44d8f350ac215a43948df51eb2) (ReplayFast.packedGroup 6 0x7a414b82a303fe19c4a618a431e72296452a8a53204621b44388ccb0ff2510252ccf3905460a8414b82a52382225c6ae4a439b42336c5218d70813308fc203809894ab33145218d4294a7337c5218d7494a317b43a88958949b00e4ae84a4b809e594a521c04f080208fc04c4a41857a2e12435d001012d1fbe2ea85411e710f9e31d83e7052e0a8c0fd81e904f209dc8728a31045e08e467894b487cf18ecb8f86550cae0f9c3f7827904ea290401c81c303921504521827904ee09ec87288af045e08e44358d7d00f25c347f9486b90d634ac7f993852a05290e13c827719ce4394117823910d63302520c63b2e3e195432b83e70fde19a433d856d1e72290431d971f0caa195c1f387ef0cd219ec2b68f3904f209dc51487c90fee290c6d1970b2a05290e13c82772e16431a520c097112e3422514d47f21ba00cc68447ef99be36acb9183850fde05140a4814f22010f9e32b86552e3e18ec1f38d9d1452337cb91902a87cf0a5c15181ff05420a9452183e72cda32ecb0d90c710d63224647822f14610f9e13c827707ce290466d43e784f209dc8b587c90f8221bc7f783e70ba9290e5238a43147f150415182a1052e0a94b36854b0a92322451f8c96948709e413b916b0f921f044378fef14860f9e1f3970b22c1291e2a08cdb0a96152465f8a3f1989290e7f785d70dd6290c6d1921b0de6361469a970319ea467c9a48d92948709e413b8a41ae1640aa51fc0412ba128c6b8f97109453195465748d3a3f20a8c1508297054a59b40f68c8890d71bcc1bf886b0bb50b363e48a2310de1104b0085da832714141ba80f30e9219d423840cb8ac64bea03ac0751fc501de0938ed680eb01d4145807511a60e1c0c986a7059a09d406780cb145e28a403b91df0cda1c9a517c39b074215c2514c1930176032c0138539019e1a9c0418726944700cc85183aa91a701d414581930d4e01d4198831d059a1cc4454d47304291ba6374911891335a7c3ea473186ca0e4a393c3b50ae11b561b4874887730da43c6839286672a9c55984b1159107d6370900e8327033c0c941d9807207d20c9c1d916a21c9c36a807506620ccc18e82cd017622640c98a4b11525a6a0c9cb5101960ee403a81d90e4e0cc41998a4b026a1cc403a828f051602ec0658333063a0b3407c82751b0e025c36990f51a6e53f44638e1706ce064a398c2cd00ea0c7419983310daa2d4416781d90516032c1dc8a4b026a1c9c39893b311a60e4c1b394fd112e5bc2469cb5103b201d419883872c3a243c63641d9859e2d4403a8331063a0b3446980cb01760a2c511808103b1288e1998c251433087c04b48d38e4e1b5403a813505163bc2454d4fd2dba2a641fb80a10429228635c8b491b0d06ae61e81aa842322a40c881e1042107660fc81d9115112d646988a1096a12c451848d396722d142598a3e918f5b74174927a91530644a6a8216914354dc51a47318d72362c68b821f16151c9e03a8331019e0cd4199969f063a4f64393807506660cd439885291fae10e4b7c47318e4e0b3439882ab0a5e0e4a3d0cd5319ee35cc8378cdc8e631c9c067807506660cd439883690f2214a48d584da8e6301d41478075066a0ccc06792d72d3e0cc418e82cd04ea1cc4065819306ca08520c9c3a104ea58748ef8193004d1cc68e6947c8e4f01d41998335019e13720fac1f529f11b5603a8335066217e416686590d211b4e09a90668d230e4c1b28d3c87970fd42fb43c78f420e4a0d5cabf154a12c45584075859a01d4043c2a7071501fe205850c80fb13941b0873280eb0b3c06380bb184201fc16681fb208201f403a8087035605420e0c8d3004d0546466802680ff05440638c2100fe07042168c24838301fc21681c0869f0fb4a7141c1859a1a9caa881c126aa0f2c0a880c71842033c1da8a2f20ca496ca0f839080ff05440638c212a52033c166807f0d4e0d3caa8407f9842031c0a88a392a524fe4166807f052619942c4858b158a43da03fcc21018e0544a018a39079602ec9f682ab2a52514c9fc80cf059a539414880cb059a09d4ab6962b004a5d142b7807f078e50221e5c0cf2a52308406381510d460b34a5e8303069e0f2c06581ab208201d4043945110f90f2e06795291842031c0a886a3059a52f4181834f16a2500a1a7c0cb036206e451c90610a6a16245629065073a51441e583b486071e641c84151859a054435183030f2e422a181c15106ba032c16694bd0d46031c05d8c2127da0d9c1a7952928a64fe418183910e9e1e6436984df144e040c041806f0d223f5c30a962b0cea490c20494c3240e5324b2b87268da70b3408180cb019e020c04086d3076a4bc47bd847f213d1b4e53d88a115710d763cd83908607308406393f92a52054416694bd22224a641c88799153905461ae93f928a654a49f6830302a202ec7f186d3046e0e4432c87a28da7033c15581af2ada015c14881af019e0aac13a86d3043246041fb843e8da70d9ca2396cb087214341f890ca8d23137cb658a2686bb0b3418193ed0556514c9fc80cf21fe06bc081806f2ad90546166830326aa031c61093ed06ce0d3ca94945327f2033cafb83910e9e1e7c1ae815114be28645378a6b14ca29a434887311456539c44588a30e664ee426f84e70bf618045308a671fae19e42c44151859a033c1a7935506ba)) (q (ReplayFast.packedGroup 6 0xd36019947e8697321c64181252d7204cc6e390dd0516373c6e9871d046a0d341a583630faa19641c982d105a657e23eac71d0fa9373eaf08dcf2c7e372286ecdc71b9e37246e290dd0a9a374286ecdcf1b9200cc1d4962f1045373e6438c8307364524229882124fe15048d68dcb1ba2374c6e78b611b5e103c44c8ac51b8a08ac86e87c1104a43bc00581ed0fd12b168a48b212401226624f86db09b51f563ea8ac51131428e1459667187d41be14582350699419e22b871ea0cb2ce4a4c502b98be31843b48bee94471104511500184665472006cfef0b5a202400690069fef5304606486783da219a6fcc5bd04661f526d5d1cd2b1d368635d86b9079d35e638e87150cb535d699e85f09a7746748df4d37a8fe3fc48034c69843e34da633cc6718d21da45fa4d2b8afe57ba693d1cd089644d49494d25853a0a640b44d23ad5e0352690c7130466507a67bd36b266533d600c802305a60362660c2c905a2072265fc3f5004a0d8c636c3650431313e61285f49883309411a83ca987f08d4b9d4c3d8d42116261cc6ff0e164462612c7070e324462610c191048654725d9c2a7053207fa5d7c0330e3a1f542f8821b25612eb6280946c9753074c306857a974316dc32a937a953f16b454f4b9f844e3fe443488711fde1f2c803800128fd2e1609e84a11e9e3d640b44b5dad4617d25a8c40b07f12d16b9687ce83ef56d405781f69673171c173917c964302cc01e81410516113406d4b158816128c1fc4b0b85a21cc2568c393159f0b4c06b4acb85ca085c0ca88c695232b2c5468a910eb62a22565cacb159e1d8c55a4acb8eba1dd455c4ac587ee4b6c98941dd83ba0942560c83705ce063482a94571ec20a2c2a0949903ae4b440599041024a30fa55fc5bd106e06342b380412ab12a8e0198aa2955306243f44aa7889648c2030c0610b0a0f4a552c6550c692a8e87993fe8f9b01143e64a9f8c7a4e2a034c04b2a5a01a2423c033025e125c4234a9d8df2519a54cc56728ad2a5eb15867e9503105c329911c94ff00f49ea435584e20d547fb827e871f0d8c3cd8323071d29f61b986d7275e415c39197250e4129ee16a908a94f30a2c01e95e48d1f0dc4917427f8d1e0c2c13f4a6f8d3654ca07ac0f5283529b69ba907f0be929ae06a80d90516050a533c4091a41288e2a08a2294cb133422c4a5b8b5a101c41d4a55888e4b521d2c6f90749294e39c911a948f1b04324845d189d1fbe5c88d2318090f9e334941080a3014410d93e300a2086c151829704f209dc113821f1a4a5c4410b83e707ea56040ff43e78cf619a413c827503860714020856a85fb16549a34051854219dc1f380510cb21d1c17e82a3052e0e4c21780a703fe294c52388d3007a1fba529c2970546014417e80a703fe10b432c866921160f9c33897212765291e14b86692116368c436c38516411fbe3f795d080a301441f38da705fa21b46ba8d9d147e029c6574a3f805648ea436c2fd07ce19c4529405187ce19c417e8a3f10da0144b9780a7148d21b61f3867105fa21b4529c42d2e5d21b617e863b014e10b45298ca11956327443690b9192d294e015916b0f921f14437907d14a620146b84a3f87ce19c417e863b05460a5c13b827b234e1f243e0886f014e10b40ff972f148e16b47fc8a3f14a635c479e9527091e125c6c9945d19e9294e7fc85410b5a408c9c591bd1a8646d468640519b4248246ae805107b2291e5238cb4949b1464a564a479af246f46d04a4388da142a514c3d92e5d1fbe2f5968a85fb290c15182a107ce094431d8669052e0a9452a82fd14b6291c53587ef1452294c8e04a298fde0f9c52a82fd14b6530c52382a30542094480496791ae91fbe31d83e71486295417e8a5b2986291c53582a30542094453385c90c7619ec3348a6520461fbc2b58d43149a15e451447ef8b5a1fba533c5c905460a84128827904ee29b401c968b14ce0862536c5c90cf619a42b68d2703da152c58a4a6b85460a84128827904ee08fcb88967904325c74533c5ab2716349c01c822f2b9234ec1ef90c121723632523ca5514b6530c17e8a4305460a841f3825119c6332cb3c8cdf148e21b466296d50086297e8fd8ff894b70a8c15083e704a2296c52f967919bd297e52d8a5505fa0a8c15083e704a218ec14b82a514be07cc02280992cf2470252fca5b14aa0bf415182a107ce09443348297196a32bc11f8a538cb2422c2168a5294b7295417e8a4305460a841f382510c76296c52f8cb5147e16b42ea8a6590d221c47f787cb200e2986000808c94bf09e413b81f3008a4d0c04c8d5d237a437c6bc87c908120f6443783d30432004c2d5916294b7338c63e8a4714b3437c7f58ff894ab0f9c3384a2987ce18ec13c827714aa349c6ae8a290aa21f2443792c70ba9295611f84070b5a184c43991bb14510bf61f382a305420a5c15282fd1b42336cb3692130f9e46ec86f42fda9860bf415182a107ce09446d08cdb1ae259e411f80970cf619a42b68d9d1e72353c61c8df885fb290c15182a107ce094414b8039149a5a2c2f58a551b42336cae48d35047e0f7c1da837d071619dc334827704ea2e7c5d082ff05fa2ea4b3d8a5c94ab290c01c822f2d15290e14b82a303f609dc41b8a4294a72ebc5ae8bb30bd6164c5d64a43852e0a8c0fd8a43036e5c42521c63b07ce) (q (ReplayFast.packedGroup 6 0x4b7c3e08ed704924f4ca3f9385024a4f6c7de4d3f92c2019c4888085085a23dc130898a99d325a4466c47912bd1a761cf839d0d3a23344b48ce708f2511c4af4ce7916a12144b448cd8032007c819903901111a7605383f3010a10b4041869d2a621b1434b84d48d3b14741fa839b07da1a746b18d671f0e3e0473490091f1a3d4c39f806707ea0fcc1f68e5922024e144e7469d87e63d743e788270d3a10040279365266205bc84f469d87ea0fcc1f68ce719d23a345a68e5925a204cc03c44bd91a210ac46640678d3a019c25e844107e6006401196dd02760c9406d44bd897a449a033cd3f224e086c8b092b9014e11046eb8ea30436449c12487c520fa00cc34e80190046019a8b0c21b224e09243e2881d2a16449c019821b04921f1483e8ea30032008c34e8d2301f2516c1f983a1073e4ab49858cbd1c3a32ec8b0530b814e34fa956d1271d46049c95d4ea3873a35fc6be821b224e1a741f983a1073e4ae42208ea31f2e458638495609d47449c10d96589a7f0e74751821b224e4ae4b32821b224e4ae4220839d1d4639d46bf8d7d0d3a0e841cf87091a7e4c248b04ea39d46449c34e8233045e3a443d68e4e9d47086c89382490f823fbc019869d25be4d940a292ad046608bc77387ad1d454ab61f9941e80cf012c03380f91a45449e34e91270436023c1cd92ad1cd20e6c1ce8f6f1f0e1f1483e91b3014e381a956c69d224e4ab2849d0932b6d238ea7188e302fa237a893c39b1ace358c09a8127224e3de4760911928ba115469f52ad873a0e6c7b7804f08021a741f98023045e3c0c01892df25ba4c2c760512787360fd41f68125024e449c760529b892e3cf287dc04f25593fce2cb859912011a76a6a839121f601e410d837d0f865344a6a8079043643ec3e180a702660e6c12d869d1cd249ac7f9469d84b600cc34e92c31d191f0e1c8807906fa02a44a4837d02660e6c00f83ed0856253c3e181e92536381c12492b90f921f1c3fb87e504ce08e405281452bb94a6e94d94848f870df42158133073623c412d891f0142237ca7194fb1c0e00ac02587c3290953ee459842b11964b442a088df11e2253c1f9802500320e7c1f6839d288e031c4a68509125e0724271819d1e3d5356a6a91c3872201e41be91c2a1f701e487d839106fa470ca6a50fb84360e741cd8f6f006601e409980910f823fbc1f9802307220df487d8e7529f63eac11f881f123e05140a4820502463b32a7dc21b073a0e6c7b7803300f204cc048839106fa18ec3e487f707ea0e841f694fb11e2099c11c908f0c6553ee1ce839b1ede1a747d250fb84360e741cd8f6f006601e409980910f8e1f94a7d824b073a0df40538e130266007c1f680a5028a43ea2c7c1db0b1d53ee1ce8fab0c8a3e92a68c8f1010a25223e6c32f042d01a6017839d1f520fd41f680690f9a3f42435c39b072a0e740fe886b29f6534447c54fb83e607b46f4486b9c563e944358fcea9a34374a6854f9925e0bfc49e54e7932a23e42d18996a9cb539448682fb125d539617a82f31211538e0b98171129d535603c839106fa2552a68c54d1e5131068328c40a97b3e949048fa8a96f256449d82f3128951f62408483168551761d0839b073e358c6b38708a8a732f47178c411bd125e64b8897922530e7c1ce848508f222dca23896ea0ef1a7c2b54847888e211a182c8cb127a0c144ac400f801e002c3ec8fef20ed06f620c9128835f06bc0de8026a8a309d48f395fb2609014e02b805308d9429614e90a4a6834d042444a83ae0e0bcc1858a82a1470504851444b89360e6c228844b22c9510633396cea83f008c08e832b02454f6e172823327b52a962db840d15494ba69749132a83714749b0540989aa034426c53ff81ae585406953f98abe15942b3942329a141de0a49076a7db111c1e051dd88d6477423653d98b0e4f562068c13a2d241843174a7b89c6139460947978f2e29ea5cec4a529312e5e5cb8b9d171e1d645c553b5a05e2d9a9c2c22300f12e763af877117392e5e5cb8b9b0eb62e229a1c2a70b164202999c6c10a4e306a8f3c3a123cd1d0e2c5858d0a761d0c20b8634a5ff036469190fe96572cac61150298836092c8cf40998c82089c04c823f000240a2977d567046d4b6e040850ea5af1b5c34b87810e411cbe14c829b0142349412884df0bf61cba96ac2d121554b1e1b2910aa05b0634117902c97031a642b549cf939e12042428b80a56324a43b48926a533014caea5293894e1064977527f886e116293dc08103f9475607996be981317bc8ea4aa1986a307c550847f18112a8661a8be1183e12144f6817b01922a82918c4d3167948be19f9298a43710bc60f521385920cc41c54f5f8d323d7a903c49b09b1200e0708802a3f740ec4f251c19a724ed28cfd2ff01490aee15d94d69fbb47041b4878f233a467c18f83371ffa1894ace8fdca3830da43c78ffd233e0cdc8ce874723821b7c370878f16a257d28e0c0230032034a8cfc78f0721416614090590ff5467616483310719463e854958aa2d318bc0f18634a2cb4cd48b25163ae8a162c1d08026a2c33e7c8f28ecca23b0cac10c511baabe1ca2880c44d08aa463a87ac6590be543ae7ba90f51df119760db90528ab70df409994b68aaf155c32e855aa1bb15248754dcf80760ed23eac5b708363fb488c91cd034d) (ReplayFast.packedGroup 6 0xfd48db9089124e25544ab86470d3a1dc47c286d7129e3c343a4923909ee24a64a584751299249e1fa80252c0e25d41c6469180ce0fd43488da50bea095c65f823307191a463488655056e0e6c6a78d5300ce0e7c4c9892725aa3c041bf8c411e65249e15b839b1f0a264c03393c503fa029c81c8e63047e24a44958751124d4b5615b92d507c6415296ac39b1a9e354c1cf8c409e03019c4ad89590ea21b344ab4993856e0e6c7c2806713264b541c2891f047e398c82a80a703f9264e78893c50dc620da4bfc3f5004a08cc109497586c60862348c067070a23c434883908f2f0e841ce908f0b160a6c4ba89030f2e019c47f8da5117b1d9448047978f2e0e744ba82b70736353c6a98067117a418c8e1479787420e742c582a7053615dc15b839b00ce3ccc1c6879692eb15dc15b839b1a9e354c0338c2526623ccc3cbc37f25590ade1d0839d056e3c043cb897f0bda4c2c4c989750b42259484788f2a6170e841ce899f1232161c84786211202094c49349759e0225fc2f485ed00a20adc1fa83a1004a00641f6839d132616844ba86b70dae46dc612906b03964c2c9a1c61f0b0d4c2e47d808503f925d6028806726161d743ad92ad12ea4cc61d0839d0d72162c612903d853640f2985c3a1073a268c8478904a55b0e841ce8953211e23c24c9c5e900a2019c1d0839d13261ae42c3858b0c3e309414d82a713360e343ae895092ff1e5c78082b707420e744bf86550b0d25fe033899f13421d9c4b289758852262245ec3a1073a161c1d0839d211e187c48089030ea224123cbc3a1073a1e5c2c5829b0d991e5e43f86b51e02014415b839b004a006449b88bd0bda17a48418697184a071c48a88fb0f2e06649568952917b0adc03389a1117a268c3ab903b12a522f615b89a11e020fd445e89531ebe3f742fb48bd80ce0e7c1ce876f131240cca9888bd12ea11dc4bf92b189ee11a2780c0670c9e3c027f9c99f0b3a264a786c3f507420fb41ce93429e030adc1d0839d133a162c14d8da51e0136b67f98dad13490ade15b83f526f63c328edc5910b2a23fa786c2b71e03019c7808f0ca2030b646d24f0d8c9e2692780c6c100cd12c635b86d722310ade78084b1056e0f2c841842d1e1925ce4ab859312a10ade78080670bda25cc35e91db08523c3213fc2b704fd0d3e1f18801069d25ce4b982350bda12c478080670caa44041bf92b120723c32958d2b1207226aa958c42900ce40e44c689570eaa20044d651db8b26261c3b38998a3870fd461282330bed25ce25881fd1e0225cc0428f0d9e1a258a4b9d03909633c040128019238617b48ed85950b36265c43f9531039216544b9896313320fcc1cd8429130e13540f684b11df1476e21688f2a3873c04028839b004a00641e581c72386476c47c859312021ad443f9089184a23b416a819f11e24ab61838eeaa3b716542cd899721120b5412f8950a387244c2ca88ea9e0317ac78090650bd2019c216842f2386240c480876711ed470e2cd8968a24f12c44684f018caa550c2f485eb00a2019c1fa839b004a0e7c1ce91270446440410f821705ce46cca4c8ef70af23c028d9c39b073a35142bc8d5ea2c34ac448f5127923624644878767085224424a2c3a1073e45844a28959060e1d7449d9127135d45861d0839f06260c3c3a8892f127a256c893c6a720b5368e6d18902a2030e6c1ce8f2d0af23cda832c3a10736009400c93cd1ea71a642b84f0d8b2625a26d6c59b11fd36961fa908921161a642f84d3f9a7e26826d1c8f10ed2240269fc99f0ed2254a627c94912d21da44b54ac180ce41ac87f86d70d3927be47f819d1271095e12b89a7134a1da44aa486b90d626344c78765131521ae43589a70ee226aa435c76b0ece269234ec69d0ec21dcc4d647c38f861d843b689ae8f8726a43ab89a68d3b256c3ac895684af095c4ac876512ad095e3b9876d135501a63b9898c80cf0e6c034869d1c0e1f0c7c58d671ac634fc03383f513de30942fa86551f0e28fc7c640698d3a1f0c69f83f300d221ac8e18ac11c5e46cc12b87b71eba46ec9f28fbc95831a7495380510f8634fc033839f15820f2ca298c25147e19546d64ac1a54e00cc2a083a910461efc8ba8cbd20ca37a2435c06900a21a743e18d3f00ce38ac6d28fcf13de49cc560809680d31f0c03383f500d2368c6d28fcf189e27ba034c69d006634fc03383f500d217cc2fa85410752208c3e587bf049245d49c28cbd19763092034c69d0f8634fc0338e2f10d607cc51f80691fa243b47484ea3829e4b7272cc1e91ec11f0e69f869d07361f0c9708e068f87089c033890f006634fc34e808d23961eb43e28541085a41f448b87c3006634fc34e8e59100a37a272cc067004a5cea69fc39b073a3dbca5e839d07363dbc7d28d7f1afa019c1fa839f13de4a9c6128f0d20ca17da34ec06707360e7434e8f6f1a7e3c3410f8e591f5215441ca89129cb30e7434e89ef1afe35f403383f5184a17d431d8fa5073a1a7469f8f0d00ce0fd401291db218d34fe1ce869d13de35fc6be839f1a7e31047d44d3f873a1a741cd8f6f0b9252f2585c3f5184a54fa4f7d38500ce27bc03c469d84ae1a724f7c3912e25095e033842b085e243c4b3826304ae09844a48921161623ca34ec3f507e60e6c1f680a71a7e1474291869d1ef239fc7d9803313de)))) (q (q (ReplayFast.packedGroup 6 0x23c42d08f3292a725440cb83a1004a00641ce892f0392533c84787ff12a621742c985330ab124a652883270f9a0fcc01280191252135434d887f0d8e0722494c7cd1192006401184cf10fe24a25a6c31d064e019c5a6825694a30c9c3e688c9063a1344269894f12960c74012801908fe255c84196748cbb11fc4ab432785060e841cd832720ee0c74141806707420e6c32e8b8104ad197618e828300ce25641cd80490de60e84799856b0d321b044ab43278f9a232418e828307e60e841cd8327068636948218f0d09a90c9e464831d07ea294432e832722f919764ac806707ea009400c81c32a86255c12b875112b632fc32e4a5187ea0cbc8be47cd919229441fa831d1e021f344ac4f01863a0a0c033839b1e020e544a890eb0de201247c189550b22167c9564f019e02019c375831d1ebf0a5412b4f0d88522522780c39b05060e845c0806705060e6c8d88025003240e478c4da5863a2554141839b22e5368e1cf839d25611f361418725068600943e64cf58d4e15ca65fc3f5004a3c44371821698db10bc12b4c41867a43fa612c69b08b12d36012801910fe4f3a46cc343042d234634b86d70e3d23265a688c911a221fc46c4b4d8032008c13e80d311a240cc46c48d1863a232c03387750ee6234421788d69617019c1f980190046236c26d876911b229bc88b4ac188ee26024c9c9a513521d444d3497f8eb626924a2c335204124d61b29690923f0e6c1ce8f6d1efe3cdc9b08ebe90bf172c489431d8032008c1c8831d27a20cc418f885f23a60e4a42fc3f5004a31b218ec3f5004a0c741c882c905a60fd40128019004659fc10b4859885e0d6a400c6a101b51ec606982d321551d2e27e905e8c430e841ce93428aa726542e889a6878f2d34a73428d87420e6c0128019072a15ac14681c2863b1cc4109431580ce0fd40128213042e1cc4312832305aa0d6a15bc323042d0a0e14183c706ca3ff418e82b7062a019c1c886550736353c6a981e90032007c6128b0b132621ac11a842b23f20224700431d863a0f1e141897f07210c76141831d07960e4218ec3c705060e441028283056e0e6c18a81e900320c7488691f9014e38021e3c28306ca0adc1cd8d4f1aa6019c1fa8251053640f461282330796470c2fa82e71ebe3c441e3835a87970fd40128233042d0d6e1ad83cb13221d444c743cb8eb61d9c4d7435b935626b43aa898c858b0c7410b42b985420e4a141c28304660a0c528831503d20adc033839b121a09844aa80511aa630941e5895920ca0a564ab8767085e253a141ca51062a0a0c486826112aa07a415b806707ea0e6c01280191e66087404b93cd038e085c4ab85e905ba2512141ca5100ce0fd40128283057208c487f825710020a5410c8fe50caa4f9a14aca5100ce25644ab8767129e1a0c18a82c50d5a31044a8880104ae0adc2e482050aae0dcc312893d12a61d2c1f1827303a214cc27b88df0aa625341ad885d01c60a522abc3a1073a18847ef42b98506294418a82b70b92019c1d0839d0bde17b44a8895504b6191c560891f032e155c42c8861110a254c7f089348507294418a82b70b9224bc15c8cbf0bde25440ce86930aae217c3d88282997f2944497831503d2019c1fa8025003232fc0e485eb26f6095a65fca51062a0adc620934712a1310603383a1073617ac12b869928452b0603383f507420fb413a90ff04ae1a742f78ac10d6e49da49ac87f10010666b688199033624d2532ca65135e1d8c4c74a658ede1d5c4c84a51870a019a355c6ab13561dd44c7499387ea0e841cd85f50be208d47a949758032008c06c4929a0660362493c47512f9241e3508a64917b26b43ab89aa9003255c34e895b14a225523cbc37520ad0f8e033895912ae1d443b3895b16e6253a1a7cc2507210d1e16a83b8862b019c1a7831507c61e5c1bc82d505a20d1c45e89028f2f019c12b910111fe23c43b6890287c70c541a78797056e0e6c6a78d5300ce0fd41d0801907da008c8db8c251e660dfc1a386471f0a18bc36b906b247233d447882d701b10d1e47f82d112a90c5615b839b1a9e354c03383e3062a30942f685e91e6625d41bf890c862b0f8c18a83cb068e1a46aa19064868f019c15b839b069e1a441e583a1073e368c165838512ae24bc48687510ece0c4c4ad894f1e660d1c82f905b09ee1a944944691870a256218ac3e3069e0ad43cb82b70b92019c2f5880105b20b2c69f8315135625644cc893b0d120dfc2998690862b0d3c1f185eb10020b6403383150d56255c480c767129d1aae3b4876f13190c5603383e3069e17ac40082d905960adc48083a107360e7c1bf86f512ae24bc7b98751062a0bfc4ad88cb127a133c355905a92030adc1cd82331e6520061a782b50f2e0adc2e4806711f6368c478890311f221fc1bf85330d1623b4348c55310be1ec414043e3869e019c16a82d112020f8c4818751120a3f741a782d105aa240403383e312061d4448282c911da0adc1cd802500320f2c47581c30626553c7998f1112fd0f8e2f685e912ea23aa1a7c797056e0e6c6a78d5300ce1a446128f3306fe249c2f685e912ea23ac4868915069e0f8c4008f85120e183448e4975856e0e6c6a78d53184a3ccc1f683a107ea46dc0128019043a025c0e588370dba41aa493c067056e0e6c6a78d53184a3ccc1bf83ed0742) (q (ReplayFast.packedGroup 6 0x56c218ec033075101f63aa807c862b08c455f4305881a4da217ec3df1b9d0afe21c8bac80c3104c030428386d2582a071c6eb01c5033614d80cc84ff016c89642738c76347a12bc5392d81074e1cc8832839b04dcac2419d87420e7484740e383a6019c071819d10d60d6c0e683f5004a0e4418a836f042d074e0e6806701c606741ad836910d6006401193d1233a1ec20cec42b01c625a4033842f0eca259a071c19d0856038a0ccc19911f223b40cf88ea81c7038c4b68347039906760e682d500ce038c0e983b90339074e85881cd81c2074c0e680e1085625220e9c06701c23d7a0e6c94f206622cca988481129506764d4876b1321066e0db839483270fd41f982ab06c61ba2071c0e300ce1cac0c988591325064e3ac87531355038e81d872b01c2019c4ac819b0ea63c344aa40e180ce0de4070872b033610bc3e140e180ce0de40708c4f01c2019c35583790852095a070c0e100ce038c193819281c7038403380e30327064c215896a81c703844d78621134221fc81c893b1332009400c890303920bf2070c0670ede0c1407180e114ca064c78886630d8e0d02070c0e305060c1418e81d3033a10a42ab896d1b463c4433186cf0dc654cc36388f312ba258c45a895f127e259415f81d10d1a0384359843304e60d440e6419d83a6019c3b683a1073a1f0c4bb89951b463f843468981133a40e4359843323b614cc47f887f127209c40ce827f0ff61ffc3d9885d0dda15520e9c0670eda1a64a9983270f8625dc45f8da31581038e141830500ce038c1a4831d2072074c3e1842912d9074e033876d07ea0fb41ce8da30e962dcc0e986cf08560d5483183270c650d562fd896711e625744b1895f127e187c346843304e6520c4b2434980ce1dbc1a440e3860a019c3b780e3069329940c9903906830d044c38327864e1a421a0c54111ee009400c887f0c42072449982fd13110c761cd839f0d360c74585845881c710bc18280670eda1f0c49288e51b46260435980e306822654aa1825911fd0d06033876d207223fc43f82bf039e24e40ce8354864f17ac269431d87360e7c2678c24860b019c355837918d90a0e0338769060a0a0c0bb88c08507049403383050d5622f45a68769050605b44734305824a0064011830514de21fc06d4305824a0064011911685070dd45f441d386ea54920cdca6512b625643aa894e82d70a544ad875f12a904160b581050336049400c802301b629bc06941938326269c3bb898e83271db43b7898a82d721fc082c31d00ce04145288340820b0c9c011819b024a0fcc0b58121063a0a0c03383a107360e744ab893d0d5a09cc1a4825712b20c1402486210d061bb437887671a7e253c08288df07c60dd40c984fd0bf618944a6874922c2198c0e9856b12a225cc299857b1ed23dec431846111010d2618e895312ad0c9e18e80670692255c4ad875112b2136c497831d0692136c4ab806712b61d444ac83270336049400c802329a5136e033831d0692255c4ad87510f9a25621a4c067063a1a740cd816b073622f446c875d128e26a417b80510692136c3608f3289b70e841cd839f0e1250cc35c8d531336164c4d143498f9a24ba0b5c19b024a0c7414180670032008c0b5832709b60d2445e44db80ce0c740b583270336049414180190046255c4ad875112b20d2636e88c906910c9e19391ae82d70c7403383a1073e416c0b584db0d56255c480895889b7066c09282830032008c464880082d71b8c0cd8125050600640118b4d1fca05ac1948349a85e036a0b5c31d18da019a082c93d024a0fcc1cd81051d4a3adc1a484db02d6033c4594b4d87e6008c090874b023922f645e87690eba26ba528c8d912a7254c3e6c2831192066c011812507e604841fa80250f9a04cc1cd81271d49254e0cd8125063a019c00c8023073a036c06986a12a8a24bc26689530eea1dcc193898b0d6e1b5c028911892a7253423c894e925f066c09280190046036c494c6a107360e7c22c48d980ce0c741c2895691931a8c36e83290e411f3619f82168d271a8435180da8cbb0e841cd932889a70e841cd8b80852b0a543bb876113210d0612b842f0d5501a61a0806913150d063bb87751349066e033838503350c9e19389910eba2632193c7750ec626b214ac9a90ec6262a0cdc28307360c9c1ca87cd11920c744a8819b052a256426884d3129e252c1a088f123e219721a0c31d12a20a544ac82830736066c0248051064e1f3446483a1073e0d041a18a510e1206646854341863a23243e6829512b2134c4a584d1129e19741cd8327063a0a544ac88c90f9a13444a78341125e067477582830d2e1c8436e893d046e53921a0c31d0506019c35190ff0e42255c36b875b12b50a560cd831d00ce0a5418e82830736066c02480670de60c9c3e688c9068240e4478434182820e6c77590ff033a24ba0cdc3270f9a232418e828300ce0e6c4aa834112b2095c2e58eff207223c40ce819b125e3104486434187ea0e84012839f09a2253c3af877112b6255c34b92d720b62362193c8c9004a006419389290d262d341a0834303951a4e4648025064e00644948f1905e20c744a8828307360124528892f0d26254c81c895694a30d0419e89590ba22432494c31d064e25441418067073629444ac868b169a012437985d1121a24a44ab89530366) (ReplayFast.packedGroup 6 0x17bcae888d311de23c417988ec899f1e2c37f870b099e1e6ea08865c899f1e2c32c83570e26133c3cd868718711e6e44283568f3302140ff478b80ce1e2c03e842d06bd1e2e033872f80fa10b4397456b87420e6c2b5478984ee1b7432e472fa97605aa343c2970715197635a86972231194619c83908c4b539449e88c91259183600c834328a9172e4f789948b1f0e5432e95528aaf4b1c10944d1918a232c13288d6899f0aac1508c3883270a840c940878536021a161c2c313550ae614b82b8871f08fc01992c28333066404b435f910226b430689a886af01a43d4806686130e4c07042f587420e7c46c42df81025382165c39b073e57f2161c9a50b9e246215dd367207e56420a8c69f096101f6165805105860aec03e81510f1221ac0704151857605444b0407d929225844b6807d02a325a46738961073a11fc4ae9545119901f63b180670f2625ac03e82f1061e0c2c17c890f126224fc93a88f304b20814490407d8ec6019c3c9896b00fa229443a86d1004a006400f80231fd225740bd817d02a2032445a407da84201f426f84e111c218944af42c385760fb416182df06d21e1c7fe843100a222f425842df85860aec4b0896d05961e64033875b297625a2165c2bb07da10c2161c96b01c60aec16183ed0f1e10c2161c96b01c60aec4b0869119d20fb43ce8430857710bc1c7855712d20aec16582c3058e0af44a488b51262033c03a895d01d611d44af42cb92d2259c4b6875900ce1cbc16589490f360b444b586830da21b0c445888d114621d41af892106ca0e2c17886fb0b9e243c909831f099d0b2e4b4896712da1d64033872f06f21e94343888b10c2203416582df05ea24c216fc2df127e1b74178896d07ea009400c801f07da008c184830702a2243c2688205181218d449089630b1e2ea44b242f592ce48bc3c542df85e60bd4498922f121d0b2e1ab825d04c62484487820505be24fa15dc42f12ce0e3c2ab89690e5e19443a787850f2225ac4a4868305861b0c44687fd0b960b2c16b8931116a0c2c15d472f87420e742cb908f12c9172e2178967071e155c4b486510f2225242e580812082075c397478b84c6243a2e5c55712d210bc4b3838f0ca21e444a482c30f0a1d3c3c5895d12d61a0c4b383f507420e6c1ce908f12ca165c361888b1126218442e85cb12c61a948218571036e17d22e5c39d0742423c4b285cb29e23f64490819727891e2e45a848312d11cbe12e89208ca3019c3b9894905a241a22abc55712da1e2c07188df12d5155e1c782d90aae25ac3ca90888aaf10bc1c7819d12ce259430086eb01c61d4c2ab879f12c625242e5859106ae19449dc438f885e259c479872f12d20e3c4b580e30f3e239a1c7c72f12d210bc4b383f5004a1e5403388df12da1d844a482d50e620e3c10c472f91e610bc4b380250032168c397896311ca25ac3ff80670ee61d644a4896d06d2251449881c9268d1ffe4b3874f0f0a53b44b6860511161ffc4b248e592c610bc4b385a307ea1bac07185cb0be223943c888e784ca2522472c96712da18143a589650c023f32397c72f085e259c03380e30ee61d644b5894912da1a7c431c36909620a5c1c9472f885e259c47983f3073e008c1ce874f10c625243cd879112d625b479a888b11460d7c49083650a5a11a44af8261121e239447080a10e5e058c1c595d72d9123961b084e70e65218e479842f04ca259a343c6c30d0e218c4ae48df8d2e2376258810f852e043a46cc2750d4619fa464c3071215230636b869724b10a564a68473129501a6034894f12ae1dc44aa416b82d60a544a746158d3a25e430a847f124d22f635086970d3922e634285930d8522de4a684e112b522864198904910b0a7c155838a910322043af8759131922064bf898a90d71a5c258486387360e7c483485f8f0e5122306c7590ee22642302c3a1073a1d2c2c344618c0a11844d446058c0a18344ce48339066139446e4859855e0a8c61c483389be138431288f49003389c6f986f91c2d1ffe430860111091b8e1cd839f0d5211620dfc1bf0dc507060e088da8f9b0fd462a85f0851b0cdc14647c380664aba146c3f50bea0a323d8cdad11f626742d1899e87c70f8ca5b47699206172c47f474b87ea006400f83ed00460e74376d16922c618ba374c597123107060128019003e008c0e085cb11ad1b8e1d0839b19e91b3e486830b12110f8e1f194f88d671acc4d286b3133a164c4ca46b39fe616442cb89968b1f0e841ce858e8d570a7415681fe8d3b25e434e84830902263234ec8bb06b623022e6c69d1172173445b469d8d3a173423d89708d3b25f4240896e8c071a74301897d090a260a34ec8bb118211e445c469187e60e7c1f6839d08d21a3623680f30a1918961cf839d01e611c2310c06307c1180e23e847b1319173623b8473117515ee1b5883681c3038407189588aaf0fd41d0839b07721a640db85f50ad515562a9891b10be245a2a9c55309b7173c2e6899889a7269c1fa839b0bea245c1ca865d032e24e41898166899f038c3a78969127e24c417f8a4088c3180c4d144338c02248a1f1c30b05f224b21dcc3a107363d4a1b1c3f72741064e1b4819282d7144c0b5435b88fe44a2007c127001d0d561cf8b1486a31ad445041f58d6e07d21a4c30f177d09ce3b0827286830ff4b2043278936))) (q (ReplayFast.packedGroup 6 0x10ac3d187ab06d2070419b84d9059619720e0c0e1020a01f421587a30f560da41ce910b09a21c6c1e541b381c20414012801903820874258863b0aaa06cc1a787a30f560da42a992130391154e2e48236836718ec03e80e1020a02140d99345085614ce8e387aa836718ec2aa81b30aaa172403e80e1020a0064011842b0f461eac1b486e32216034a258c21d09a601f407081050e9e05ac2aa89a5132a1a1429984b10ab2216c44694ed26961b0c3b48939056a0b1c04281b303f2499445f44b1843a05ac2aa81c10b92154a10ec07d085a08740e084d30b92059c07081050e9e0e6c4d28995122e14cc342856b11fe353c1a794ed112621742ac81970b96531435184b106ad15ae34280e1020a1d3c91789392696224c42e85590aa7065c11b421d8c820872267c07d07ea0fcc1cd84ce843b134c10e863b00fa0b0c21583b980d20d7e070810507360e7c35083b908b10876070839b1a9d0706269807d01c204141d0839b073e070438a816b043a19041618703085629dc03442c381c20fd41cd83ed1fda357a10ec0e1020a0bc40b3874f134a245c19f8a411271070603e84d3085a0486070810507e60e6c0118555043a0d3c3d583370242136475d8f730256070210ec07d01c2041418f856a82cf01f410d816706be134c10e82c3085a154a161c0e107363e0a10ec16704360d7c070810507ea0e841cd802500320e7c1618d571ab61c0c394821d1dfe072c8f082f48587086c070839b004a006411282210b9e072c1618b048b9f038408283a107360e7c6848eeb1a161c0a269c57700fa10b435944bf81c204141d0839b073e354c6a78f830e060894799435f81c204141fa90f48587086c1fa80252cdd0a561d0839b003219a4b45857282cf05ac1af82950c4a086c07081050e9e0e6c38084bf1f060e54161819709a6173c49d822502cd1c061af821b0b1d0d7e312821b01c204141fa839b06be17d46a786879aa630e2312c21b01c2041434386590373038408283f507420e6c1cf83ed1b5a17d45c9869f0e2606e43808fed0e9630e43c3905b0c4a34a2380c0e1020a216403e91b318720a5c3cc4687843601f41fa83f30736163c267c085292912fe35381b9145d11861cf839d099e511c47188b1117605d44594433826a3a8a1f1c461124a1184219892a87731c0488c42c5929a099447a40e38a5a1e9a070c07d07ea0b14063816b0be2038c07083f307420e6c1cf83e308560b3c3d384bf08821a6c82d8459077213640a09247257112fe0b583e3059e0fd41f9839b00fa5254041897487c7031c07180e10ad601f21dcc0e3018e0f8a162c0c701c6038416283b900fa12fc2b5c42b0f5512fe162839b072a0d7e06380e30cb20382162c07d018e038c070842b085a1eac34c93f90ad5038e0b580e283270fd41d0839b0bea410a071c0c7069e01f4162839b0032008c1ce830901c60d7c06940e387ea031c16286870d4a17c41a78309097e038c0c987a306d2009437183f51e460e7488584d10e37426c30146e380320cdc8e394548d0f031c162834f097e038c0c987a306d21adc1f9839b073e0e7422c84d90282032434391190e6e11a43014193869e0b1406383f307360e7c34d82d50326116426c8141071512fe16280c70dc626ac34d84be8dc7031c1a7898f073e0e7438d8985288e1b8a38dc34f018e11e44c746e3890a230a267c39f073a1414234430987e6034606884d90dc50b1606384cf06d20c2416287911ffa368c0718985135611f446142c586121a74267836907ea009400c80232216197438d82c501b51c6e1fa84cf06d2442c32e80251e45197600c802324260cdc06d4615a0b60862184c4cf018e1e3416a83690611163e1cd858e83330e6caa98395033112ce30a897b11b612cc4c74615a782449c467460d8c1a3ed43228fba8c1b19043258fb6899f0d3c26743cb8032008c06c83cb225d133e267807c89a30a748a544cf871a1a442e643cb8032008c867438d87360e741afc08307c10bde1d0839d0d66423c1e340c7818e019e03e842b00ce1a84034c39f073a18544bc869d131a11cca23898280cf031c03e842b085a019c1ab84b1073e0e74152846d07ea0fcc1cd806880cf019c063810f80fa10ac1fa83f307361e1c3488069a92a020c3014067818e01f4215842d00ce01a41af8863021e031c03e842d0856019c034835f0d421c6c42f869c821f031c03e842b085a019c034810f07ea00943929491056d0a561d0839b20ed031ea5d869711ba031c0b5c42d00f9031e0638067069e05aa063c0c70d2e1ad41d0839f28221c0a063c38d0f2a0fb43c9810f25ae1a5c1f986910a0e0f2c4fa80c7052a017c26788b711420bdc13289a8899f262c4a7826511ed0bde41988b709c209944c042958f121a5c4fa89290d221344267829505ee09944774295852a253a267c95505ee250a063c697071a1e544fa83cb1252043c96b86910ad61e2426780c70b99133e08783f5004a183410b43cb8d2e0e34380879a871b043c96b8067069e1cba087c10f069f10ac03e410f899e1b5c179810f0cb90bce1798067099e1adc03e842d00d20da41a78277052e0f2c1c642f3899e1b5c35b82f507420e7c1f687830f0e1e04388870b0e26216461c843120b6006417980831252573a179c0190046007c1ce9163052e07fc3d88d350c4a) (q (ReplayFast.packedGroup 6 0x1e4624783ca8f1f58448ff4357882e0d5a3c5c5772a451e2625283ca8f071064b76476984a62e9a1a9c23506a51d2e02c84d28e6f129cb74472f891e5ba238dc41b097d1c3e25083f28e0316f411995008dd3128425f46e38e7257ac40b46db8b6e49b2367c49b097d1ace2e184868d53113422a91388d3b0e443418bd68ab30a6c2ac469b893610641e5469187d2175a312c41708c21892347c417214e4362344c50d2a9a141a343c01527011a162de823305ca48f4463468386fa1c3a32ec24b0425189620b8fed201e0f2a311c41708c118769348826819f033c0e441afa39a12fa00cc019035d185600c94508c0b006494c41bd803206f2301c01924f9180600c88988bb700648b245cf803236aa2e6c0192381172e00c91948b1f00645a84573803248b22b5c0190d1d156600c93c281eb006407a4557803229f20eac01903a903a600c80e88aab0064921455380324c120d3c019034d0f3600c83cc8a57006496c44fb80325b9a26dc01909f501ce00c807289a7006453f40bd803202f2267c019263512fe00c90f0897b006496744b3803242fa258c0190db5121e00c93ac88c3006499a43f980324bca1fac019256d0fce00c901687db006430e43e38032188a0d6c01903590f2e00c83f8818b006406243c780323f4a013c019004d0efe171824704290ee6117911087430064b92439f8336162a1cec3bf0b26121a1cdc5ab0ba90e361b8909504a10d7e925821683bb085c1b881dc85eb152c0f682f4806b00d4433435b8b7a2d721abc73918250d3e24d852a86130dfc13742f78272476217ac5db000a0c2c137407581fe01d2179c1c7038a063c354867e859700640589708858b16f410c42c386e618b482b42bd857a2b5c573825b15e10af615e8ad504ba2b6a15ec25904ca2baa14ad70f02ea05c40b689b4851b12ac89b42818d4a45e210ed51129863ce417e90e920a20f6a0f2c38102522a220e0c04f080248a400192de837f10bc61641b99a4a5b0c0b441b780320dbc967905e836700641b7972520bd06763a79088833700640ef81e5004d06665b39031280505ae00c91ab1a721d220b3c41908950546a01906116cd048622e83fd09d1043e86e91ca820b05948cf40e188820eca068ce2903da379a034c12700d1031e2478ffe80fb0064205852907f244ec86c8df480d349acadb406780aa079a012c5032355008e20483d907a256841e7401f8426414c950401980fa10ac03380e1020a0064348878d08c1006603e839b073a0fd41f99495014e10b403382cf01a21ad40708019073e007c1f680230b9a009434d84590d96034c09e829705360504854911922c614240348f7f0a3a247a012c5fb018e019c03e80e1020a0fd41f983a1073600941cf80d1292a1734053869b0d960a6c14c82d504a218543d340d1871a01f2034c0e1020a0fd41f68f5480cf019c068806901c204141a786590f5503460708105021e01a403e80e1020a0fd4068878f0bea17c40a88121037e1ec2090c0d107ea01a407081050f1e17c409083690d6e17241d08019003e008c1ce819d0b0e458c39a82a32232066c0b381b282a303441fa806901c204143c785f106d21e4435b83f307420e6c1ce8d4f02a206742c387352232066c26a8f730966059e146910b0795054603480e1020a03443c7812106d205441d0839f134224dc0b382f105fe442c4a0905b03360f2a0b3c151133e0384082874f00d203443c78121126e4d2c44687fd057a2684341828082430b241fa85f506621f32068c07d01c20414216821c80d305ac03480e1020a0e841cd839d099e163c1e3816701a2354c0cc85550b0e181439a82f481a305440348915133a0bdc0b384bf09b501a603e83a1073610ac0db808300d2410c34e4069836e01f4042842b01c20e6c00c83c702ce354c6a780d100d251541af812081a309d41f9806906be03420b3c0e107360bdc7c1415182a2059c03e842b061201a20a8c16704ea0384082839b02a206e4343416782a2059c1a782f282cf01f4216816702a201f41fa83a10736006401185f1036e020c06c86a5284506de1cd839d07c201f20a8c15101c20e6c0db8f82832700ac857416782a2059c07081050e9e0e6c48c890912361a240e08049036e4d2c520889305e21b3c42e81932122244a0c9c3f5004a006401181930aae03620e0c07d07ea5cfa0dbc0e107360544024816709a636b41ca81b70dd2245a0dcc07d085a134c03e81b91b5a06fe04291b8836701f4070810507e60e6c00c802301b6034c2158083085a06cc6ab8d5b06be13643d58f75228e04742918ebd025612f20d9c0e1020a0fcc1cd839f0336542422c419b87ea1a8435285f082a301f421685c9036605444d28167122e06fc0cd8dad0381087621587a2838324e407081050e9e4d2c44687fd07360e540cb949683370e6c0cd415180fa0e6c1ce8151010a0f820a8c1b30aee01f407083f507360fb40e0821d02a218bc14a83e308560b0c6ae83b882a30384082839b073e0e740a88787054a350c320846d1aba1ce46a4845d05890a5603e842b06ae1a4419c83652216180a10ec1b30b9207040b3807d12320a540a8891d0c0210ac161891106be0d6a0e0c1b30b9201f41d0839b038215cc352842b00d107060d9816700fa070448c955308562444184835a838301f4070810507e6) (ReplayFast.packedGroup 6 0x41c2416c82d2581122607d851d0911268624888ee933f414406940dd81f203724cec02b28d1266e42b94ac9333189c1e54997a26a34aa4cacf7b0a963bea432c1492b55082e10582052dfa0f2a2e7c22703da4e920e8c455089a173a026c2270c8216b411f8407173e026480389f721ce207c598861303a215f4026836110c9264ea6483cc8faf1f5c52d49918eb62c7ca5d8b52931f04d478a498da076317a4c5c5672aa126263a78c632bea41fc4c443298d460ca24c4d3cb125924a6494908d17e5261e6d08d7a930b5944839944e930712640a693ef0fc12606019946892ff4dd43a286e1079525f61c8868317dd25ee1118979a34609220d1d25f28e2068a4bbcb1f17062d524a5c9cf12950c4eb9e831312ee1dd43b18c7692ef0c4cb9e8bff0eb62fea194c6dd06521c8a4bacbdb185a1d74618497387ee127c24e94990be125c62de82310be925be6168c310ea230ba4b6d05512d715ec99145b387de16ca4b4c22522fd15aeb81856a86b708c41ad40d1a3f2034203ec49b00f9259e09390b4929f09dc4a74941a05e250249cc3f712711d7e3b5875e92531db449443498d6e0d22140c6bb05010d7e1fb835e8f330b443cc495dae3e2572181c339060516e62af85b88c2b1a9c30a4965807a29aa4b1c05126712586b1194c692bf14d49ec455b8446156a3a1c2a70e852576a6e902891534444454462b87e218aa4adc66708d9256633286730e45255e14f82af03fd25566038de3185924ee550893b0ed3306c5eb875d1541095612a87691639254e061888092a30e14a58494f8dce10f433f494d983e30743a88c1a92972dfc4e84949928e39840a48eb8928f053c0a68e34926f317c49b8c60928b2fbc5c4825f1681250e2518b9c928321fc81c81c4927f0c8c41b48fb96ae1d543b38b588eef21fcaa1910c8ee71dcc3bb8ac70eea2a2a3bbc77711f51dce55a8ab30ee62a22363c87f0d8e071249ecc6318c21d5c5f7493b8eb6532a49cc6e72ac924de3a88c62926726cc87c8a8c9263104c31a95a8925f24bc5458a3b04b229a2497c92f04ba096c516492f9456099452e492da05624b4632877317e524b63b6876b0eca2fc23afc7770ebe3012494c7530ed62fd217cca8314e229d417c8a72919f2d5c9d38b4289d70dd40b542e1956e0b84a8a8acc8617319c2758c650eae2fc217fc2ff26ba2f4a17fc8cf06160bfc5e648cf97820be45e248a5807a2292417cbfb0b262fe20e5c18d0462072a3f7c03d2ba20724010818b01a656ec972463586ea0dc431a43498d42417208ed55b02390c4eb9e904918be1d745f7430f919e0c3c2d18aba861f2b1c2cf8abc85f724a45b28349178e0bec5e7427397221fbc41782730eca300a183c92d061e2f2c1838bf2861f0c4c1878bc4925b2d8c5c6830b16dd24aea2c94a3221124a61bc8bc316c9249e058803d21aa036a1c0c375275d073637a81cd07020514b728318924b47341f949238446017a490c14f026623fa219c8d90be101160228432923f07b48c1491d892e23ba487c7c7203a1f943e0884d026a053c202890f2ae1246e3f187e10fb63fbc9fa491980124b72228c4511a4d245e01b88a2922b053c899491387222b72488c37d2b0d243e9888a4c921b42dc7c742878d321b2a0fdc28703f5242e10f82231dd90f6e030905107b607ec14e846a921304e4a1a901f243d241eaa788c90e92304a224c44908862052482c54d0f85240e0ea81fa908b125c0978844920312840d348ff8a3e560a47dc77115191f562f88a2309a9194e0d3849f0db6194c2af85650fa923e607a846e84ff222413f48f7870a14940c148f5870a14945f748f387fa571200cc0bf003123c61c2912a91df04d484e48d791ae1f22475d54f11d523b621c83ca91d74d4c25686670ae1239e0fd815091cb1cfc39a853091c702cc05884ac91c3020c44148df8d82237662f842b1859236e5948b2a91b34cfc1e548d78fee460a184c64f061105be0b7816d1639234e0c7803d04fe58ac0e48555017e030c3c748cf947628dc2ce8a3c919b1ce4296850c91970a5c15181ff2d1523261539061210123162b3900a9187086c80248bf828a05247a78ebc917b4a3489c46878d0e03623cec18f0f3922ee17488ab2ab922de09a81331e9922d62a088b3a8ae1ca2458c18d004d00e60218039114b0634451c0b1004d228607788829133115498948938d820e14616903b17b515ae590955d05d256fa171c4530c022b12122c49d293107de11a950081ef0a2c01e818d0b8608bc8be902d2952529417182450ad6477c0fb80e901ea03da2e9c18d1672515c75580268a8f1bdc2a385d283e307c41c1826e90c308d443046db8ca61b6a098c49702612236118927091170dac99191e2910b08c482a883703b24b2a440c015287d1e262dd87888b7316e4af7487583961aac940486b8336458a433c43908d1217e2de82332919197610d85c30496217c32e48638a820c72430c65328c5217eba2863283770dd40dd485d968a4d9242dc49f079515ce2b9816890b3205c7c248338e52557c75e480dac8a20e2405d3f3028a142a3ffc0b101b11ff691b93d68f9b07a413294d901111ec62db8a808f3f170cb94445f88be202a3cec5bf0a7d105e24d841721b242623cdc2f106fa0e4458c47958c46294a3c9cddb0a96380a1adc18d06b5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11821adc40b2e9d04ae095814923fa4e420f0d24d243d070e01e85bd046220dc82a818d12da0dac4b5855f0aca2ec412895b503860ab4157829b03c215542a988a30166030c4a7835b1a222d7a61dc647187535ee2de84611726093a6a8c5ad29fd339e70185ad0c82026486081e92de503766a88ce6805b00b406e4adb84422b6a342c03f0d0934ce0188d32978700f45e14d6d87fa4c92335c51f0cd50a3633a828c99d340cc674424f8462093a2d9c3f70b650c463348310925710349bc41cd826e0732342d7150d090bceae882f291a709e4495477b8cda234a335c6470ef50a36335828c801b101c00640358c8a00d253eca7d241535a67c190091ed5357ea2b938e83a718f40e94d5d9f6a40247c94aeb89362baa331c4b10e3d0c4633086670cc6115c1884d3f910603bc06c4745a0fe1d1437084d49933326470b4d3988120f7402b915e958300cc5604d2ba6d65ba2694cf7325fa3be268acc572c462eda525c7c114963da2450cce911420352688c4230795328e65187f325fa1f045258f989947025c8048f06973b47cc2fd860d173a00c464f821f29dd327e70c8ca3193e2b025cecf131a2a34445ce8dde9a4f158c22b91429a3f44ec2c34d0b9e0a3c3c95f8096993338248688e18992b325464c8ac11c052fe601b8bf882a708fc10f8d0b0812054c70082490f822f3c1f98fef1c3e12849fe4153843e08fc20392a703da19149c38bcf07e637fc25081531b91342e10f8d0b1c020e3c7064d0ba54e40246fd4cf5a012383a674c87f2a62035a673cd4d15823e0a65fcb73084e0d6a5cad4c1172931b684994da93270f74a8889932985319e25383f298c710ac6184c5f92fe30c262ac5272aa9083e2508499041e4c32627c40907b246d4020802328d6158421a846b18930ab42c48c4897630b3c827910c974703a40814b1197622c441328ba2988314bc88940c5aa22530c02b83dd018910ee20495112986015c1ee8da1018b15bc01383cd087614a424d856f0ce2163cb7b853b05360a9c0ed8df5018a501261cc427084a311a5fcc4092a22530c1ee94c917f130962508a5a981314a490342bb8c820aea5e9cbd30a112a86b2d90e68ed32f5455087630ed1301e3888f5697f3545c1e649898e5a26225f4c64323d501f68d6844d00f91046208849b07952f4e3cb8506979f126c20583f2979b0bf41ef8f392a0e3fda160c21f05823a82493c13b124d112622488a685c705041714bcb829258f248cc14912312f1eb9d90e91ec12f0e0c68bc2978b1a942ed4bc38aaa070a5e0c15f048e447a5dfc03f2489209e286850b0946209a5d6cdf30a963762413c4a5104d2ea600983ba973b29048b542cb88ae0b2c0ca955a9727129c1e54b918e725ca431883f7079248ca105c41504152e3602188b092f70df44bd4abfa89e052455f4b83824e0d2a5c0c2330e02308492d4b7f840603125b9c83720aa0fcc1b5928296cb1feca7b4a83a41a05fa06ec1eb2432037403546b1831a2a0cada41cb846220dc82a9285039630841b592808d5f1c041f98b390489185e35786b10c2d17f642685fc96c71c342ed45fd892217f498c4b5d889a11542ed4b59807a41540e5828909a52d5e097909e96a300f44514b4d87220c4a594d55f1bd5188e3118b29101511f6616847d13d12d16a90845d26812cc615695c295d74364225499788a658da4c5c453253d20d62209262904f426c188480b8622480422b899711551f7e59891ce8fb7199483643eb828a2baa0e9c399092e16b41f587df03a621cc4138579106a4acc308800908b61cac40546e7a3761f6cae693948dcb00fc8a196ff1316036a180c6e50dcd0be618085e705f12c862b18b20968719cc9114b31816200fc94888ab2dfd2cae0ca82129653113c7a54b21a556236258ac22d158926a611689a88dcf1b9c1e549278516249a585c641235208fc43887f92b712bae176965e95ab04dc28c8ad495cf129c8924adb83da152c8564ad5829e4ba49bb404d809a39aa566c41108c12b1686083e913512b0e21a84d4817702ec440404d9f2651fc3e08fef0f9221dc3fb8d69009a3e4a560c2271482023255fcff1103d2af6111924695774ad493f80d494831f2452087c0956f250c3014ab58446468c0474a838b7a08cc966477f90aa1dfa540c54b244929fe9d783128af741542bd94a0809b35b40264919825e47dc0018918809b01347ca4a7d9496206253ad227077529ce2a487c294e3170ca1590f694df15e422e8c4c901f00c4407496d92da4a12535c21f071d29a64d7971894cb15e45614a5da706023a52dc13d139d294e3c0883894a300bc97342f7a1de4a7417b42cd859a0922526d1f9165929063fb88771fde013251ec24b2c1a20e2517c08f1457049c0998ea4944702c4b15856a893312647a749f5822a46024f7c14114f115ce28e8128827f128409f85731e9d246e019814f04460df4099808d0f8e1f9488245739eb254e4ac94499894200f409e8f590ae504a620284990252246cad542bb8b5a0aea4e7d0451eb2571c0b442f58c960bd23c5c78b09d126d622390368faf0e5c3eb9376935f1eac1b487a2934b192c4d249ad880a0116015804485eb089417a49aba89a584c88f447d88fa303a4cfd0b3133e036a2e9c0410ba526a609c949d05ed269e3338df0934b152ca1249a3829e) (ReplayFast.packedGroup 6 0x4fc47548ed70c8e25ea0eec56f0799026600685fb0126013400685bd012610ec06285fb03862e4c04c803703ba4ddc3e791bb27a6092467881b91215077601b823f00be248c1be813312f60e3c124863b0f921f043e387f71fde1f941339007103e010c0a28f4f1f1e0f7453385130f990266062800d1d4a026428e814f26ee1f3c3e991bb0fca1fcc4888dd8813316f45c989231c2a0e3c250948b1c15013609d80398b7a08cc172885f03ba4322006c0c500722afc0068ea50bf6013404c8dd3031a0b041178bc71dc2530c8048ec885832afc11f8729157a25ec1c7863b0c8e3b24533852f1dcd02667a78145103e1f3c8dd82490fea2af2026c0c500722afc006804d1d424a9c770404d9e9e02c40a2881f0f9e46ec12482c1157900e600680c50bf6024c01c809900662afc76980b1080e1fd44578abd071e0132203c00d0132031478992a71f69026600680c5088e101c09a83a7013222d2203c523018a111c6378039001a08fc203854f0ab233e467e8ea114fa45dc9f28135074e087c76487c928be1a2c2a294c310ee0fa424a8493102a15dc44f86190c261d4c37d4559801a00e42a78729018a00dc1d180b10276156489082e5094e2aec77a94fc8ab300342a78729027603142239121297e123c10d88ee8a9f5a9c062412b81623cc412882ad0ab1026609b909e807300340628ea52d323862006c0c50c8216b411f8407001a12bc019834d173e089c04c897b21860e3c3fc87c90a9e35444fb87f70afa1b44a8186fc801b0314320823f080e17ec049867b001a00cc113838f0ff201346a885772985003606285ad080e148c2238b0b02560aec00680390e5e57845cf472f99d633b45604039a9e633bc6798a4127a50036062872f088e0aec33d83a300721f5c493848f001a1f049f247d7ad2a346c68c8ac08073031422382bb16161f5c01980391a6d1f5e6828d0715811cbe24887d68cf70314752867b0066327a33dc0c50b5a3a942038523088e04ac33d8c81190a2b0233dcea5191a5a547528c8d018a111c15d87f51d4a19ec6f04595a3be245a21dd6990189054e9c193aa81bb102c3c485bd12c20d541ad95f2818b03142fd80930386054c01b80c50b2a0374694843b10e62f3c397443b82a600dc2fd843a82a703142ca80dd01263a942fd8dfd02a6070c6ed40dd9d4a0374522928b24de0f6470490091c2d037611f85fb1d46440c79c82fd07be0374a60844f1136102c9f888a32012025c43c8fb8914735ac6b780ca9137328ca8393771136342a43cc21f070a30ea439c0930b2a4ddc3e787d32376214c3f98ef91a123bdc0dc83411d2d1cbe0498f671ee23bec6a490e70062087c3e791bb0122049c0dc8eb88b2b03142fd8093038603142ca8ea30a46031409a867b0e5e21cc43c809720123bda43cd2fd1496203a439c135006e08fc2fd840907ba015ca6488a327e221cc74b89511e0521ce203821f25fa246475d472f9ef64bf477d467b826a148c0a79377206e19ec3e987e5262119ee203814f13364dda30bc4f1291516562fd8093038617ec7518f3905fa110406e8595201240dc65192fd081634346878d2a8b2b17ec75180dd05fa110404b9037043e328c477840b0e5d037617e844f07be3ce420494c3043a368433880ca818b3a942fd867b15aa037401e85951eea380c6ad80c51ad1165606e8093047e101c3208227173e02643fc81e90c2e35442ca8f731a9a354c24c95b5148228ba06ec093159a00dc06e8d571eea3bfc45f8031043e207c3e791bb037253d404840dd847e101c3208227173e02643fc8d510b2a025c01880dc8ff321cc43c887723761fe49ee9389011d2b56752867b173a339c01e85230bf62b540c68c6d045e2f1ca618d6898db08fc5828729234e0df43e093a91fde3af4803804311452e7633d8ea5159a2b5477f92fd1f052b561138641047e101c8d387c90f8221dc7f786171aa2439c520857729863502566cddb0062325233dc23f1d4a17ec33d8ad5173a15042b08b9f18da440c17e8d891f6a362c80488ab1f262b3410e4c6d9d4a3864713882119e92e768da91491e720f6464c4ad58cf62b542a08b9f173a440c68e8d5c973b2b542a08b9f1d4a386471388212012368a56ad1491e722e7233dc67b0622324479c85410ac20bf42278ad50bf6024c0c688c7045e2ce45e397112402530c5cf8cff1b3e31b46bb4ad5847e2e7c394837d15aa04dc755864515693aae6cf8fc11b3a3aaa648c67b095e3a946488f01807e1fd411795b528ae2ce446586ab12ae1584900850f115602cc4b24c91847e32347138729026a19141be8ab4991b2c2c6468c91044e29048d3467b9d463ce468e82fd089e488433d866d088240dc651840b178a123c47785b5043e402404b4c6f82924e4499b881e918f02c409d82e526fe231c15882ab18dd070e2de823103860634966840b1ec235ea5c9c40b172506e6aaf8f4f261a02c409e82eb00fa06e2775c40b178912660c6930d027a3d8c24c473788161cda755c36b0cfd3a960318ea3812602a26f8c0fb0a4645126f1c1352de10f0e7da83c31f25373e0478dad9fd64b226d5c133045a1bcc85e4da5aa722aea6d1ce0f153e3772627c04108120f64627946b1b42112a633c4a9095652649ce4bb1a40246d24b6cf4700f125ae2058c66874b43741d2436b8816)) (q (ReplayFast.packedGroup 6 0x3cbc77692a71e910c46384863500c2024c054831122063ce42b0867b113e21e46ca8d97092a119244fcf9316c23eba384c0610c6a1ca43848e211236380a384c0610e521c243d088792d4e3df243ccabd103d1e863948abd0f9d1c261ae80610e521a2c38485730f423df23e9c14f2a3e1f84a5747cf9f5e3dd428e814f122241cc12446358c6a018404980a90622440c79c82fd08823ffc0c6848f0cf61f3c55e88ee8f9f15843e982270f9d1f4e6c18d812ab624323e7c90d029e123c48b804325c61f3c3e991bb10a654ecb108f3a8ae705242b946359d46018431a8abd0a46469cb4c890f00be21e47bd4815a34e243c02f46358c6a01841ae8abd113e2052451caa31f1d227e092868b00c22af444f8c6b011e29743e08ec7216e3e6244fc061157a023c96987c1114642dc49341af80c206ba31ac06106ba2af431a88148f9b00f425f8abb00de47a2381cb6100bd18d6345895100c2227ca75889714550d76ac6951083f70df437c81371492295c1ae8a4e835f595c341839116d5043e0f68b4080c3024c03080a8820f54346ff4061821e148c049806105fa0f7c2208135206e041c0d781fb08ca210c31a814903821b9c7d487e311ed18d617e844119f633fc7ff80f7091e3a8410f945e88cb3b6c0e08f9a83f7089c063c0c711dd06be1ef840d035e3472030c10f00c207ec09a914d0c6a3dac0e084648c6b04d48a6840d07ca18d432b8f6f03823b0231ac135229a170c113808f0f823fb431a87030382003c7b485cf1ded1c0e8798eb48c6b170c8be827701ed07ee08780612d2a02c409d93df006e5a643fa8395120607ec7b58ffb1ef907ee09a8227011e243c7bd8efb132a07b451b41bf82760b9431a94fc80c3043c29184af081a024ca61951100ae0f746d080610afe056c09a81bf08c607ec23281490dce1f8c47b818306f2211c0248f8b0e7214b43d38d570e0507ee09a80370a4612bc113808f0f8e40743e68149013247dc9c880f901561104044896503f603623e6c3e52d32210c7604465ad323af20dfc40d2a22116c08783dd21a6024c257815b02c61f340a4852315ea4d7c2178f7d1ef6192c57b41af9b425c0407b415b87ba01842068da12a2202c409d937f27be21cc23282b302b64382087c0930152043c88181af12ce06fc6c58d891da63e4cb4d95b70f9e46ec07b8ef11e2600c404841bf92ce043c0d782fd07be440c113890d108654c40df806912f6149c7cb41bf9da23b5c32586c1037e4cca4bdc2270292049c9f580690f8e3e5c3f290fc921b089c4bd812727d601a448687c092f7266c7674967821e19ee01f921d0cf506be0498107897a04ec9bf867b05fa3ce435280b127be1b2c22783df007e103423487f5020e488433691e70a6a477c03789e5085e4202087c0930152043c0d78f751f6a36246c592a701ee3c4a0d7c1410d1606bc4b38f6b1aae3af4adb87d310a60d0403e8f7c92cf1a2c20686cf0f4300cc38491e525be3e6a384cedb16c23b22087c70912ce25ec11389f70e12259c4bd8227112e024c3d0810e93ef3adc0348f6493372d84761497b92ce1c24a6186b9021e351c4bd410f844e225c6c280f7021d25ee75b8f7327d61f0400785cf01ee3be22c7c2bf0b1d259e3849695027602c49ef809326fe1194113881592ce205231ac13b0162170c89086351b49259e44b8f7116c23d9240ac8151f59119601b94c32a221ae42c2846508d60acc2548f588e13103434581af0e121b3c4a8c51d125b1f34493c22700d23e6444b8f668f9b1f3475c47098d66089c38449199d9a2d8476f47099232049c3844923885610b458047098282024c34581af006e22fc0b187090282248cb2b8ce9124d248e0a0842b0106248c570833102ed249e5798af515f210bc23a8af7257245ca491c42b085a020c58094310c96110495c8eba92331a2c0a0840d0d9e227a45fc4692d965aea44fc09302c6227c45aca2108562872451c0931292297475a489f82921c260a787cd129106be0a08037081a530ca8883dd0d7215fc0d78c0908c64c040288708835f05044cf8445051e06ba44dc64b15b521e63258ac490e700dc07f95c7256a55d20bbc9bd15de05dc510481f921e469a40acb611f21202e294849b227e35623fcc14f08ba2b7a3ebc7e528f51f3676d92091db11cbe293892c8dfb13c425f467b8cf6347237dc5c10b7e22ac1dd46e9a5d64d92368c453064d1a2e20686e88cf70bf422783df1e7200ec206951100ae36843118fd7216606b404446199f6207047ce4613801a14745b08ecb1c2203ec4b3457d9dba3e74711802b25bd156670d854f824e00ac97b808a8a8b00347118fb11dba03ec291809881c7195c39c80e2892b556c7ff443ba0ea023a203c00d2a1a388a1c7c441091e23ba160c135076a10c42209037269a5b6c4b6428d862210341ec951b051a3684227880a83bb00fc0dc40c58a2629d204cc1490dce1f8c5e5400d818a024c21d8abf001a17ec04c81dd03863a8c11f82c1179e0e3c5508e99254e3b1a1c7ce9d254e3b62160cec314d63a6a11fc2330b7a530c2b7951d1c9252820eec099018a024c21d8abf001a17ec0e18ea3006e077428e814f26ee1f3c3e991bb0fca1fcc4888e9483bb2afc0ee823f179e3b0c485838e847f248c1c78ec483bb2afc11f85fb29860f74a8881dd179e) (q (ReplayFast.packedGroup 6 0x36a46d38f890ba63c9a0d2c4970a4647dc47780ab0882120c69180d9059e2e2a0c0c00d1a023b946818227103e3b7420581811d964aec75f8f3905fa113c1c78bc4830300dc1ee94c300ae02248748f39079d05b622082fc817314b41ee8af4801f00dc7dd87a11daa01a49f583dd2986015c3e487c101121fac00781e921d23ce47bb945700663c542a881a480d31e8476a80691f2901d60308389015a003404980750152020405c816d0a463eec76a93eb0f82003cada8f150b9e3eda0b6c0f9001a02540b6821101920bf412887e3030205247728227079d094600691bb01324f4c75f4211810201bc07c800d04220524772822707ca469c77487c70a5a1f94527818706f2094410183cf017a0bf2108c181144228543f1842f2376289413091a682db02543d08ed5029210ea05cc093015203fc03a8061071202b40068095028a0e340b082a706ce0db405c85230f4229747ca94c32246162205cc145010203e40068095030209443f180c923760bf424a80b9088e026475f40b99f760d347bb4095826a5b1203ac093015200340308389074a02b4188809302c603e401b80ff020201d409280b90dd2060404a8239010602040b68321066e084410a971107e2261c15983870a622b841298ad882db08e415e842f06e102563f08fef0fc646ec04d8095080a000476e97331f6101d6006806107120e9405683110126058c03780812b6a01d40b685b50f9a11d44c7822115a62b8456e842f04ca2b8a3e6ca171436097c50a45b5806e00341d280f90436080c05e802705fa42cca8887cd030b04d421d4075806e00341d280f906f206143f187e123763fbc9b28075133e54447ca85b5234d05b615e8251085e05b41b8caef04b22b620b6cae902da2e9a128c92f085e2a245318259146902b609d80b100c2024c056912105ca0fdca7e8251224608644638017256909461b89429055a09422cac0b102764f7c9bf82e5118e53f4336819522460dc42ca40adad2a024c3e99445027654e405647d38fa60bf479c86a5006e024c058806f23ce231a3e9c38900c21f4cb4a87f8913f3eec9b68f768ff3110400690512a221fe43e7903710f34c547ce47f99f621e847bb90fb1f291f4eb4a955d02760e24030800d01260e944e7848f09523f5ca8887cd0f9e04d4a49844722ee4c54a2f85d11f4d1f3e0068f7f1ff63db23e6c00d1f623eec7bb8f9520363c523d0c2271f7512560a284950dd20e1431a8795976a096459a46358a5a13e4a888faa880f101c7d8449596362e945f1825b085e2f9a1d2c51d0a463ec21c4c061001a024c0a0955f092a058c18883a50712429405491030f2a544431a86050a4e19344918a1d024e3b745b08eca8f2b00dc235899f00ea5aea1c4c09300c2557c24a83a5001a0c440b181410e2a0e242979427132e136422a849f0d9629a42168635044e0f3c0938a1c892b05041938c09089a1c543ca849501511e5624d852908162f4c4059297213512562948c090e2a196c53343a5aabe0504030800d0126058c18883a5070a02a488186050a5e189c24a86359dca3e248f28fc68c4f03e40be81768c0b3ba47e591e51f1912561139103001a0c440a0852f284e0f3c09389b11442414428e951112590f3e75f88971dc50e960b18a1b0152440c23a83cf024e05e4577852f085e0e947744475824e3b921e7c227024e3b7475f851d049241cc0c243a58c9a2bc2188c149029e3b720d7c40d072213448c786570e7214b4421850b0a1a10e49ad921082a7136c27b8627079d031e325864f1c5d01860638061012606bc054910307be054a0fdc14329e62a120d7c0c700c2024c0d780930152031c030840d012600dc18881fb07221ce42968843010612f40a1918f0a1a142c0778aba83f70c440638061074a1a0c23a8ef3046e07ea23ac3a5081a12f40a194f319d22a343e6818d003603bc543893308ea020c05e8a92874b195c296879486231acc06341fb897a050ca798a488373149c2918e1c835f1acc05483dd02a7210c34184bd028653cc8d2412994ce02a2063cea5012602a403083111de606bc8818f3905fa11040948153018e3eba0a9c05f0a82054c29181371a5d054e78793ab0f9221bc3fb87eb05ea3eb2094c061035e19ec17e950722060c4411b8ef302521ca443c837d03f63e4a094c14f0a3a01840d7867b05fa541c2209103062208dc779815306fa268c09481fb03723b0a0fdc0930ff211748c88b6c8373018418881af220619ec17e844102a6053c79c86a507be08dc01f809324423ffcb88866d0a7248fc3028133282a28720a9c14f206e3cec0a98eec835f0c447518061046e3bcc049803703f61ca40d783a51e363e6c6ca8f7d026600c498a8a5d25be1e840dc8b12874b018404988790f421a2c0b18634835f01840fd8729046e3bcc20683dd035e1f3c29181370fa63c6c7be8fc10a9a4fb20fdc061046e3bcc1d2889f092a017c1be8133011e1f243e388130fca244c29186f903f626a4a578319091e0514b7a49139e1e3dc42a887c2892b14740a7881f092a24365b08f3a913f0e9403082371de6024c3458163125a18d628e814f15c214bc3418912874b018411b8ef3081a54441ee81af0c6a017c3848523026e0e944ca8d2e8e133c3c7b892a71f5918d622d851d029e434c23284958266023c839891088cb) (ReplayFast.packedGroup 6 0x49bc0ee4069854a0a840b49568809f003c01c8737009d014e6c68d8f265d013e0298039001e00ec0068a451e720bf410e855d0ac6110405880610802013c5b08d9b1b323ec478e88ab026a00c41f592dc80c33e7481b8f94807300ec007803900c225ac0344099ad32386a034c00d00d23ddc7bf89ad1c0901a60068069229e29447d84069801a388c4da8e1a80c3003c5e78f4f028a003401d8039001e1c3c1fd840900c23db47bf87d11c090186006803300c22d849158e2280c300347088a511f39015e00680568073003c4b58038809b4fc47c6403980a600ec007800d007201347bb8f7f0446207a026c133001a0e9401993d30f8e1f94026844726c60784247948b10f1013648a8fb08073014c01d800d00723ddc69c87ce807300ec007800d012601340928039116d0136007803b001a024c02680331e9a4dcc02f40579f622d847ca40538126128402b82f100a602c409e8f4f006e3d6420580991a4a54e415884992549015e250803b001e0034049805307e202c409e930d1e9e00dc7ac84090816296c5c28d252a72113415880f101a6185402b87031e85015e192950080a712841f9800e8077003c02b80611d4614ac32a8a451e720bf41ef803b00a602c42ae8441052e0a8c1f3921d0b16240c5b390371b25018602b800f1d4600ec056405780c2003c2db840d0796123c2958057026e01a404d9363020d026e007852b0b6e10341e5848f00c2015c03481370a460bc4254865526c602c401b837d0446517c04784410f821f1c41287e5203a061c25d80f908ee1bac06c94370bea17c49aa8f67053a4774a8840758b3a2f6a034c137029e148c81b890f00ea4e543f0800126224d6202bc061001e16dc20683cb0942123c295805700d238547b88133023d01a628e814f00ea1f0409992ed27a637f202bc00f0a5616dc20683cb091e128403080b10caa00dc04d8f710446228c29585b7081a0f2c2508d81095219547f6951107ba015c03487088137003c28e814f026601d43f0913280eb101432a8fef109a026c27782390e5624aa030c00f01260184054803f0162195452283df00a60a5c15183e726fe4874481813b02a234d2030c0611d4501c6690853080c3003c2db840d0796128432a852b012600dc03a80711ff6018405c89b51e5902e6206951107ba116c8694071801e024c038803f015202b62db840d0796128432a8a4507be014c14b82a307ce48744738d8480e33a8c00785b7081a0f2c250852b0caa024c01b807100eb06fc02f4071806e02c400785b7081a0f2c25084a90caa3fb429580611a5a2434a8883dd00ae1194034cfd701120f1c6334061806e003c2db840d079612842958655012606fa029c5b7081a19547f688d91e71003e04980a9001e0184006805300e22af403a80691f763b9429181490dce1f8c4324069801a0184007805300e22af403a837d006e53cc04787c90f8e1fdc3f280ad0a463b54034814907ba015c0bf860d217502b600688651daa1be469791770a823ce475f40759e9a3ac42918497108e23bc0b68f3680e3014c0078061001a01d4294803722062af4056837d026601c47728f890292513c52e87c90f8e3e9c3fb87e507ba015c5338865025605fa038c13306fa003404787c90fee02e4080817309022974038909f1eda4c0402b812b8c7642ea080c133011e1f1c3f2800d10ca0f3a05cc08f0f8e1f94006817f02920f3a056cabd001a1ca479b88971eb501d6029800f00c200341889103157a019c1be8133011e1f1c3f2913302fe1474240909f1efd019e758805f23ca3cda029c00f00c2003403380ad0816129c03a803701622af445b80b91f76369c3948523234e0df43e487c710261f940e691331fa20514296950f0a120b741768319062e1bac13e80d9086a014c48b8191031a08240ca8f27060e0a0495e96cc8173003455e8037011e1f243e3886f10261f9480e80b906fa04040a2818314ba148c69c8f94820302c401b84a708160034a8790db04ee0b744b48319062e1be413e8fbf01b20bb429684410a1210d40298917031a065478a88ab113d02e6205800d1e9a148cb4c8f371e720f7c1608b930a8218ec1cd4075815a024c09e8074815b003c030800d015a2af445b80b902023eec40f8fc6820300341d2808f0f8e1f9480e9133029e3ec4b6d8441088e0bf47bf40b9801a20547a640ad80ce003c0498037016204f47a78b85184a034c69280f125460fd410784210111019e0078061001a024c07c8067095e148c05680b90e525ab455e944b234d02e6253840b09be02c401b8523095e03e455e88b7234e0f9421d87c7028a1f94a8790db21c2061c13b812b01920df417e8f3712da111c0408794815b148c257800f00c2003455e91a7103e1f1c02f87e506fa22dc0c3406781f2003c030800d012600dc05880ff020202646c68d8f0f423d3445b837d011e1f1c3f2818702fe0e940a2812b2a1e0bac159819103aa066c0334099827a2e1403ad37f00f901c61ee800d14ba592c9698f6c801f02b41c48061001a024c04a80750152003c291818102921b9c24b8099108e07043f1884f11ee060c1bc807104220694128844111de089c7e880b91f4d094617e8f6d01723e32108c5230132101481b84772b2d069630c821d1efd01c62918847006e058c1c68635034a0954113821f00e2)))) (q (q (ReplayFast.packedGroup 6 0x1be444d4181872e483a0a7c72507221a0c03c86f10c9a466c5f94149865628ea09bc37d0df20c62039cddb1c060e5470081fd00e6269432b8e06823f375c3798dc6821348247144095881a19542db8094820f081482f8aa4819f410406740998d4249fa04acc13119205aa049c6672ce101ce1108a8080cf003c2df845080c310343678dfc80a7086caf18abc809b22aca8d403984662b2a011c42b1681003e25083ca801b0184029804d001e00e4011800d012a019c039814901260704373854f0fc6384447b83d927e238c2049c00d0ab101ce0068ed52a1a3752033c00d012a0c442a292ed1baa386c373884f042101860078bcf009a008c01c805310420034309857c80a7019c026800f1a4e00e4011800d012a3ce41ef8a4505fa1104227806108164fc4039814900a61b9c24b87e311de23dc10f8f2a80e7340468192fa80c30bf422083a3001a08740308b61034a3b72033d103009b008c01c804d00ce060400680730a9e3812039c03900ce008c0068095009a047c04c40578b7a1e42026c057001e008c01c840b001a019c04a80731d7e3ddc0a481c10dce3db43f183dd11ee0132039c00d012a00cc9e987c70fca453484f8ed502924b7c7ca95df07ba3d34a6492d1213e15042238c3f1f6e4a9c78a4067801e2f3c02bc0930152019c1f7800f004600e400683110126058c01b8993026e041c08480570a82053c039863b0cb21814293892315e901ce00780230072019c00683ef006e264c09b810700ae04242a0814f07ee01cc5d7937b0c0a25fc5a6414f87ee130c21785f0826f00341888ebf1eda3dfc9b2885706810426006831100660ea49688819024e3fbc9b28eca80cf003c033842707e5019e04980a9001a00e4007802300ce0424533810700ae01cc30283f307e2493c92b937b0ca241fc1894073a4da1c44b7583f129d210c4039889880cf003c03385dd084e0f2a033c093015204242a0800f004600e40068a67020e015c03385ef0e221c74536902f169a1812033c00d09aa1364220812502820e9c0338ebf0ae63dfa084c00f084a0fca083d6990f9d03c620684be815b03c40a140458b9617c201cc0930152003c022803901573ce41ef804f00e302ac18240398126003c0118045020200e401b8ba1015a53cc0a1804f00e20c1404181af0d062284499909b01de21ca038c093001e008c01c8045020202b4027840d0caa16dc08380710be102b60078093004601140808ba10072103432a85b7009e02b40788c1302120c14041873f0b6e103432a8fed06aa0f2c03994992d6e04da084c00f0b6e19542068045009e02b403880f0815b003c0118039008a024c080804f006e19542db80ad060a021404188a102125adc80585f10e320cfc9ff4109846a59a2056c00f015a08cc80540ad801e011402780ab881a19542db807189b6304a027c40d0caa544437e8a66808b00e4007840d0caa16dc011809302c6013ca79814300e2011479c8a4505fa113c0348c130e6a12b425f4045801e00e4049802302c6013ca798143008a01c6298830501060e4409540458b6e19542068071006e5cac7f683cb26a64c9c39a873b095a238c21b96ff01b601148ef85530be101c6a8890b310e623b4235404f8072003c02783df00e20c12027c00f009e03c401c80ad0156026a078c6550b6e402c1a185f08137103432a85b70136241c11a93b0815b19542db95112986299c2bf85310e263d5c2f8833d046a5adca5196d90ae1013e00780390126008c0b18037081a19542db804f015614c45d083050106228481a8bed2a0e4c9c36a812b052a05dc0bc81cc8157008c007840d0caa16dc3898f570be208d4056404f806e19542db951129860f7453390b3133e21cc928857f0a620a3c14587130e4e17c201cc00f0b6e121c0078039029e10342db804f001e008c8818039024a05040a781bf006e103432a85b70e2214bc7ab926d2cae03c446480831fca02ac3c692131a7e132425f40ab8caa1034b2b80830b6e49b42a087110a5e05240929103006e3fb43d582cf0d320f2c039848f093a132406c94590156460442e810904721f744f9881d063a3d9a0dfc40d0caa16dc0df92d127a615043e087c70db643cc3f289191d8a2484753414f8caa299c26291ec807300dc011800f0126058c01c814f117e07540a48127116a287c289847b060a020c4d841d58046003c8818039029e10342db81bf03aa013e02783ca83ab16dc388852f1eae230c26e414f8126058c1ee965707221a0c5428aed029e04cc02f41cd937626f423c89be837f3ae45b08eb48303003476a8ebf229e37520b6c6db0e2214bcb2b83ad09b905a634f85350ae104de27984ff110504ae14a89b10c4e286a083c95909b64c9a080c52d0e7203c4389870b0b6e195405487390a5a10345339327035e19e43d486cb053a42a452140f18b6e19542f887a70f4602e616a8286808b1bfc20686550b6e4d4c25684392a224c9c3c288c1008902b647583ca8137304c46493ae80d30bf41ef83db2a21013e24e8469093e103432a85b7174200ec2f884c3098e011647083048077304c3a485b3054e418201cc6551bf1008e01c800f0e6e003401d804f0072003c034802301362d842028e11008a3e5204dc00d080d008e01f840907b2546c6d08023076e113c2228b2080d300e4007809300d2) (q (ReplayFast.packedGroup 6 0x38e2120c00d0481223e0068e70911700347324885801a334a441c00d198d21e60068cc490e700347394865801a38ca42ec00d1c69215e0068e3e908f00346d74831801a38da40fc00d1c7520560068cdc8ff3003466547e1801a36da3efc00d1cd51f760068ccc8fab00346dc47d3801a36ca3e8c00d18fd1f3e0068e408f9b00346d847a1801a38f23cac00d1cf11e360068e7e8f0b0034742474b801a3a4a39dc00d1cf91cde0068e568e6700347284727801a39a2384c00d1ccd1c0e0068db48dfb003473646e9801a36ea36ac00d1cc11b0e0068e768d6300347414693801a3a1a346c00d1cb91a060068e748cf300347474675801a3a2a31ac00d1b79189e0068e8c8c3300347314615801a3932309c00d1c9518460068e4e8c0b003472145ff801a39122fac00d1d21176e0068dc28ba7003472f45b5801a391a2d8c00d18f915f60068cd48ae700346724559801a33622a9c00d199d153e0068cd08a8b00346614517801a336a27fc00d19c513de0f6864504dd13d6ba6880e85db100c176418b8516062c0e444ef85222202264c71128f1062e0c588d2894b106cad7871b0b86413424d803a882719142094495826650d2232d4dd2e3e473c4ae411ba246046cb4e87de85834e5c3e387e50581113624793628893006c00980d2878b0b1c04843618496170c1fe845d0a2a106c2488825109a35b427481450e56029431c804307890b1e1fe845d0a2a12443e087c7109a549c80e8d6d09d216bc2d8921f0a2e12ec1b08449277103ce4aa847d2a0e137c84d80f3185a27a457b82c7090a306427b8c3106c2113434086650d4a1a84611896f185e1ccc453888f11721b0c614908f28051136a8384f509e2426c1529507086a1aec2ed444b88de5b2c2349507053a199c8458954871325fc6284287844e0e220b1c00d007218ec32386412602112c2188a6707de058c26c84d7089a3a447418e710e2a1ca409995070a3a0a1a226c00d0c8a191c3888e8c82c700e4006863b089610c41f78a67260219143208647089a119424381632a0e0bf426a87111cd1121e0068e8082c718ec533847508ba058a23ac00d1cdd058e28e9103027a058c4a38afc88cb00348818e64889b003422683f11d0639c4006812527a61f044268341027a38f21f8c71107e111360068e911d0e0fc428e871d0d39112e00686450c8e14bc74643f187e20fbcaa0821b0fa910461139014880f1174b7190ee861317ec26f851f131100e601c83090c82101c053800d089639e420896bd024e1fd471c4411801a373c80a84108897029c00686410b5a39143f987c910de3fe4ac884118a823ce472f4309807210442038308882707b42ad4309814e003420885fb19a2335473d8e790612397c79c8a450a8239140f685bd06b639dc10e882d1cd50c260068e790826196473f800d0bf600cc12487c90f8a1fdc40e83091ca608fc73580351c8a0ea42a08884861300341bf830904d607b411c90551c89104e00683a31cf209243e487c50fee20742098e53089608c49248e44889716f42fa85f30d3e462400f4413801a16f473c85fb047e08cc73585f30af22e52208c0a7001a191473c40399c2e191401c426784460eb46f74039807238642d682671bbe4e2c70b4267801a00e470c85ad1b72103c20382670f921f044378877104a3fe42a084111bfa46d470b83d91c124b041ff85791e7a4acc70a8611091e116c395842b0a0d104601c8e19080e099c3e4886f1ff2152470b42b385661d2c8cf4267869a023c6fe812504ce5a2201cc4070822104c6ef80390f921fdc8f9826e807316f46508ca50492203c6fe96892d72349c01c4413801a32846528db920aa095411c89791bf910461be8412880f101c20882271c32088c209cdef075a0e1470e4411814e00342fd8410880f00342fd8407014e10461118227043e394c73d86b11c89101e203841104da07a4111821f1bde56d46ef4411801a089c70c8db9194232943f891bb0446087c6f78ddf293609546e6944f1bf9101e1138e190472415410f8dde86c70d8c1e544058ede307a200c6730b8a49021fdc5bd0462414c41b818d11150fd625780790a4a053a1b1c36307b6141a1f5c675094a0f6c346850687b7129436f83ca879f2d542178b46878f124441843ad8cb20e3a1d3c6472b290e6e32285791a290e3e2de823317550e3689c8b2b0cfd0e260478feb0bb10e1e2a08dce86e34e5c83988f6844300fc110930e86db1cd4993432596f610ac5c440b588120f646d0844b0822313c98093f7016a4c2218bce211c2a37846998e24845b16b4116900286232ce45d84307801a3a22176c51d029a4f4c3e087c7109a1f94acb9311213d08ae018822a85d704e454e422b8456152c6d6809085cf125c9b142c18a46438a147c22329090a1e22e8aaa850303ecb214267851600fc59c94572b6a08bc2b485611196255c33f88ab2ddd09862d68641218109562b381ca84a3099c2ff826e839700f45ac8059039508467ff81dd04220822110c44f076908262e1820884233fd40ca92208413084c872823705ce0b948e841dd9ffe170c1da83b3002e41344d3821321ca589425641bf85ba06fa0eac5b71fda23620e6d1ed095212ac05884130caa16dc7f6803d1dde5264aad86930be1070632a8048837f04cc8bf41af9c560f9470b41a586fa) (ReplayFast.packedGroup 6 0x86c22082571c2a148c0d142579342095c70442cb9c3e268470b42578a3a101a0e0c655081e095c0ea856703820a8c1f38445195607f4a26815084af103c32a85b71fda095c1dd84b30596069a12bc1a7002e092c9f49198838319540ea83b10965068ea308e1481bb16f41ad865927e2559c1ec870b01b905a6207896309a904b622e838880e707040b480619c06089c0308dff04ae37240e081a3025a3814381840f1936325c0a6812700e605049f587c10f8e21343f296511c0e1c54297942709b207441fb851d068222245108dfb02ca0afc7ea40739bfa095c6e48127038204b470287032b5e376c01880910f9221bc03942579c0607040968e050e06170c12595af05ca376c10c81890b9e38020e0c12d1c0a07046fe868b0e06095c0d1812d147a381212bc1c11bfa1c0c0d18061025a38142078901049649e441c880d09d63f941ba81650db60b14073825683831c0c6f5813306fa088c0308dff025a381464d8c97092214644b391a713521bac37a87c90f8e380c70387eb0fca069ca059133030e56cc2a0814501f2372425484ab293238046ed81ed000a22748cc827d022611220d1c42d025a38140e081a31bd6089417087c92c410b860968e050cae381c0308dff0a3e068c6f5837f03821bcc700863b0efd068e0d18dfd025a381432b8e0707ca07020d1c12d1c0a0704113812d1c0a195c70381c100c237fc0d184a11b924fac8399650834704b470286571c0e0e140308dff0a3e10bc5bb8bd706720cdc26c4061825a381403087030346380c0968e0507ca381c32b95a684c320e425385031019068e0968e050e06195429581a702d22034281883882d31c0c0968e050b6e1954207824b24f208cc319900b02d24ec2096c12d0c8a3802096c2611c06068c096803902720df455a823920aa376c2098e0084c304b401c8261034704b401c8deb03460b841df8e030c82089c8d387c910de3fe427a8b89045e1e4c70044f5825a00e41df8e03044e469c3e083e51c0e19040d181351bd614b44c18dff2c0604ec46a43bf9bd60efc1d68e06877f1c0c0968039077e469c3e387e50f921fdc17081351bd6103c32388f1003a027c80043bf834637ac0968039043e376c2de83ad293645f44b88e0713060c8c32388f485c304b448a41a3825a00e409a81a31c02196470182271b9e15042d6863b2716376ca2b8dea834710bc216812d00721c0c09a8deb0bf6103c64d8c971c0e0f941c285251c0616f411983cb077e068c6ff87890e8e0b845b7821f1bb60c864a1945685c3381c1c982d5129a0cec54a41a38e0604b401c8e0707ca380c6f582330b7a14941c2842f026a17ec20784df0e5a25fc55c8bf5171e0c8410f917d1bb504b6096856b1b9104b61708deb0346380c381840f1936325c09684f51bfe126c14386eb16ba4c2227ac1a31c0616b49f595bd0f810b860d18e030b5a15ac6e493eb0f820b84ade8dfe85c3068c701856b1b92049c14386eb2691068e2ec8703081e0fcc27d84a11b92068c5b984f50a5e0b8227acdff0bf61c0c2078e0712fe1cb46f58e0706fe376c70081fd03da0e4459141a38e0613ec6ff840f07e6127424f85fb1936325c11983ad0e0238040d18e0729321cb46ed81fd03da2c3a170c1270bf61c0c20784fb1bfe0b846f58b7309ea376a170c70309f61c7411983ad0e0205040d18e07205e0b822ecc703081e326c64b8227043e088c7018ddb0d5e37aa2b5c703081e12842b5822707e6380a2b5c703081e003c64d89891c0617643e4808f011a4eac09980291bb63d3c6f5959305160554511856b0a1e14dca1c45d99312380c43785d90dd6265470395e716512656250852f2315263e3018b48930710bc6e48513131e00e4294852f1bfe381c20196510e5a260a4c7cdc9024e144c381840f092e263c6ff852d1c0e191c1c283e51c0616f41e584f113362654b1691c50fc61bac8dd8971101e376a4cdcbeb155a0e4419b833b2aed265607c84af0a2611dc8ac945f0722086cabb833b01324eda4c7c1270a26100c0a686e70fc6213cacb9311242a07824c4c703081e1c3a4c3d0470151218ea0e821b0492425c3e283f7103a218c2f848cd881e129c0ac88cc92f70fdc9934979893614a484b496d881e25fa4b4cac917fa4f445cc4967a34e407c08c49658caa16dc953896525a2150480585f104361bac9e987c7203a1f943e487f7006610344b394670232123c0d386e892cf1f5470e8e0900ba193c4784965824a5ae409a8ddf039a382244ad0ed1e25026e44a809b20152546a0581a6928f0e141c983a6880f0ff4203494586e605aa499c4190f1124b601c8e1a925747e44a28b0904c62c720b9c9d917ae05cc5764927870a14948fc8b1c924734ec81249218a3a149c349491b8c7a18fc313491987be1864ae98096922b148c01c4913896250ba487c6a10cc52436216842f1835241e1679039206640bc21692f4920711a42378667053a1b2a1abc3570db523b632a939e91d75224a98930891cf51dcaa340118022580a470c6f10a4a193447a8ab306763182425c84b2ae1234e05e80888d4b1a9455348cb807e21aa27cc4f92885231e293864d11e1003600696bc91870034b5048b9801a2da245bc00d19bd22d60068ce0914f003466448a3801a335a450c00d1b7d227e0068dc09137003473d4899801a))) (q (ReplayFast.packedGroup 6 0x377c1338249257200f43e487c50f8e1104409881d0fca0c742a085f110c21bac37f96891bde238c1be831b231a061a281c52f0e22218a170c0a9020e01cc0d3848f081a19542db8fed0a0609b47158cbb0a3a4a9c2a18de912022ebc170897317061a0c1c884cb1511140e0548655020e2e8403981a7091e149c2a18901015a26142818e1e8a8701cc298830507c250f41de8ca112ca385a281c64f11bd13e624981a689eb103c1e544b58b7a0d52254c50721364c2210ac48f07ee084c10a801d05ba57b405244938caa20e41258d21046634f40129193003a4662177c05d223e1064050850107ae15bc162951d04660bba245c3d708b64e5c3e2883d20fa148c07d9155091647d42d18c5688bf14b4215842f276a236a21ed5f126f90cce5c986290f0506ae51c84b506661a642cf81aa847f10ac27c41e581525a6420581e50d1a1fe43ee8d2b1e71079625783dd2a224fc42318467087a1c9c29185bd291608fc8ee84f107221ccc0a181e510b910f6a888463298619c420583dd1b42032c7a24435a9be4e5a203c6192072241cba087cf03da2cfa1ffd287012d0fee10f8844873f1ce432b8887112218c42df80ef073d074e1ff81d280c300cc015806087cf126c20590d9235a10d46fa43bf844e59dc8614389a8822b0a1bfc7fd23ad0d2e1a487aa85eb10d4077909b054a016454b42458d2e1c7a0e3c875038d01b603693d283ef16f45b983f3167209140fb406d80da1f12170c5cb12e509b634982f504da3e7c17092e11f910b8634982e105eb029c71242e184da3e7c349840f005651d44028fb30f6e1c3c8dd8d551dbd09b634980a71c4a09b47d988211f020b847e4916b0f8a20748128fc485c31a4c1368fb310423e04207870f1dbe513c3e2907d014e389407d91bf1f8909b634980a71c4a4e5c3e487c50fee20741368fc505c23f2432a91ed0b6e24c48d5883885c31a4c0538e2503e6089c325902504d23e0411c951b07b2447c227946d289909b634980a71c4a4e5c3e481351f960bd478f82e1265609b217ac693014e389417a834b1f0200fc1ec83b686974e5c3e2881d2a8e3f1218ac6eb13010bd634980a71c4a150407d8c6885c321bc7e482271ff246a42a0945707e909b68a68f80847b162c318423ba6fa208c3e5916a837f189c2fd81bf063a49242a083fb0c2106fe3408627103220949608bcf0d25047e7c78a3f1f59043e20783f70c560f6c28840ad9ba20d2c08f8073213e06fc6e6844125a215040568549021e15346e98dd71b8a149c1c2864f21461a741c89158837f047c2238072815b06fc6e980ad1ba106fe6e8834b023e01cc9e987c5103a49246e292d10a8210b4446411f9ba202b402b8dd3023e37320c4c63d14dd047e937811f0293043c6e8411f9bae0d2c6e28dd1043e07b446b880e821f02b46e980571b9a0d2c42386590a5e1c44823886300e60f646e5926f1b8a07f440781ed0f921f043d78825021e3754322857925665b5c5a0410f8742041a056c0ad0696089c04787c90fd61fdc437864b108e043c6e281fd045607b42e782f51baa06246e386572326052494a410f815a0d2c113808f0f9221bc2e480571b9a211c0878dd51b9e408c2a0914900e5043e2078657049656bc53840ad8696089c04787c910261fdc4238dd72a06460c11c81e903da37140568dd52b5e45c40df8dc6815b0d2c113808f0f9221bc1438dcf2046047c2a090c500e5015e02b8dd307ca043c6eb40578696211c02b821b0446087c6e38dc524f20c541d69055031a37540398dd7047219149e983850f921fdc72c826c80af211c20791a70f921fdc0568dd50476371402b823c847707b420991831b8e0eb46eb40ada34e1f243fb84af0696211c32a81a7091e08f46e281fd03da08ec8c185411bae2544056830f0e26230441c423dad3223bc41a80728477195442381ed23061fa46eb81891a4220e47f29294821f5a640398523095e211c2e482270c96469c58a87c91b8e21bc11d8dd50cae08f42ea85ab049656bcb948dc503fa0844215810e847b211c2078c87190615042a58dc500820c342209461091e1bec1e5423b844e192c8d387c90fee07c43e0882510ee21bcb4c80730a460d2c6408c850b5a0a1c54f8dcf0a8e1bbc6e285410a860c348da844107b251846e5849320f64acc32f823d0476117a12bc39907fa4cea0e0ce1f03471cb4715416d9b8e017c4288dec824352042ae903118921624338911f054e23640b24107881e19542db81a71fda068c08383d9289a0c1421c8121095a1b8441c412187b2513421c840f093e172c2228d74820f068c20786550b6e3fb40d38121093e127404a926d02da4cf40928c83193a21446534095834e195404a85b320165d1408392948243103c0d181a726a616dc32a93270dc24744256843d0242195480593b1012a1c4c0a186e48243086c0d196b9034e4d4c247840f0caa16dc0e093270e56095c000800901221f043ec884d2c3e372c28e812084af4c9c395825705c238244288dcc85c314648d387c10f8e21343f284071b96053498884ec8383069c433821b03464d4c24785b70caa103c70a88ef0882498c01f8d2722864c9c70f81fd1bc20ed404a873503da10ac4718b370aea4bfa0d1c1a7091e16dc32a840f12020704009804300ba016c04f8aa50c661cac830900b0776) (q (ReplayFast.packedGroup 6 0x146406e4215810e08c49f180a904aa01cc41b82dd0b7a13d4083855f0aca4734aad892d015a5ae49f290a12ad5068e04382310b7a02a420781070bee068c06ec92d0e3a2dca05cc0870006497c41b4087800603743e6840f020e16f427a808724be1b849d1874d048e44c2043c21501ba08a46f486590f9a103c12895671bb20df409981071bce025c32285bd1912322c04387a7151614bc0a1892d11b25a640394087842a03741148de90cb20944ab3809703fa041c05c808684a303741148de9042a37641118133020e000c6f086eb0e22259c49640878cb2559c3d1842b010e4c1a114c0dd0f9a103c10a8dd904460df409981071bce000c6f0874f0e5a25fc209839116e9085606e87cd020e379c20780970c8a000c6f083ad12fe37a428f872d0382318c18441c1885a486a0ccc90d11b9000e0e080dd03321f3408384fb125a0eb400185251bd107060cc80dd0f9a041c6f3840b012e191427d892d0b7a2e4cb5c84f5091e24cc6ec8143021a0df455a8de9047219641778ddd12c22992086c6f504460b82001c0dd03321f3427d85bd17265ae405684f5091e041c4968355126632246458233038201cc1ad85f70dd61c64abc867f10820654a3387d9042e000c08641c181ba06643e685bd09f62e4cb5c84f5091e041c9b1892c8333102c6bd8107179e24b409a8199153201ca0ccc199020e24b42de844d09e9068e27a85f7091e0c520ccc40b0fa216c42de8d7b06420f2a0cbc94116e1052632c850281bb066432c838f0332065c0a48df3191e324c08392a701ba01ca0cbc031033219641288149032e041c0fe821f125a02a409a80910f821f2c42681c11be659546fb915d00be1914201851912ce08a447e94b516821bac977883b047210ac30489ab034507061d68198834753045a741998152066412883cd007204d4499840f0bf6203c20987c10fb216f41e58b93015a068c7848214834709441e68039026a203c3e087d90f921fdc2fd8413032e07f40da821f081e125c0d18e2b0b7a0e1421983ca8347087c0f690c711d22c3c305860f101106662078251079a00e42fd819712fe07f409a821f101e1f243fb8199085e104c0d18e25123e387a0d1c51916122e3c0f681a2833317ec0da819703fa06645868b9b03da0702209c54d08250f360188251032e087c083892d1c5238c4068813511ae0242128c0a904a219642979047081e1c440a4886300e60f642de869b001e2e0c6fc816c84a302a4083840f036a09441e685bd043e00c400783cb170602b404887c90f821fdc3ec8433070a38ac0f69255042910ce135823904290f362f0854d0826003c5c14251820e06d40cc81491bf208a60cb81fd043e457458641a98812544a0a4c0a904a201cc0998107081e08a4018819706fa02443e487c70fee1f940d483cd196a32e47118e2901a2460c1378e310c7616f40a443cd835200c41288073045204cc04887c70fca1f243fb837d020e103c17884f7195632b470f85470b7a19640a4c149125a14bc93686a509910526099851912ce56cc3758433029106a6018825100e608a409980910f921fdc1be810705e20f3427b8cab195a16f406e84fb17260e440d4814314910f36128807304520df40cb81fd020e0bc465a8cb901a203741c88b03079a104a128c2510929151e0838e2909be103c4bf83911c56104c3968b74892b08a40998107081e241470f85bd09f60f2c226892c84a3041c1be84950f92204c3fb87c1026608a41cb840f25a224142a08e29080616f41e5848f101209448b386eb0be217dc32c8413820e06640d484130ad6388c28f842f085a151a2b5c107033206a420984270ad6387c396851f12fe167c9e8842f1571167e2178bf48ad706640d481070bd6104c213821b036a167c4968525234e1f243fb8855230607b42b5872d0efa16844bf842d184d167e0cc81a9020e178420984270436023c3e487c70fee1f948c181ed001e02b4b28856b84623782209ce2b082638c227cd5630121104e1198079082613e22a3ca9527a22f5a0d4c1990bc202a434d8b93085a151c11981431509066608381b5033202a42a683cd035106d60da8e2b0c8a38c22a6c2330d050f3609283cd098b04d449643cd8d36179c60441a98332102c0d480a9130e086c08384c509361a6c47583630bca179c1e6956f12d2481c94493d117de2fdc3b3882f1c5513160cc854704662a2c4b58142879b2fec9e88ac68353041c0cc8529125a086c09a91a70f921f1c3fb87e503520e1447b962d028a03e40da826b047210ac054911f01e640ec8ac41b58c8e193c71441a98332041c294892d0bb632ec65e89332d3201cc21582208333041c2a68e311c561914136851d046625f42a68e2b020e38c42a3856b0c8a176c2078531085606a42f291b90796003c0cc84c5170624ba0d4d40310fa07f435592db035206d41e6847c8ad716f49bd454d820e0e142cf889f1c4638a4207851d0c9e25fc2a6856a8b3f0e1408386470152103c4bf854d0a4e15ae8ac8bee8a9b40ec1c890a506723f8c293893708562554928847c8a8f08cc1c84543a57201ca27cc2311bd10b862928267826a527a130c4b12031041e05484f9020e10342db865507960984054410781520b840838073034e150c247943d1c2a385c28e82668a87195428142678b6e195495396990a06) (ReplayFast.packedGroup 6 0x386205ac64d2b11021e00280031c422614717405784960842026cab3085a2a5200ad031145100160438227010e001400a80a9018e04d48d387c90f8e21bc80e80b50a5a10ac2178057112e01cc068804d0c960ef46988a9b177e03ca068c6f10c921a448cb404d837a32f465d8e13291e013205ac00501a2210c06880c7234e1f1c80e80a9002a021c02b889700e6148c34e803f294e02d2068c0c7234e5a6403980050152148c3e387e5203a10b41ec80d11a62005402b87c90fee21bc09a80870006192c902814f03e20c94559819927a20cac19e83430d7e2fbc5e88bc918c20dec82c40d1826a102c39c88cd015a55e437587a70f460de416a81830d960514332897b0a19031e0548015000a021c70b864b018e034421695a71c2e06e470e83850d822fbc81d819881a3385c4219047037238741c28152818f021c00a8e17112e01cc296842b018e54c481783b2818f005470b852d1c3a1b0428980870c96066205ac0ad27260ed202bc1af010d00560548005002a14a4043840b00061a6c2d58057018e10c41ec807300c2225c4bc8e2b0dd619348614057800a1a6c2df8015093614a4205800300ae01441f6850710160f9c0a0838880af001400a8529081610c498f83e0802b14a432b9657102e02a40508b91049e0f82002c08700ae0bc400a889f196e32cc714864b112e01cca538b83015a023c3e487c710de1fdc3f5901d03e21b444968523092e55e49c886f70dde110422191430a823acc2d787b31e021fec6f380d101be001200ac087002a02d45c180ad202a373c03985412292450c4968441123902d6b4a8056802b015c0438635002a21c43e593eb294e374200ac087016a2e0c04787c1015a00542d686410baa150402b945721ba01cc8a483d9125a4a6c70640b58c6a529c02b4015810e19042d685d50a8232b431a8057016a24b41f28e2b0a5a03846e884a702b24a4c39e816700e64374172959b031a08bc0918243002a071a0b3c3b7002a5a92070d1a70f8e407409a8497265a23bc0708072816b021c32085ad0bae1bac9a48057816a015a083d1b500e502d604380030a2614a4296892d036a2b141fa4057810e000c05a892d2d12469c3e487c110de209408382871ff246a440085410a921f4c5d68073236a0f646f681d32566015c22d938c820f24b48d387c9102621bcb4480871c5204246fb864b00e606942ad837d0df20c6cb078de703d209f42a09140816b021c05a9309235a1bac0928287011e227c71487c90d36192c43795ca816b110495c8106810f102c00188a1010e10b42178e270312195c71680b52e5e383c2bc8c170a46386424d81670e522af41be8b7917b20c0c7ee84d10951059e00180b5010e10b421788a12e5e389c0c486571c5a383c2bc8c170a463864657840b188235e45c1930908822bac84f8072816b021c00181890cae15bc05a821b157a087c5e38de4816b021c00181670f921ebc2bb8e270c7602d435e82cf0b4a16a42a081e92392503a05ac0031142021c216842f0312195c0b387c1104a068c02e83331ba6513423187c7203a102c2308cb1195e085433f93c9223e051428081851c3202d4386909700e506162919391030a120c486421580062284043842d085e062432b81670f8220940d1805d06662e0ca268e270c76102c2e2913b0a6a1a6c15f8e19223e148c11c94b5182a168448641a3800638b47138e0f0b0e163495986650536499422d86cb13c9059e00180870312195c2168cb1195e228412491a700e638640b380b529820eca0c4c0031c4e021c217842d1c5e0e1429381538d82243481d8bd6818f10b4a47972f289a4f2430d858f223d02e614e82a9055a173434440878006021c0a98e190172000c0a98e190936228406385290816021c1b1869b1c5a38bc3238385195e3d743f188ad22760f9c092909f08824c2437585272a7a51ea0a9c003018e38b40438e2f0c8e068c10a40878006031c716840b0a5a389c32281531c3204d4b4c852300e6306455983d91c1e15e41cd808718ae08e41fb856f12c2447410941538006031c7168e270c8a14b46588caf1142102c24d930102a601cc1ec8e0f0af2021c89d81670b0e4c24621870d090211fc503857518e1054e24d8003196232bc450840b07460f84aab8b83213e11049848f4b16c5031e0c480730006389c45081530452093c0638e2f11d6094629386c10331093e1a788170dc603bc04e88ca8453000c71388a10452569c06342298006386445081a32b4e085600185231c4e38bc360898d11e9068e0018e270a5a10ac06388931c5d054e00188a1031201cc20583d90862054c41c41898006102cb4c86cf1c3104b60968e131c222fa4706412d825a38c45238e28825b04b40c48e2a825b1cb431f812c820f114c03940dd908e1ba45c1885110421f8205cd31f00e5021e68f8c56800702a42078107010e16f4118883709ea30849f1830103464e7492d8003075a301c127938f02261ad46568957155e28e2001c1a30152021c82a8247020e02e400180dd053e32f465c89471951068e0439055020e02e4001865901ba0a7c65e8cb919521cc41c2851f0e5a167a06ec08704624f8c054825500e616f427a81070006037413685270346157c2b2955b239a5ae48a6892c81bb021c11893e30152095403985bd081e041c10a85f70346))))) (q (q (q (ReplayFast.packedGroup 6 0x29a408c931d24be0ee208dc6b50d321b2c14b9138823329a43d4869f06460ce4454410981c228a404380c7125a04d406784f5015a001c2078067000a000c9ba865b0232004c1da842b11f2042208cc0c70006196c00280cf09ea4dd40708a29010e24b409a80ad000e103c0528145023200a402083b1011607f4a3990470f8e079c34c85130fca05440c183851c550466001865b1452103c0338005076a009c21590b3021340bc09688e104d9038651480cf09ea171c207913b018e02b40438067000a000c00e8017031a02941da89a728e64c749d1842d08561a642348a69025a0c5c71140cf810e031c49680ad000e103c033800500060fdca5481fd134e413425682e50432448c00e80170ade4c742b680a528d60ed434c815527460444238842d085629a409a81ab025a387a063cfff000e56bc12585c3010e103c0338005000607741ec842d0c6620e4ba286e1252a0b9425689a7228502b600180ad1c5a03840438e19019e01cc22380c6819f000c0028e21015a38b407080871c32001cad78de50062092c2e18cb1195e019c7ff91432a36383c1b087c1134e413404884ad11c60494172811a815b000c0438e19000a38840038067015a01cc8a1951b0a82383c7138645105a07a4ada940e815b00140018e21092250f2003c0870006033c01c810900e602b40038729027200140018e2100ce546c7078e270c3a4b02003c0ad00ce0014003965500be100c8a1951b0a8237b41cc8e54800f02b401c8067000a450ca8d8541045a21a43209357000300040038e1f14be382a084c087019e00e405680330212046409a809082330e5c00287c90f8221bcb0191a900bd042601980ad010e033c01c800500063884394813909f1033e043840f00ce001400180cf1c423864716872901c212441258109027243dc039806127a60b7428c837d021a1f1c4088e2f0fca09f432b94af030e29c40a280f9016258c48cc40cf810e019c0028003019e01cc084892d1c4637dc2488119076a00a428c82ea823304e411280051c4612446598cb707b238441e2851500020bda084c40f0b86092c7ff90f7022e466488f801300b60ed41dd842d20c218ca067c22700060e8c03080872d1202443e3901d14e65a2400280031c2e200408c8e1e815b000c55e40878246021c067840f000a0424297896d072214bc0a78073000601840a98df71c5a38c44c2864d1b5602b42d5800e82a71a0c289800302a638bc396859f074d054e3209158829f00140018e2100be388c13680610b5a19046d541098246021c0678067000a000c08484f509ae135409286eb029e38841438e22829f019c26b814f253e02b20a7c1250b5601cc1cb800300c22af404887c10f8e585c3f2974b1bed0426067808702461284056814f00e6000c0308127157a02443e0810905da38b2084c3972c3204220a7c073000a000c7108e23024e104470f4123810e103c00280030b86092c25f868b14e243dc24e849f085a10bc32b8fe52506045c9dd86830c720aa415382992b52162c238866521162f5206ed193065a4a52043c0cf00e6019c068955f015a021c093812301ba001496887ad0a82515c6f04123815a049c0678073010e103c002805d0246389411393eb0f921f1c3fb87e5118d048e0568127019e01cc0438227130a29cc71540dd8a3a4f844c28e1281a314bca1340cf881e019c002800301ba033c6578cb11c42374ca8d803f1c1e389c22e80d105c605040fe940f117e049c51940d1800a000c71080672a36383ca0d8728819f03742078067000a000c11380d12a3642e4056812702da033c125842d14e1033e9f587c70fca1f2443781272e96033a083c49d283246848c040d180ce450c2a090b92a3603741138003015a049c215842d011e265ca1384a50f921bac06895d881bb019c94f842b21710346320864b1c51033e03380051c463fe42a0830d1bc208ac70f40678882033c039940d019e01cc03384410006427c5c181332235033e2298066800f001cb01406781a2033c320822700ce24b42d6800508822684860805f11de123c8909572819f033c03984410006031c55e821f1e023792068c067125a1104002800301a1033e033892d0882001400180cf01a338b471182271341033e033892d026a001400180cf1c42019c496803308820782067c0d10c82110415d8067125a00140198227019e4d5c1e08de12bc2017a068c0670989033e24884030b5a0e5c01981812c0659cc3e58819012217441d54067820e114c0838067081a038422080050006031c165864b01ba26846508ca50a3a034406787c910de17542d584f5049610dc09191f31bbe2aa41044123a1960c045d89201085610b462940cf888203840338107000a0b2c063864b01ba26846528ca1011a023c3f980292d725a246ef95931176158406740d18a3a329465080e10882001416580c7020e15042a58ddf008203441ec8e0907fa117498b80ad0246023cb4495931176033e932818f019d048e3e087c5104a20f41ce40dd81c2031c0028ca71952385429188ef162a0fa424795732caa4e2c27a8de10b7e22ea033c0e10882150c206844101c2001437489a10faa16c43e8806701b9041e07084410a8503ce59e853281c3000c10d8227114243b410f8de481bf4d4c1b691d081a315042a48106818f00140018e211342) (ReplayFast.packedGroup 6 0xc9c60484550e2a1b140674137826e150489e827d2d0e502209bcff9097e1c22098c12d000200dc445800311364a9c01986130262023495c87c90f8a1f1c22087f7103a1f9418e8541026e07a44f7808d0f8e1f943e488130006226c394913d02660df413e881106360b74375930d26121e84ba586b0826f1104001889b230617d429780d1253e1ca43d0855b2e96577c32286b1028a205c33c4131916a000c44d8abd0932515cb2387a0825b455c3db91bb103603dc445831d051e150445988b881ef455c3db91bb22d5008e0118b2c818f07ac21e4003815203dcb4c8135025a222c06387cf000e00c440787c910de0e5445c8523026a34bc90181610e661bac384865700061b5439c852d0f4e2e1c19b8ab080071c243998545110604d4257849100060f1442e815b0d1904b607b82fd1e72110422b8131025a05e439488ef0b2a05b2096c541089e11042918135044e469c47787c9091e21bc7ff8161025a13fc2b98eea81ef148cb4c817b01ee0f7c17e8f390882113c2a08131026e089c8d388ef0f920fa4247886f1ffe05847598674826f22dc45a83110e5104c62a0844f0882148c09a82231a5e268447788b7116a1ac42478eea81ef04d4257888b044e469c3e487c710de204c3f2901d01ee1ccca438137295e04c436a82dd028a2b9c42e40f790f2229ca2b80f70a820584384417bad3212bc00093971be203ec3e2837d20fa46fc30c8f010e6d05e610f861282ef1d2c384898510ad04ae095829502ee05e40bd89b682db125c3d04167a43e210442684030a2a12441cc845d04ae17f427485ab0c0e31346888c4482c3089c7fc41578062212a0a9c8a30ab219fa0a8cda107a20f4c222857f08a1053e40387ed048104fe1198732825b023ca2f87c9092221bc3588ff90f0901ee03d8794824728042cb8a04823705ac13941198a5e19641f88430822b2614340407ba54e17fa02ac08300aa077c48b807b021200dc0ed81e300c65a64045889924124a9c2c28127113617fc06092d1154a16dc32a873f0f6215042f8835320d60722084c81f0f2a1b4c173407b854e077c03d8055122e020c17e829b0212207c093944f25a2427c3e385410fca045445c81490d9a189c1c98527130a0e14a3d8487090614a45f84115810601540ef8917103e513c3e387e50f92204c093803700f6076c15382af031607240ec873704fa086c1be974b06365ad42434109854e077c0ed807b00aa245c01b8083055e482495381090c261e84093944f25a21f243e3854110261f940c581c9157a1ca413e837d2e960c6cb5a86b08213020c95381e30536052436680c320aa1842070c12702662192060c8990fbe5b1c3614089890e11d4b63881e810701540ef891700f60bf442e8619006e0a6c09380830112030436680cf8e4e030e29386c10c9e0662044c05503be245c17e885d024e186401b81db0e12030c1ee8089115e15ec5e185551102222c10d8386818701540ef8917006e076c0f182a7055e53042c3818b168503060f185850d1a0e7c42886d48107049c30c81e30f9e001c40781ed0f921f043fb884d23061c9c04187090b0a1a341cf83410da9020e0f6880f0f921fdc8c18727153e13dc445837d075a1cca03dc0cf07be0f742158421085a01ec041829b2826076c0ef8055054e0a8c15782ad122e05840cd80c1018603840e886730a76160429a83cb0fde131c24d85f114d222e41c98921052a2bfa070c2a7055a05840cd80c101660a6ca0981e3206a2fb422c85870d4203841c9872f025604d43c640e1873e1e8c4718998819f076c0ef8055006e234a063c72707ca222a056c2591659022e01c873a810f23ac81d9531120652249e59741085e2f94043876f0ec631ca043cbe518b61d5c62e406180e6018404387850a3602a49f092a710ae18543878907083e108c99940878a5223ac216933280c301cc32786c1010e23ac030408780e61e1428d864f27c24a9c42b8615027e1c3c212897c80e706fc3a540678c860942030c527033100a6294802b07b211d440287b723761b444c594eb011500562d683be802304d41604007843e1f3a002d47500030004054400387ca14640a693eb13421b9c8fb843b0f82213c3ec80112ad618dc23b84ec8003021c056800100e6005411380031bbe15443e18087000624b412585c3000e019c09296b905ca00a2001c135015a0054113800100e6000c030800501221f1c80e80c729723782063c0ad00022954039402981624a5444e969d002e5bfc0ab8464802b001ca2b85412b5e033c00092d100e500060568007010e019c00280c7125a00a406780011c4632dc65980151c220b1c4078f011bcd000632085ad044e08e40338005002a0384084830d0a823fe443488710f9600040484109800a37746f0809707320ff42bc83c681c316b4002880f04561f0470695271c3d033e04384c4802b00549fb402980ce450c067840f2276031c0338005000600a4a60946b07b251346248041134e11aa014c087018e24b409a80cf09ea171c2d5840f22761504056800700ce00140018a2901c2042408d80a5028a4e8c08a83b5005201040459473263a1f243e3869910de1f9408c863b044e175208cd0470f4a144ca6641158b8e4e8c216842b076204640138699022a5664a39411b8b8e006c00983b5085a10ac47c843f0236)) (q (ReplayFast.packedGroup 6 0x1b543c880710f822984877407187fa1174412884d0f1623ca034c0a90006349c20685b71fda001c1de8f3907be0bf49ea855d060a1104227807111ca08840a9854f2e2e268202ac029002a000c02a8069010602a403183df05fa291404592f10882148c055861502ae1e12055c0070af2305a041c007077a530479c80a880d300fc00383bd00d2530403dc42b076d01d639d8a3f011501a6003803f077a02a41ef82fd00d2137c22e9507179a303c2cc8597164a4efc6084069800602a4034857309fe4cbc3c2406987be001c2bc8645185101560148015015200e402a85d30a46001c38485790c8a315a02ac0070e1215e4322842b185100a600a80070006195432c80290e12174c05487270af21b04290842f009f000c32a80390cb2101c62c4039800e0ef4041858c805300a41ef80a88053000c32c8d31007e195400383bd25160edca6085eb0006196432a80290e961854360821f16f900a600380030cb215e45bc8c2b0d82087c30840158006205428b86190f2a005432c80a90c4e3ce41ef82fd148a14842ee82210882025c018821f108a207c5c982e9090e242439b401580061e5430c8517102a001c1de80150cea02a479c83df05fa2914a6082210882025c01483ef0816121ca83890902ce1cdc09782e9103d00a60018619148a025c0188517102a0f7c11085bb05fa110479c88d90862207c28983fa802b1e54003801507be001200ac0030b6e103401f8517102a001c1de83b704424f5446487350e7e05aa003c003000e005420686550052145c01c8619007e20841ec81a92656546c1db87950a26025c22081d50062207cb99901f272100e60148003002a19542db800700721e549a8804f00020f74b2b93010259013e0278007000600542db80390f2a145c20686551fda4b442a085f1097e357c26583fe809f001c00180150b6e00a401c879526a2049c40f4039826a001c0018015088e2d5c40f852b090e00cc0f04015800e11d400a80070152530c027805500721862027cd39021100e692d8f38802b001c00a80290c32102401c804d80061c3c267812c8073000c2978659025100a60038474802b001c4108474800f0054003802900721c244108872807300a400380392cae02a41ee91030d1900e60548003174200a40039103019d00a605480390052103400180070b6e003c32a804d07ba595c5d08baf0722038434192d100ea2f72026c40d000616dc00786fd1062052408a40398052103400180070b6e003c32a85290202299c5d080c30d0100a61d18007002a000c05488731a720f7408c874b02ee030c4758784800f00540018029000e1cec38481e500661e1409a9372800f00a401c804d0d1a001c0009535272d001e001865507ba5444a618a670afe144c003861706b9001e00181350caa16dc20687cf000e00c43f981ed0f921f1c3fb901d23061c9c421879128ce12e437584410be215c433386a7294611aa026d699007300a4001854f0fbe174c01c800101f601342ff806d024a049c0e68898807301ec1ae804f000500a601480a9000602ac00186551e72157417e844f07be0c1452285b71a4e01a429893d50e6a230a014c01500061cec054887303ca087200ac0030bf6005401480390152079417e8a45043a110430281570df900a600a8029007314f401c404daa8e07bcaf84029805210242fd80030152079401b8992805300542fd80030fbe1a3409a81e5088e00cc9a786fc802b005429e80030bf62fe400040158bf6000c29e800122061a3495381c30c09000e00a80032206000401588210052223c7a888050d621edc36891bb051e1ca2014c0150006440c410800122d61f1483e802922ae11d2014c0150006440c000916b0f82209485c9521237a00a4243400380061e54001804d0d8603f43ef845d002a14f400082fd2a0e022c79c83df1136192c6078657205e47bc3c640fd800614f400080150cf6022a047c22714b1013605480031136153c2be8553110a005403183df05fa022c01c8843089e115c3c683f90a4e19341c28899044e4fac09387c90f8e1fdc3f2826f04d6060ca3d81cf028e052c07e814e802b013430c80a9009a023c09880150d1604dc1ee8088826f1a2cb2b812d890e189c4c2881e802b04c4054804d011e04b400a813702b6058433c87850e9605dc326816c82c3056c09b8015025a018c001816302da05843d085f5130a1ac20b0c01502b6018c001816302c105b67a78c25170a3494757973101fe11f20b0c5ad0066121c31389851b56207caaf873682b704dc1ee841d060e19d4044820f123104de00a812d060e121c33a862712360c2200ac12d0a5e299c01983070cea022432084a1002904b60968033072e18ec32d852f060e121c33a834d0b5a100c3e090c32b7a2024375881f091e462a098c04d011e1acc294849b00660c1c33a8641002904b61138306811f0134001879480cf0f74000404d800604c432582272412174c09686d50a3a04dc3998141009a049c42e868b18821c243938ce900cd01360a0808f0f921f1c3fb87e502b60e14393852f0099056e1378187030607b407c89492b261f3a09bc51d02660df404787c70fca5d2c0c195ff10b904b600181312412174c113864b025a000401b840b093614a40ad87330266156c1be808f03d207b43e487cf10de204c09b415b8282) (q (ReplayFast.packedGroup 6 0x437a069c0030336494c43540aba42e3e4202ac00300f6015c9fd83d90cae3ce4000840f034e16dc4a8871300aa07f412588390c661e1cba292951fca045c08991f9125e05bc15e40958006015c32b809514a6254204ac00300ee01ec02b93fb07b2240c16786b50cae3ce4000840f229200fc8a18457209652aca09829705360a6416a86fb09ea037c058955b0956034c3bd81110276044c11b923105f6017c8ae924712562c1c2718ad2809b270402689c480af000c03b840f00ae54c436683b3053210b40844057800601dc02b80ab012a000c20780570962452483391428157000c20784b100f601dc02e83d927ee0544182940680af000c03d807700ae02ac1ec972f27ee5134823861f24a2429407e40ab8006015c03d8077081e4a3c216872f019a04241b28369015624d208ac1db0f31015e8a4800311da01dc207811500ae13ac4a284411752029208ac00300ae11041d9842d1071015e001807704da3ce408a83d9236a015a08ac00101f600040418f970a3a2d12087c2b105560592034c069140e282c2c98a0280d301a4091410982d620e2081c29703fe574203bc07700f700fc03d4077a286000c94783d9081e0ebc0818077082e126c1528e9f0966027428441038006103c32b8739073e027c050850d0a160fdc07786ec80ef000c79c8077214a3f8c1c8928f075e040c9e8831f0662034c01092948207000c9478457089e06f4001842d0d1e28c4125838c80ef000c94784572a62103c03b821b2016198c081842d0e5d040e001821b043e089c8768f2880ef040c79c928f07b212f40008109005603ec03b87c520fa46fc4028fa480ef02449ca8076821312f41c281050da6149c0f98b1c820b5d1c01ac0350f8d040e79c84bd251e0ebc22b844f03fa040c78081428207000c79c86ab0a1e255c5d981fd251e0f640de840f2e0a1bec33f84f52bde076c9408449085a040c050862d104d040e0019751014904068c9800281ff3ed44d08fc081fb0c2c07e87670eb61dd460240fd81fa1d8c3b78c7a81fb30043aa8c0281c3502489e40cf8006103c294849b06c5030e1e18fba81831dec00140ab8b7e08f2054c1050005029e14e930281171d3436f885a811312444ce408784c209ca042c96f010a30dc3ac8c32810b1d4c3b28c34810700ac4254081925224f203ac1331e9101ce7a88fa480e301c450589cb0b36281a038c0711392165c4e640718b32168c504406f9f72524c7c340698b22167450440618ace07f202ad2790005013e87590dd2a963c4a026c473138501164e6847f138900e6131826528765d1a01ac0fb0fad00a600184a709ea056420c938d0a22043c296836f22dd005607d8000801b28f40014007814e000e0548003000e1954014806301165a6400a4007809a00d4003801500064a9c01483bd0072110422385ff0d86030428e80452aba10342db83cb001a123c9e980710f81013600a80350052000c01c8447008a16dc295810126f6030c3c64045806a00a403a8006807300d400a92a70052427cb4c800d024e17fc3fa8898806b00a400a96990f2900a600a8003005200d42108503009a00540018029006a140c215886329121c7400383bd07460f84042842100721a2c07092d10a820c3c26583f2807300540018029006a140c00383bd07460f8421588630e3a0e44a448705010a1084039831312fe3c2482b849b0e86263a01ac029002a001c1de8003023200d401c806100e615e43218c290402161ca6086650d8a500a01cc015000600a420685b7060a003c5d780e125a21504022403580524c0400383bd000600d4206870f011100d600a8007000600a4980848708ba0464313851b077a19d4396864718be112c61c4029885e00a420584cf000500a60548029007210b4213804f13ca01bc0408034809f00dc0018659059e40cca9890390d0d00e600383bd08de219ca839409294500d601a84d90192135201ac015000e0ef400186590caa01cc05480ff170a022436080610af200dc028849d093e25fc62580350b6a1564a4c80bb124221ac62c4029800e0ef401486bb10ce109c4b180028053000c32c871d07225224216868317a9005600a8055000600a432c8655002a001c1de86190e121c9c2bc8a3f010e1b040008039185610a4293804e805300540018bcf002a00a402a8619000e1c242bc83bd00061b5422e8f510a3a4c5c000885d00723d3c3879321181a1074b694055a20602a2014c015000610342db8fed0052349c8a4855d124a114c881803f054a0a5c08195ce8053000c2db8015000e0ef401485270a3a1c9c1ab86d48053103400180150b6e003c42e802907421b52014d3e1000d005600383bd0006005401480550b6e01a42e98523010614ac0808ba10e4e1b0405580cf0be24f5407e86f5027d03f626d8c64819f086c001852b0ba6217424b85230dd6099a055c015005201540348003010614ac08087270d82174c42e8497000e378c29185b7077a4ec480586eb27aa12ec395884910aa193c3bc4083800e00a402a80690ba6148c00185b7081a0ef436a879100e2210404193b101361bac80687328107001c0148055081a000c2db80690ba6148c36a879100e221041fe845d077a086c041882b10a635b427481450e562a9460985f10dd6081425d9579024a53f442e4083800e103400185b70a46) (ReplayFast.packedGroup 6 0x47a07fc101063e05b2003c0070002031c9be88230f7e455c04b40cba192020c42f40c58a7637d2061c9d913da1d744f540bfa27a02fc4584005800e001205bc5bd033502aeb218091800e0002030c289029101060a1803d0ffd00560038014807f001c000804100ae00ac03081f323f215a42b0856701f60244410803f100a1edc8dd916b051e062a01fc453007e35c46b98fa102220b8c8e6947f1e7e0f2c3e487c706fa04cc2d5886f0fca03140c34091812201040308007000247e42b381f3005615046c28fb51b0e51fc04787c50f8e3edc83e87e5100a3e44311828d1f5a1b4c8a88ed0812301040308007000247e42b385610ad207cc01f802b0a8212bc09a939528ea37c416087c906fa099412f814510de02ac1ec92350296546c0948441016e40c43148625012102ae7808f3e812312bc07f952f11dd018600380010056010405580912172114c06191550f6e46ec147947f03160184065418b9042001c0008fa10e523d443688fc0824300ac10f81a28123001c04881fd018602ac22990b90082032e215804c8123030c0558453104200fc00380010082159c0c680cb222a56b4048812702665acc8de8ea681232af401594df0121032e02085610ad2114c01f800700ae2e8c14f8297239a22f41e540c38156114c410803f0082048406188f92d9606c4a2c40c38156048441080cb018603bc229803f000e00048d68327024a2af45c681928243010402b882101960f2c29b80c308a6269c98e930908d1032e24d88668187114c85c804100ae180c21584d48157010402b80c30aba158c055813107b248d409f803f2a36052c22788ab2556032c180812128de0452055c0410186159c0038001005615040c58097043e03ec3f39395051e203c7a480ab0da65a547d6418b8082030c2b38007000200ac0d2917524761edc8dd939503163c546898d1719ee3d44787418b800e000401581a522ea1edc8dd93950f7a1fdc91d80c3043e203c8c1937100ae04b4b7483ad03163efa0d2c041018615742b38007000200ac2a081a51ade3c1410f80fb0fce0a3c4078f3b0d0a598a0d2c007086a00020c4c18b01e1030e0d28007000200ac0208541007e030c6ce8fb51b3e03ec9ca94750a4637c463487c71f420df404b901d00aa0f641ea951b0e52110445d93911dc1030e0d280070002030c1ec9235027e546c2bb845b0882001c000802b0082150407d91550f6e1ef43dd91bb0f5e20fc9ca85a7091231543068faf10863ef2061c02b22aa1edc3da91bb104a4e547c980c31ea23ebc25e969b101e024410d8188834b001c00094df22d502d68b590270169068e3f3880e800725b40014107820e000a0cdc4f50005063e34d80028317124c0014189912a000a06ec0dd00050486090800282d305a400141858566000a0c1d6e1000506060e5800282f72f0400141798416000a0bbca83000505be5c0800282db4a5400141678376000a0b1c93100050586329800282bf2404001415d901a000a0add5af00050566949800282af25740014155a332000a0a9cc21000505468cf8002829f411c001414bae4e000a0a4c4d30005051e0ae8002827f51340014137ac92000a098d481000504beabf8002825b1ee40014129a23e000a091d0d70005047e1a28002823320e40014115913a000a052c0a50005027e04f800280b7016c001405980b2000a084c41b0005040e121800281bf092c00140c9848e000a051c159000502860af8002813b05540014095813a000a041c0a1000501ee051800280d31064001405d882a000a02bc40f0005015602e8002809b2cdc34c8575009a015c0418b348083000c79c80012292450c01f83b707b210ac020842d08ae113c20781f301f607a48fc80551f22148c09a8df104ca27e40648ab280ab000c0159475100a3d441a88fad0f6e0fac8dd82f505e64e3410d86d32e8d010601f83b7085a0f648a180411e72000403d82010d56412c96d805501f601a202acf39007e01ec0fe810312ae0edc1ec8041040210ac8a19149000203ec03587b70f6a46ec412802b272a02ac7d6947f00aa16e4061407b807e0edc79c800100f603e403587b7237610b48a194ab07b20104932858d16920324b829149085600ac9ca80ab06a202547d6407b807e0edc216842b07b245240208f39000201ec07d89c5138e272c4e6852308f216747c8837f1f6d01ee01f83b708560f648a1914900823ce400086b528260a5c14d858d00f60256962805480f703ec03d89c4810711dc59d4045a8fa011203dc51d074a148c08f4077a342000a02ac003081e015202bc48108f62cca02ac3eb1155010603d80771e72015c32b93fb07b2025402a811901be01048a180012292020a079c9c3139a11e44e24083800611040418b492e8a092c104871a8083000c06f8119012a01ec02b93fb07b2195c03b8f390002010418691490882254c0418b490d7221ac0cd858b0b7e09fa041c10900963e640418f9081bf015404a807b00ae4fec1ec80771e7207f43558bb312ae143c020830d01be1e7407981030b8222aa081c2a3020503ce00181fd0f3a4fec32b840f09ea18cc3178437049a1e64081834a81bf000c9fd8657081e423c08a86730b7e1eac27a84c701be564c0794119800601ec02b93fb07b2195c207865c82271a540014111844e3e82084c02b230e)))) (q (q (ReplayFast.packedGroup 6 0x1504a2b808b00aa027e0558ef68117029405e8239220e04aa039c0910056089c86f87c520fa01443e387e500f21f243fb807301160244000807d00ae030c04f80a48187006c00980592dfe21ec06a409f844e024486f87c70fca1f243fb803f0472037c04f864124ba56e4799409f9e6e3afcba58f7e8117000403e80570006115435483cb098e1304a0c91cd06be08dc06182390192037c04f81030116061405e812b06f20e4416a826b0c761e8a061c0570796127c0488003014a43345a1805927760a6443d812a80e7000403e8057000605140418073021e02e4354939881730f2c08b90cc80f3000403e803f00ae0244250955f1e9e44ec0a28073253e07440ec8f51022101ce289852f122201e2028c805022101161bb8150801f5d1c3e487c70fee1f9413781f31f0e3decb288eba8007000c32a80510cb20114217800f0936033c05c81a7213605a2007c003085e011400786bb2a0e219c0b4400f8006196400786cd0caa015c4bf842f0122011401f862100e6030c4f280d381ce21ea039c6cd04da279443d90a50ed1003e00180570cb210bc0488045007e188414e846f0b7a003c053807323f605c2061c42f0186070453d8afa80e7015c022829d08de0a7c0018659085e00fc048862100a240cc96d81f723f22c945978479164d011600186590caa10b491a9741027e06bc03985bd179e02dc022816f01a64d4424e835f278e0e4465f820508d617b433280fd053a0a4c13680790a3a0bfa069c0030caa06cca3882c480e710bc001401fa572359a001cdf9179e007c074815d000601cca98908b0d3255ba039c003012203a41c8803f003e1cbc03981f310c63e1a039c003029e00fc0488621025e03a400f83910e5e09b40ae868300ae01cc05284eb01a62a940a5856f008901ce4a2807281a751bc15f84d480e7020c0eb80f2800705740748391003e1b34001842b04da1b3434183910002015c048816110f60aa415680e501d605ac031813f02be01cc01e80d282c3024407d89d880e748d45b3807282bb03a402b801f053205ac0ae842b12e2057e04883912ace40bc1398079006e47e43cd415d8122015c074829902d60a743418391003e16f44b89567001e0594817803704e609b48fc80f3963a2c8c2728ad681d3015c00f852f01d21e8c4d7939b01160e2c0af80a702b903a6297814f0122007c01f80e92ace1a6405b8571093a14d4365829d08d6052c31040e98a5e53a4000816112e6066c07485bb01e503a6a7489732826135201dc0e925b5000e02b811b04e60dd41b980030e8204a42db80f1007623b2079c29905aa499a00fc16d0e2e1c4402b803f029e0e4400f80f303a604bc2ab80a50f2e0e841c040f38e22522200fc71103be0fdc9bd801f0bde1c440ef849b04da132c26384a102da02441c8814f000200fc38b8621026247349628583079215fc3a280f3006e018c14c82d70f1d03ce079942d29d5007e0ef849b07ee1c441c8803f0e2e17cc9bd81dd003d077e0cd85e700ae180c93841dda4e2178c0ee84c30335077638b87110aae49c42f183130e221c5c2ab81dd0e224e120eec71104da066c041849d098e2b947eb894a83af075c03141db9ea2062a0b6c4c3016d03ce5138083125d030e0618af309c22bd2061c4e714f6302a038c655023101162de951d043208cc0bc400d82b60032000c0450002126c14b8051054a030c048887b029e00fc07d80510cd20a8c14b867d054a018c365812f096605b46a781f300e24d6c079416d82da00f48fc416da2aa3d743db4045852e19a4365803f00a200040618091008a0a5c33b82a104f209dc0ed838b0e2a05b453441db807e01440618091008a0a8413c827702da4982022c297054a21ec02886770cd20a8433e874921160e4c189804504da2d7c07d851d088227e44ed82632571030e048803f000214bc15085290cee1d24022802f052e0a9443d83930cd2422c22280fb018609b490b8d7d085604fa061c42b0185011614b82a510f60a841c98669211601446b180fb070a27844ee875913bd000601f8a77012201140008297054a21ec07d89e28003011414b8091054a21ec0008125007e29dc21581dd01f627c2022c29701220a9443d803f14ee19a4151827504f6036401e81c303b61b2c8fc804483b700fc04881db052e0a9443d827b14ee09d406c80130cfa015c215813f246a11148ea84f1014a18a40cd41db852e0a9443d827b14ee09d406c803d03b6111ca3a8d4283bb427c2918d4683b70a046894001807e29dc14b82a504ea09ec06b80db10f600020eccd4b03a105f6326915a82eb03ac0b9c2db10f505c60b88173137205d44f3417181f205cc0be817115e902b658881d9015a2f6a0ecc25b04ba2c620eac1db05b2018a0e9c42d08560c4a0e2c6030bce07120e6c0fb1365072e169887a8147028c57341c9831a20dc2de8027129e066a0e3c22f031a2f1a031c06303fd070e03181f8806f018c0fe4001806e00020dfc4b72c9900ee1f7803a82371d3c08d40d38d72034a05cc0690171017602e8c48837b01a46bd41bb8f0223420dcc195080102662638098836b037c3cf41b1821245a20d7c05d299106ae02d81e6835301a41ed41a780d243620d2c0df22f5068e0648d3c832704c46bb418b826235fa0a5c05500ba0f5a088c03f02623512080c0cd214a) (q (ReplayFast.packedGroup 6 0x1d3c0218039001a10b403f406180ae0a640649731014a006c00980608073429416a834700724214845850b02f6256a03fc043001101e6216800880a70634117811e80a301444bf400d80a60032021c0030e9e10bc02b86cd2076010a025c467027d010e298829900fe01e4025804280ff00ec2e184da80fb059c01280a480f300342158043185e1d5c6184073812200fc3278647012e3e149398fa280c30aa443f817301b1014e31d875f010100260298bdf00122f82029c053183a1d8c61b40538eae1012025c76d04ca1d845ad4043885645645ef875317c100ee0b581a90e8d00e616a8392804f474405b401f91f6233a00cc0031879005614f82ab0725003600680810ede1d8c63c400f96aa2d043b18990801b02045ff875517f900263aa8bd6800702440048027001a03ec00f83910d06003c092800327a64b44b218abd213e1f143e38541012e00f483e87e522aa55240c381e9008611fc89e8019032d0036048801f001e04940764009801e0504048800f024a007c01d801512464f4c11380390f8e1f94004837d00be04f48a88eac8013007c048800f024a4f4c3e387e50f921fdc01d82270072002400a89232022025c0018177221e18ec3208fc3027a003201dc003004e1ca41be800902620154048801f002a003c092800127a601b496896430f8a1f1c2a0809720fa1f9401e915502fe07a40a2913d00c204a2004c00f0282024400f802f001e049401d800900061ca41be8091003e005400781250002015c0c993d325a2590c3e287c70a823c2c83e87e5007a4554aa4817f03d2010c0a2913d00c20292004c02700062af401c801f0122003c09293d30f8a41f4aa4804322aa07a49688541202204f4004803d017d00e600f8091001e04949e987c520fa552402187c70fca427c22080150a5e00bc02b8003031e126c98485ab0dd642f401c818702fe11fc0a280a500fe205c10392d705062dc201dc8050f6e46ec9e9401f8122003c092803f0006007c0138b052e8e1f1483e91571f05009e0a0800e803f003c0a0809122d61f1c3f287c520fa089c015800f024a00fc01d802706fa03ec402848d221e02ac0c3817f1ede3d9c77b8513028a205c7b6806b0c8207a4048802b031e126c2d5801e8077003c09e809122d61f1c3f287c520fa1f243fb8227024a00fc07d848d22ae3e1c7998ebb06fa5d2c0bb817f1ef619040a28858804f2014796401f807a024486f87c910de175486185410dd60382007c04b013e0634007800100ae0244001807d007a014c053852f085e007c30080c316a2009c03980af216604fc1a687c520fa2074812808b019200ec03c80d70f1e56b443f83910e42046c0ed826c80f303e40e58e5b02fa3e9201dc09100ae000404f807d003e022c064800f0096014c01e818d0186009c859813f069a1f1440e902520fa02cc0578b5100e6029c297842f00f225fc330866502921e3c07c803b03960b6c72d84ef010e3e92045c03d031a030c01380b316a202a405282910116035a00fc0a7085e14bc000807d009600fc02b8441099a13040cd86a9053e0aac35a83930236089c00f40a78096003ca0b80a6815300f40c68b51004e029408789f4814f014c0a7863b013e00f4025818d001e015c04880030c02030c9cc84dd253e009c113834d059a1f242a087f728ae490405383030472020c13481e9017604aa029c03f0122014c31040a781720292029c42d0856027c01e800100fa012c0c6800f00ae000c02a813116a2009c039800d015e02cc859814b018a496c0e385890796089c332867303724ae40bc8441219a041c26e80c919821c849de80c08097027c0c6800f0002015c001804b00aa04c403e803d16a2009c03980b3216604fc0a5842b085a031400683cb24b6071c2c4835f2d6605e484f90cd088203243c7803b0181012e048809f001e000c0258fa101f601b409981270e521fd4764404b8122003c017804b230a027c0078091005e000c8dd881b00a60922004c02f2a9220140048f0728ca3a6204fc00f012247e404f94df0491027e007809100063bcc113821f012e03ecb1a806c8117029c069407980a20462039c2ad055e0a6c153810301510146275905f0229003e01f80790b861a2c0c7800f024e01cc75c400f80f2170c0c7868b00a20e143a7803f0122000c0458113001a18ec007408b80a21d3c03c868b0b86063c04583850122027c93d81cc813f47e4516408b8722429407f9519003a055203cc00100fa0144048802b007e000c0398f7d1efe089c32680b50b5a36ac0f481eb00be56d477d407380a20244015803f000601cc03c916b051e20ca03cc051007e024400187c90f8e1fdc3f280fb1ea258a40a28f4f1d7a3ad41139503047204a2039c1272cfa5942028c001007e0244001807d00a23df47c191570f761f9403c91531d790146000807d012200ac01f8057044e437c3e087c50f8e1f6483e87e500f20144039809f0a5e1c5406881d109b21aa40458195091e051404180951662029c05e82192952070c16e80d51d7203ec28e80ce81ab049c08540cf938a57a44ea409f9d82454c136408b80e60244015822721be1f1483e80510f8e1f9403c800100fa00fc02b84550d520f2c260941925c203ec04580cf01be056c094809e819f3afc8a98f7e8117089c86f87c90fee00fc02b808f0c82) (ReplayFast.packedGroup 6 0x8c00486eb043e0104025872d079d012e0018f0f008b267424780b68083000c28f85251e1d008e00a80090dd6087c020851f1e39003e007801500450106001821f1e3a022478a402380061d3c31d8531029d003e00f803b000610b4215803f23f2003c3278647012e3edc0638f84801f003c0044019800600fc02b803b003e00243a78efd010a196c00c842b0cc61a5c0e98339019a2e5c2c48b4914310066001874f010a0024049801f002a006409f805d08d500663a7865b00c500560018041010a1d3c01f80091dfa024c00f803b002a011414d865b0b12006403991f91696013c2928022803300fc004874f246a522400c81d306760cd45674041803e00ec00a800100d200243a787070e32012c2f786030bc6128c33f85390a6a010491a86c5056e074a020c009009617bc00f803b002a1c1c00085e300d2180c25187190cfe14e43a7902f0081012e00487190e9e1b1411980090e32007c01d8015008a0a6c00091f90096014421785df085a06bc10b832310d901462f992a92dee118c0a5404ba3f208cc00f803b002a011414d80090b1a01cc0258b4912ee2d2c5868097066a067c58b404b803e00ec00a80450536163400487190e0e00042ef83552be50056001803f0e9e1ae4330866d0d6a04c400a81d30ae247e403993b312ee361c2178926808b00243a790890012012c196874f0ca20004034803b003e074c028823300fe01dc02281470356014c217893a80a70254042806080a3012c0008069003a06440a382030149012e001803f0076007c004874f009600740288efd00fe020432d805303a601ec10680ac80a701a43a78052810b000c004874f0fb502060ce800880a3012c00487070e32000425a90128097000401d801f00121d3c02890a500fe1c1c38c80b70b7a128c33f90890082074c025407f80121d3c844874f214a01a40e9807f0e9e429432d831280ff000c004874f085e198c332805d00c701cc526405180021d3c080800300c60144004874f00fe4784122407f8006018c3a7803f0012014477e803b003e01ee00181d3007e01a4004874f0cb60c4ca0189131726066c43d89550da6123c306936f22e5018e0018051000201a401d801f00121d3c1fb86d9048a047c08080772276016c0d580a50cb601862c3823f062501462de80090e321c1c00080690e9e0d5433f9089008201540288053a10a1cc4052405180121d3c84480010076074c91a8583023d010600180090e0e00ec00f874f00e647e402090870a7e588ca8e404180062e4c00485f316a6257c5aa89770eb60cec5a08a3b08be1b4a01dc0090e9e1b5c1b78f092246000c35b80090e9e41fc82b82a10246004c00d86d700760cfc1a180410126010e1a480da80831c642f383550cfd00ee3a7800920ae0a9c83f81230d6e0aa41508299003a047a014c0032e8e092409280cb1bc5007e01b809080131d3c0048015019a0e4400f82d1214a0ae40488053038500960a28114801b25fc091803a8013007c3a78385001240e40144009801a02440008057003e1d3c217842d00122f5c5ef86b70ece2f7416c81d70cb600e40a8802507d900360488057003e1d3c006842f085a1954004803900750036048800d003e1d3c01495430bf208d401b40298e5e10ac8ac8bdf0eca2f72006c02900060034a798143003e1d3c1c28a89151e1d9c81c8a8c80530e14001842b03f600360018029001a1d3c29840298006003400f874f007e024421580a3097a0dbc014804305b207547a0817510fe422c91a866701de11b40c182ad0082070a006c003001a05643a781b701450036006801f0e9e015c048816b00730a9c14c8062803f000c01c801f00861d3c0288531085610bc27981a901e23c2405640518072007c021874f0e5e015c028836b1e22018401d836f02460074162865a80c31d3c21683e3070a2f52021c0fd085e09ca00fc04300c210ac01c801f01221d3c1c895b523f10186021807b00720212021c74f06d2015c0218061072101ee021842d085e1d3c1c8803900f6021c4a6407b80ae1d3c1b480618076055400e80fe8087010c217806080f304d41b840618086018401c842b0109018603d874f09fa13aa021c74f210a0b4c01c806100f2020403f874f06ce01ec045876b0eaa1d9c63b80250085022e0418485177a096c63a407f86ce01ec3a7842d010e009403f4087810e1d543b38c34810f30cc3ad8c368103020c0408c1d177610b412d8c608103020c0408bb904b60662040c7510eca02040e0893681031d94356874f210a0b241698079056a0d9c03d808307220bc4012807f17922edc1388253039e2e2418f8bd102d60d64a6b85050ff6200c623407f8e9e173203cc08300f227f44ea89fb04a61d443b289d113fe3f744fc407986ce01ec041874f00f2283c3b8875b141a284c01285cc80f31dac3aa87671416275c5088fdd04a6274a030c74f06ce00e403f801e8087066c2e1803a80731d3c02b809110fe018401c90a505aa1cc40e597312c66029201cc74f0072018403c8043001901e682f81152795018601c804300ae1d3c03084eb0019018616a90848073010c3a7803900c20204006c07900190206050874f00ff009407880570e9e00ea030c74f0086024402b806100fe00ec3a780390b86037c25e811502aa055c7f2801d05b6084c195812a80ff))) (q (ReplayFast.packedGroup 6 0x3e42000c009000600fc008800b002600047bc8f7322ae1edc8dd828f001d00060048003050203ec09b80b700023e5c78b8055031a001c5a8800c8003015c00080030cb20eb49c780971dda04cc0364013800a37c2005d4750022002401f8003005620143db91bb051e002c79783ad1ef1002e01f80090006000401588050f6e206c8dd8f5124e609249e983a9043604b42a0800b002a060478b40118026000c7da8003002e2af400896ad1e41005e00b801125a21504a2b8005000637c41408f12802f000c008969b024a00ac00b808d25721f243e284410fd641f4aae802d026a3c4a00bc0032d3604d43fa8ef08027004407d806d026a004a008c003007e00146f88f74800b024400b8011000a001e01794572b6a15040f495f10751001600880070122004400b800500060a0404b9209075a3c4a008c003007e00440488017000a0eb47ba916b0f8a41f48ab8f728023005c048803f272e00443e2814520fa455c00c8f7b029a570475d4019812200440a2803f28ea4e5c3e2907d22ae3da409482390f8e407408881350a46005c002800100ae0de4b4a8ebb2af21bac0718f85003618ec32c8049044e00648fc94b4803702449cb87c520fa455c01f8379000a148c3e3901d002e5a5475d95790dd64e442968011028a51d47b4812900aa1f9408880fb037e0b3cb04801b23f200dc4958b7f1389006e01f80e31f0a000402b8019075a3e0a00cc03d0252023c2a0817b050a040c0c240178006024401f801706fa3cbc9cb87c520fa455c79940178006024407d9699002e137c096806d06fa3d2200bc00301225a6407d837d05023bb402f851d1ea220a479d8ea900aa2292005c65928c500160018009007e0054002837b06fa0e0c00b8f791aca35847818135043e1fcc01887c90f8a1fac83e809101f607ac03281210016011c5b281a0802f002400196991e2e0a0404840158012000c0c58d67262a3642002c0030d06001411a828b007a000402b8379002a0064b8d8301016e068c0c095b502a6005c2af856511c6072406c8059280100660018009002a00143418001007e015c25880b728ae15042f49499128602cc21c8531029e04bc04881ad00de07cc0264015800a005400bc001016e250c0c04015800600fc81a8015004e001200ac003000a1a0c1458001007e015c1bc80b10276564caae906f0cde2fb438c8099023a066c04e92db0389001600a8003001200fc00b8f79000a3dba00bc009000600ccb4c8fbd1f2e51fc3e2907d100a024200ac683002a00640a540158d0600fc02b801b246a019c00b80150856000c004865b00aa0a2c01e9457031a56d42a08f2501ea4b6c06b812525a2122c7bc401b8d0600660e3801782b61a0a00ac00300123ee47c3823b1f9d004e001806d1246239cb4d96ad0fea3c4a007c3ad1e5d003641b8231127100261c2800300121d3c007872500ae02441c884b120d6004c00680150f92204c00b805f0272088ca5982dd00f204340a2848f033655f417c4017801a00543e3901d00121bacb1c400d8026003c048800d00be04cc01a828e801b000c0078009012200343758f4900ea088c14787c90f8e204c42a87e5063219ac47f82dd004a3eda009c003002e137c048800f025a004c4858104802f000c004800f0e9e1c9404886eb0a4a011200ad3970121004e00180090e9e003c0de8724801b000c004874f001e256402b809103e60e44258864f20f21c8c34b8385001a10b40e98bf7163e20bc7ed908f058603c402a807c801b003c3a780910c9e0e440f98b1917b6000c007874f0012015c39284b1012200dc3918697072219542f6842f001a24ea007c01328ae003a009c0030026003c004874f0d3e2ce438f4013801e002449f8013001e08d43a780b7002a00f43bb8003001217a4247800d0122000437581d30626144c00b899d070a361c7db8943074e3eb200bc64f12e9005600782350026003400487190e9e1b1c05b83f70be610bc216893a801b0244000805700121d3c35b907f20ae003401c8ab722d9004e001800f046a00243a788c50caa03c42db900b0002429c4a1809b128214c40b18a7e801f005400780710012003c0098091006e47e400b801906860e1451640198012003c00b8003002a004c00780090e9e069408c86dd065e10bc1228a90802b003c06f8014802f0ce419181a4802b002400781090e9e00541f6807d003a037200ac00300121d3c0118093000202141a486d70e3e1a8c00c81bb0026003c0848017002a00243b980d71fce0b7c02d80a4803300243a7833b06d22b4200bc92f002b0d0c19781a4802700fc007800901e2026400a800f002e006400485ef0e3216dc196833f0e9e1944000801300362a940d8808300060494004874f29fa035c16f86c903a6500c369401b81e2049408480090e9e01f497c862d03ea599cb9c4013824a006c00980da802f000c00a800900320cfc0928001001e1d3c049808501ba0464010801700850056001800900320cfc3a78125001e042432a890f00290066001800f021200243a780290caa007c48786a3003100a60018001001e00243a78023012602140d2811906520d2400c40238312003a00fc003021200243a786550cc500660928015acce0372007c09123f2006401f800f002a0e1413787f1237600a200ac00f23f2006400f803b002a) (q (ReplayFast.packedGroup 2 0x3dc8b5822700121f243e287c72572472c07d87f720fa1f94220854100d607a4001800f000a003431d81b50021000e0928a790005005e00080f7012d002e00080f70015005697080008007000c03a4005800a05da008c0030c19003e002910e8013000c0048fb8801b000c7d6400b800600fc7b940078006) (ReplayFast.packedGroup 0 0x488013002a000407b8007001600043d680170b92)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37925 : (runProg 6 (evenMask 217) (s37925,get4 s37925 0) p37925).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1086 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6239 := (m.poolC false [12, 17] [58] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6251 := (m.poolC false [12, 29] [58] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 53] [24] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6283 := (m.poolC false [12, 53] [58] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 46] [58] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [24] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [58] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h16 h24 h36 h38 h44 h72 h74 h80 h85 h102 h104 h108 h116
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u70 := (R u6 Z247 6)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s37925 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3570,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1041 u88 88) u116 116),Z5042,(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨(R u37 Z1971 37),Z5750,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2811,(R Z6844 u116 116),Z2811,Z2811⟩⟩,⟨⟨(R u72 Z184 72),Z3835,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R Z1330 u10 10),Z5135,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u44 Z2236 44),Z5965,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨Z2946,(R Z7163 u116 116),Z2946,Z2946⟩⟩,⟨⟨(R u74 Z605 74),Z4304,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1508,Z5294,Z1508,Z1508⟩,⟨Z2421,Z6286,Z2421,Z2421⟩,⟨Z3187,Z7529,Z3187,Z3187⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4636,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u16 Z1622 16),Z5478,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2633,Z6654,Z2633,Z2633⟩,⟨Z3291,Z7762,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3639,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z1108 24),Z5066,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u104 (R u72 Z2044 72) 104),(R Z5774 u36 36),(R u104 (R u72 Z2044 72) 104),(R u104 (R u72 Z2044 72) 104)⟩,⟨Z2839,Z6875,Z2839,Z2839⟩⟩,⟨⟨(R u72 Z334 72),Z3880,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u91 Z1383 91),(R Z5156 u36 36),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2311 101),Z6006,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2978 121),Z7317,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z669 u69 69),(R Z4384 u36 36),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1529,Z5370,Z1529,Z1529⟩,⟨(R u44 Z2447 44),(R Z6387 u116 116),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3206,(R Z7561 u116 116),Z3206,Z3206⟩⟩,⟨⟨Z904,Z4704,Z904,Z904⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5521,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2662,(R Z6694 u116 116),Z2662,Z2662⟩,⟨Z3310,(R Z7791 u116 116),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3742,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1174 u21 21),Z5087,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨Z2117,Z5805,Z2117,Z2117⟩,⟨(R u24 Z2863 24),Z7085,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u74 Z492 74),Z4112,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u27 Z1400 27),Z5182,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2356,Z6126,Z2356,Z2356⟩,⟨(R u44 Z3069 44),Z7361,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R u74 Z716 74),Z4496,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1545,Z5399,Z1545,Z1545⟩,⟨Z2541,Z6533,Z2541,Z2541⟩,⟨Z3252,Z7702,Z3252,Z3252⟩⟩,⟨⟨Z929,Z4943,Z929,Z929⟩,⟨(R Z1787 u36 36),Z5591,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u101 Z2740 101),Z6746,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3372,(R Z7843 u116 116),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3784,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1214 24),Z5107,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2181,Z5848,Z2181,Z2181⟩,⟨(R u121 Z2930 121),Z7132,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4216 u36 36),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1473 u21 21),Z5215,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2388,Z6160,Z2388,Z2388⟩,⟨(R u121 Z3143 121),(R Z7392 u116 116),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z771 u80 80),(R Z4564 u36 36),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u27 Z1572 27),Z5432,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2577,Z6565,Z2577,Z2577⟩,⟨Z3273,Z7731,Z3273,Z3273⟩⟩,⟨⟨(R u91 Z979 91),Z5011,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z5716 u36 36),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2783,Z6801,Z2783,Z2783⟩,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3577,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u85 Z1073 85),Z5048,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u104 (R u101 Z1985 101) 104),(R Z5760 u36 36),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨Z2819,Z6850,Z2819,Z2819⟩⟩,⟨⟨Z191,Z3854,Z191,Z191⟩,⟨(R u74 Z1347 74),Z5141,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z5974,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u57 Z2950 57),(R Z7167 u116 116),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z640 u5 5),Z4320,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1512,Z5320,Z1512,Z1512⟩,⟨Z2430,Z6362,Z2430,Z2430⟩,⟨Z3194,(R Z7535 u116 116),Z3194,Z3194⟩⟩,⟨⟨Z830,Z4656,Z830,Z830⟩,⟨Z1645,Z5490,Z1645,Z1645⟩,⟨(R Z2642 u116 116),Z6662,(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3295,Z7766,Z3295,Z3295⟩⟩⟩,⟨⟨⟨Z35,Z3645,Z35,Z35⟩,⟨(R u6 Z1112 6),Z5073,(R u6 Z1112 6),(R u6 Z1112 6)⟩,⟨(R u104 Z2054 104),(R Z5779 u36 36),(R u104 Z2054 104),(R u104 Z2054 104)⟩,⟨Z2845,(R Z6879 u116 116),Z2845,Z2845⟩⟩,⟨⟨(R (R (R u72 (R Z400 u70 70) 72) u80 80) u88 88),Z3884,(R (R (R u72 (R Z400 u70 70) 72) u80 80) u88 88),(R (R (R u72 (R Z400 u70 70) 72) u80 80) u88 88)⟩,⟨(R u91 Z1388 91),Z5163,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2320 101),Z6012,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2982 121),Z7347,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u16 Z674 16),Z4416,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1533,(R Z5376 u36 36),Z1533,Z1533⟩,⟨(R u104 Z2463 104),Z6494,(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3210,Z7565,Z3210,Z3210⟩⟩,⟨⟨Z910,Z4720,Z910,Z910⟩,⟨(R (R Z1735 u36 36) u38 38),Z5540,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2672 u36 36),Z6704,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3315,Z7795,Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3747,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u85 Z1189 85),Z5091,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u44 Z2129 44),Z5820,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨Z2870,(R Z7091 u116 116),Z2870,Z2870⟩⟩,⟨⟨(R u74 Z498 74),Z4140,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u91 Z1421 91),Z5188,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2362,Z6132,Z2362,Z2362⟩,⟨(R Z3101 u108 108),Z7367,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u16 Z726 16),(R Z4516 u36 36),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1549,Z5403,Z1549,Z1549⟩,⟨Z2553,Z6550,Z2553,Z2553⟩,⟨Z3260,(R Z7719 u116 116),Z3260,Z3260⟩⟩,⟨⟨Z933,Z4947,Z933,Z933⟩,⟨Z1799,Z5634,Z1799,Z1799⟩,⟨Z2753,Z6769,Z2753,Z2753⟩,⟨Z3378,Z7847,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3810,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u24 (R Z1224 u8 8) 24),Z5111,(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨(R Z2217 u108 108),Z5852,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2934 121),Z7136,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4255,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1483,Z5228,Z1483,Z1483⟩,⟨Z2403,Z6168,Z2403,Z2403⟩,⟨Z3155,Z7397,Z3155,Z3155⟩⟩,⟨⟨(R Z775 u80 80),(R Z4580 u36 36),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u91 Z1586 91),Z5452,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2587,Z6577,Z2587,Z2587⟩,⟨Z3277,(R Z7737 u116 116),Z3277,Z3277⟩⟩,⟨⟨Z989,(R Z5017 u36 36),Z989,Z989⟩,⟨(R u37 Z1885 37),Z5727,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2790,Z6805,Z2790,Z2790⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3602,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5055,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 Z1995 101),(R Z5765 u36 36),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2827,Z6854,Z2827,Z2827⟩⟩,⟨⟨(R (R u6 (R Z272 u5 5) 6) u38 38),Z3861,(R (R u6 (R Z272 u5 5) 6) u38 38),(R (R u6 (R Z272 u5 5) 6) u38 38)⟩,⟨(R u74 Z1353 74),Z5147,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u37 Z2278 37),Z5987,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2954 57),Z7171,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z648,Z4344,Z648,Z648⟩,⟨Z1517,(R Z5330 u36 36),Z1517,Z1517⟩,⟨Z2434,Z6377,Z2434,Z2434⟩,⟨Z3198,(R Z7553 u116 116),Z3198,Z3198⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4672,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5494,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2648,Z6672,Z2648,Z2648⟩,⟨Z3300,(R Z7783 u116 116),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3661,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u85 Z1128 85),Z5079,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u104 (R Z2058 u102 102) 104),(R Z5785 u36 36),(R u104 (R Z2058 u102 102) 104),(R u104 (R Z2058 u102 102) 104)⟩,⟨Z2854,Z6883,Z2854,Z2854⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4056,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1392 91),Z5172,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2341,Z6020,Z2341,Z2341⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7351,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z681,(R Z4432 u36 36),Z681,Z681⟩,⟨Z1537,(R Z5380 u36 36),Z1537,Z1537⟩,⟨(R (R Z2484 u80 80) u108 108),Z6514,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3233,Z7692,Z3233,Z3233⟩⟩,⟨⟨Z918,Z4904,Z918,Z918⟩,⟨Z1754,(R Z5547 u36 36),Z1754,Z1754⟩,⟨(R u37 Z2708 37),Z6734,(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3339,Z7835,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3753,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1199 u88 88),Z5096,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2160,Z5834,Z2160,Z2160⟩,⟨(R Z2880 u40 40),Z7118,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u74 Z504 74),Z4164,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u91 Z1425 91),Z5192,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2371,Z6146,Z2371,Z2371⟩,⟨(R u57 Z3106 57),(R Z7384 u116 116),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z737,Z4532,Z737,Z737⟩,⟨(R u27 Z1554 27),Z5409,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2560,(R Z6555 u116 116),Z2560,Z2560⟩,⟨Z3265,(R Z7723 u116 116),Z3265,Z3265⟩⟩,⟨⟨(R u27 Z945 27),Z4959,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1813,Z5689,Z1813,Z1813⟩,⟨Z2771,(R Z6775 u116 116),Z2771,Z2771⟩,⟨Z3385,Z7852,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3817,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5115,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2222,Z5863,Z2222,Z2222⟩,⟨(R u121 Z2938 121),Z7142,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4272,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1500,Z5264,Z1500,Z1500⟩,⟨Z2409,Z6250,Z2409,Z2409⟩,⟨Z3172,(R Z7518 u116 116),Z3172,Z3172⟩⟩,⟨⟨(R u16 Z783 16),Z4596,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u91 Z1596 91),Z5461,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2591 u116 116),(R Z6586 u116 116),(R Z2591 u116 116),(R Z2591 u116 116)⟩,⟨Z3281,Z7754,Z3281,Z3281⟩⟩,⟨⟨(R u24 Z1007 24),Z5022,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u101 Z1896 101),Z5735,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2800 u102 102),Z6834,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3632,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5059,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 Z1999 101),(R Z5770 u36 36),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2832,Z6871,Z2832,Z2832⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3873,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u91 Z1379 91),(R Z5152 u36 36),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2291 37),Z5991,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2974 121),Z7311,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z663,Z4360,Z663,Z663⟩,⟨Z1524,(R Z5363 u36 36),Z1524,Z1524⟩,⟨(R u16 Z2439 16),Z6381,(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3202,(R Z7557 u116 116),Z3202,Z3202⟩⟩,⟨⟨Z894,Z4688,Z894,Z894⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5504,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2654,Z6682,Z2654,Z2654⟩,⟨Z3305,(R Z7787 u116 116),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3668,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1148,Z5083,Z1148,Z1148⟩,⟨(R u121 Z2102 121),Z5789,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2858,Z7062,Z2858,Z2858⟩⟩,⟨⟨(R u74 Z486 74),Z4092,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u27 Z1396 27),Z5177,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2351 u38 38),Z6024,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7357,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u6 Z691 6),Z4456,(R u6 Z691 6),(R u6 Z691 6)⟩,⟨Z1541,Z5388,Z1541,Z1541⟩,⟨(R u121 Z2523 121),Z6524,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3245,Z7696,Z3245,Z3245⟩⟩,⟨⟨Z924,(R Z4927 u36 36),Z924,Z924⟩,⟨Z1762,Z5569,Z1762,Z1762⟩,⟨(R u101 Z2732 101),Z6742,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3353,(R Z7839 u116 116),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3775,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1206 24),Z5101,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R Z2164 u108 108),Z5844,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u104 Z2899 104),Z7125,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u74 Z509 74),Z4180,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u91 Z1429 91),Z5201,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2379 u102 102),Z6152,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R u121 Z3136 121),(R Z7388 u116 116),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z765,Z4548,Z765,Z765⟩,⟨(R u27 Z1564 27),Z5416,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2565,Z6559,Z2565,Z2565⟩,⟨Z3269,(R Z7727 u116 116),Z3269,Z3269⟩⟩,⟨⟨(R u91 Z970 91),(R Z5002 u36 36),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u104 Z1845 104),(R Z5712 u36 36),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2778 u38 38),Z6795,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3441⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3825,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5129,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2229 44),Z5871,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2942 121),(R Z7159 u116 116),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z565,Z4292,Z565,Z565⟩,⟨Z1504,(R Z5274 u36 36),Z1504,Z1504⟩,⟨Z2415,Z6281,Z2415,Z2415⟩,⟨Z3178,Z7525,Z3178,Z3178⟩⟩,⟨⟨(R u16 Z790 16),Z4612,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1606,(R Z5468 u36 36),Z1606,Z1606⟩,⟨Z2600,Z6594,Z2600,Z2600⟩,⟨Z3285,Z7758,Z3285,Z3285⟩⟩,⟨⟨(R Z1036 u88 88),Z5038,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),Z5743,(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,⟨(R Z2805 u102 102),Z6838,(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3572,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u85 Z1069 85),Z5043,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u37 Z1972 37),Z5751,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2813,Z6845,Z2813,Z2813⟩⟩,⟨⟨(R u72 Z185 72),Z3837,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R Z1331 u10 10),Z5136,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u44 Z2239 44),Z5966,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 Z2947 57),Z7164,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4308,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1509,Z5316,Z1509,Z1509⟩,⟨Z2424,Z6288,Z2424,Z2424⟩,⟨Z3188,Z7530,Z3188,Z3188⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4640,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u24 (R u16 Z1623 16) 24),Z5481,(R u24 (R u16 Z1623 16) 24),(R u24 (R u16 Z1623 16) 24)⟩,⟨Z2636,Z6656,Z2636,Z2636⟩,⟨Z3292,(R Z7763 u116 116),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3641,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 (R u6 Z1109 6) 24),Z5067,(R u24 (R u6 Z1109 6) 24),(R u24 (R u6 Z1109 6) 24)⟩,⟨(R u104 Z2045 104),(R Z5775 u36 36),(R u104 Z2045 104),(R u104 Z2045 104)⟩,⟨Z2840,Z6876,Z2840,Z2840⟩⟩,⟨⟨(R u72 Z335 72),Z3881,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u91 Z1384 91),Z5158,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2313 101),Z6007,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2979 121),Z7319,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z670 u69 69),Z4404,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1530,Z5372,Z1530,Z1530⟩,⟨(R u44 (R u16 Z2448 16) 44),(R Z6388 u116 116),(R u44 (R u16 Z2448 16) 44),(R u44 (R u16 Z2448 16) 44)⟩,⟨Z3207,(R Z7562 u116 116),Z3207,Z3207⟩⟩,⟨⟨Z905,Z4708,Z905,Z905⟩,⟨Z1712,(R Z5532 u36 36),Z1712,Z1712⟩,⟨Z2665,(R Z6698 u116 116),Z2665,Z2665⟩,⟨Z3311,(R Z7792 u116 116),Z3311,Z3311⟩⟩⟩,⟨⟨⟨Z88,Z3743,Z88,Z88⟩,⟨(R u85 Z1186 85),Z5088,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u44 Z2118 44),Z5807,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨Z2864,Z7086,Z2864,Z2864⟩⟩,⟨⟨(R u74 Z495 74),Z4116,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u27 Z1401 27),Z5183,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2358,Z6129,Z2358,Z2358⟩,⟨Z3074,Z7364,Z3074,Z3074⟩⟩,⟨⟨(R (R Z721 u70 70) u80 80),Z4500,(R (R Z721 u70 70) u80 80),(R (R Z721 u70 70) u80 80)⟩,⟨Z1546,Z5400,Z1546,Z1546⟩,⟨Z2542,Z6534,Z2542,Z2542⟩,⟨Z3257,Z7703,Z3257,Z3257⟩⟩,⟨⟨Z930,Z4944,Z930,Z930⟩,⟨(R Z1788 u36 36),Z5596,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z6747,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨Z3373,(R Z7844 u116 116),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z141,Z3786,Z141,Z141⟩,⟨(R u24 Z1216 24),Z5108,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2207,Z5849,Z2207,Z2207⟩,⟨(R u121 Z2931 121),(R Z7133 u116 116),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4228,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u85 Z1475 85),Z5218,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2389,Z6162,Z2389,Z2389⟩,⟨(R u121 Z3144 121),(R Z7393 u116 116),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4568 u36 36),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u91 Z1580 91),Z5436,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2584,Z6566,Z2584,Z2584⟩,⟨Z3274,Z7732,Z3274,Z3274⟩⟩,⟨⟨(R u91 Z980 91),(R Z5012 u36 36),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1878 37),Z5718,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2784,(R Z6802 u116 116),Z2784,Z2784⟩,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3579,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u85 Z1077 85),Z5051,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u104 (R u101 Z1986 101) 104),(R Z5761 u36 36),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨Z2821,Z6851,Z2821,Z2821⟩⟩,⟨⟨(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),Z3858,(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38)⟩,⟨(R u74 Z1350 74),Z5144,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z5976,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u57 Z2951 57),(R Z7168 u116 116),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z642 u5 5),Z4324,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1513,Z5321,Z1513,Z1513⟩,⟨Z2431,Z6364,Z2431,Z2431⟩,⟨Z3195,Z7536,Z3195,Z3195⟩⟩,⟨⟨(R u65 Z859 65),Z4660,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5491,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R Z2644 u116 116),Z6664,(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3296,Z7767,Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3647,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u6 Z1114 6),Z5074,(R u6 Z1114 6),(R u6 Z1114 6)⟩,⟨(R u104 (R u72 Z2055 72) 104),(R Z5780 u36 36),(R u104 (R u72 Z2055 72) 104),(R u104 (R u72 Z2055 72) 104)⟩,⟨Z2847,(R Z6880 u116 116),Z2847,Z2847⟩⟩,⟨⟨Z406,Z3886,Z406,Z406⟩,⟨(R u91 Z1389 91),Z5165,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2322 101),(R Z6014 u116 116),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z2998,Z7348,Z2998,Z2998⟩⟩,⟨⟨(R u16 Z675 16),Z4420,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1534,(R Z5377 u36 36),Z1534,Z1534⟩,⟨Z2464,Z6498,Z2464,Z2464⟩,⟨Z3211,Z7566,Z3211,Z3211⟩⟩,⟨⟨Z911,Z4724,Z911,Z911⟩,⟨(R Z1737 u38 38),(R Z5544 u36 36),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2700,Z6706,Z2700,Z2700⟩,⟨Z3316,Z7796,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3749,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 Z1190 85),(R Z5092 u36 36),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2148,Z5822,Z2148,Z2148⟩,⟨(R u24 Z2872 24),Z7092,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u74 Z499 74),Z4148,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u91 Z1422 91),Z5189,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2365,Z6134,Z2365,Z2365⟩,⟨(R (R Z3102 u108 108) u116 116),Z7368,(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨(R u16 Z727 16),Z4520,(R u16 Z727 16),(R u16 Z727 16)⟩,⟨Z1551,Z5404,Z1551,Z1551⟩,⟨Z2554,Z6552,Z2554,Z2554⟩,⟨Z3262,Z7720,Z3262,Z3262⟩⟩,⟨⟨Z934,Z4948,Z934,Z934⟩,⟨Z1801,Z5636,Z1801,Z1801⟩,⟨Z2764,Z6770,Z2764,Z2764⟩,⟨Z3380,Z7848,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3811,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u24 (R Z1225 u8 8) 24),Z5112,(R u24 (R Z1225 u8 8) 24),(R u24 (R Z1225 u8 8) 24)⟩,⟨(R Z2219 u108 108),Z5853,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2935 121),Z7139,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4256,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u85 Z1487 85),Z5231,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2404,Z6237,Z2404,Z2404⟩,⟨Z3158,Z7512,Z3158,Z3158⟩⟩,⟨⟨(R u16 Z778 16),(R Z4584 u36 36),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u91 Z1590 91),(R Z5454 u36 36),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2588 u116 116),Z6578,(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3278,Z7738,Z3278,Z3278⟩⟩,⟨⟨(R u24 Z1001 24),(R Z5018 u36 36),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5728,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2792,Z6829,Z2792,Z2792⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3603,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5056,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 Z1996 101),(R Z5767 u36 36),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2829,Z6855,Z2829,Z2829⟩⟩,⟨⟨Z300,Z3862,Z300,Z300⟩,⟨Z1355,(R Z5148 u36 36),Z1355,Z1355⟩,⟨(R u37 Z2281 37),Z5988,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 Z2955 57),Z7172,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z654,Z4348,Z654,Z654⟩,⟨Z1518,Z5333,Z1518,Z1518⟩,⟨Z2435,Z6378,Z2435,Z2435⟩,⟨Z3199,Z7554,Z3199,Z3199⟩⟩,⟨⟨(R u65 Z872 65),Z4676,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5496,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2649,(R Z6674 u116 116),Z2649,Z2649⟩,⟨Z3301,Z7784,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3663,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u85 Z1130 85),Z5080,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u57 Z2067 57),(R Z5786 u36 36),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2855,Z7057,Z2855,Z2855⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4080,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1393 91),Z5174,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2342,Z6021,Z2342,Z2342⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7352,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u16 (R u6 Z685 6) 16),Z4444,(R u16 (R u6 Z685 6) 16),(R u16 (R u6 Z685 6) 16)⟩,⟨Z1538,Z5382,Z1538,Z1538⟩,⟨(R u57 Z2490 57),Z6516,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3234,(R Z7693 u116 116),Z3234,Z3234⟩⟩,⟨⟨Z920,Z4910,Z920,Z920⟩,⟨(R Z1759 u102 102),(R Z5548 u36 36),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u37 Z2712 37),Z6737,(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3341,Z7836,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3754,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1202 24),Z5098,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u74 Z2161 74),Z5839,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨Z2887,Z7122,Z2887,Z2887⟩⟩,⟨⟨(R u74 Z506 74),Z4168,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u91 Z1426 91),Z5193,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2374,Z6147,Z2374,Z2374⟩,⟨(R u57 Z3112 57),Z7385,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z739,Z4536,Z739,Z739⟩,⟨(R u27 Z1558 27),Z5412,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2562,(R Z6556 u116 116),Z2562,Z2562⟩,⟨Z3266,Z7724,Z3266,Z3266⟩⟩,⟨⟨(R u27 Z954 27),Z4963,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1814,Z5691,Z1814,Z1814⟩,⟨(R Z2774 u38 38),Z6776,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3386⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3820,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5116,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2224 44),Z5868,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2939 121),Z7143,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4276 u36 36),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1501,(R Z5269 u36 36),Z1501,Z1501⟩,⟨Z2411,Z6251,Z2411,Z2411⟩,⟨Z3173,Z7519,Z3173,Z3173⟩⟩,⟨⟨(R u16 Z784 16),Z4600,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u91 Z1597 91),Z5462,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2592,(R Z6588 u116 116),Z2592,Z2592⟩,⟨Z3282,(R Z7755 u116 116),Z3282,Z3282⟩⟩,⟨⟨(R u24 Z1008 24),Z5026,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u101 Z1898 101),Z5736,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2802 u102 102),(R Z6835 u116 116),(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3633,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1095,Z5062,Z1095,Z1095⟩,⟨(R u101 Z2000 101),(R Z5771 u36 36),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2833,Z6872,Z2833,Z2833⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3874,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u91 Z1380 91),(R Z5153 u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2304 101),Z5992,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2975 121),Z7314,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z665 u69 69),Z4364,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1526,Z5364,Z1526,Z1526⟩,⟨(R u44 Z2441 44),Z6383,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3203,Z7558,Z3203,Z3203⟩⟩,⟨⟨Z896,Z4692,Z896,Z896⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5505,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2656,Z6684,Z2656,Z2656⟩,⟨Z3306,Z7788,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3670,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1155 24),Z5084,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u121 Z2106 121),Z5793,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2859,(R Z7064 u116 116),Z2859,Z2859⟩⟩,⟨⟨(R u74 Z488 74),Z4096,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u27 Z1397 27),Z5179,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2353 u38 38),Z6026,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7358 u116 116),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u74 Z703 74),Z4464,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1542,Z5390,Z1542,Z1542⟩,⟨(R u121 Z2525 121),Z6526,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3246,Z7699,Z3246,Z3246⟩⟩,⟨⟨Z925,Z4929,Z925,Z925⟩,⟨(R Z1763 u102 102),Z5570,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u101 Z2734 101),Z6743,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3355,Z7840,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3776,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1208 24),Z5103,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2170,Z5845,Z2170,Z2170⟩,⟨(R (R Z2907 u88 88) u116 116),Z7127,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R u74 Z510 74),Z4184,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u91 Z1430 91),Z5204,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2380 u102 102),(R Z6154 u116 116),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u121 Z3137 121),Z7389,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z766,Z4552,Z766,Z766⟩,⟨(R u27 Z1565 27),Z5417,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2567,Z6560,Z2567,Z2567⟩,⟨Z3270,(R Z7728 u116 116),Z3270,Z3270⟩⟩,⟨⟨(R u91 Z971 91),Z5005,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1848,(R Z5713 u36 36),Z1848,Z1848⟩,⟨(R Z2779 u38 38),Z6796,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3443⟩⟩,⟨⟨⟨(R u72 Z180 72),Z3829,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5131,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2230 44),Z5872,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2943 121),Z7160,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u44 (R u16 Z583 16) 44),Z4296,(R u44 (R u16 Z583 16) 44),(R u44 (R u16 Z583 16) 44)⟩,⟨Z1505,(R Z5276 u36 36),Z1505,Z1505⟩,⟨Z2416,Z6282,Z2416,Z2416⟩,⟨Z3180,Z7526,Z3180,Z3180⟩⟩,⟨⟨(R u16 Z793 16),Z4616,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u24 (R u16 Z1614 16) 24),(R Z5469 u36 36),(R u24 (R u16 Z1614 16) 24),(R u24 (R u16 Z1614 16) 24)⟩,⟨Z2616,Z6596,Z2616,Z2616⟩,⟨Z3288,(R Z7759 u116 116),Z3288,Z3288⟩⟩,⟨⟨(R (R Z1037 u88 88) u116 116),Z5039,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨Z1958,Z5747,Z1958,Z1958⟩,⟨Z2806,Z6839,Z2806,Z2806⟩,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3574,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u85 Z1070 85),Z5044,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 Z1973 37),Z5752,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2815,Z6846,Z2815,Z2815⟩⟩,⟨⟨(R u72 Z186 72),Z3839,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1344,(R Z5138 u36 36),Z1344,Z1344⟩,⟨(R u44 Z2242 44),Z5967,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 Z2948 57),Z7165,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z621,Z4312,Z621,Z621⟩,⟨Z1510,(R Z5317 u36 36),Z1510,Z1510⟩,⟨Z2427,Z6357,Z2427,Z2427⟩,⟨Z3192,Z7533,Z3192,Z3192⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z4644,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u24 (R u16 Z1626 16) 24),Z5487,(R u24 (R u16 Z1626 16) 24),(R u24 (R u16 Z1626 16) 24)⟩,⟨Z2639,(R Z6658 u116 116),Z2639,Z2639⟩,⟨Z3293,(R Z7764 u116 116),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3642,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u24 Z1110 24),Z5069,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u104 (R u72 Z2046 72) 104),(R Z5776 u36 36),(R u104 (R u72 Z2046 72) 104),(R u104 (R u72 Z2046 72) 104)⟩,⟨Z2841,Z6877,Z2841,Z2841⟩⟩,⟨⟨(R Z352 u69 69),Z3882,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u91 Z1385 91),Z5159,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2316 101),Z6008,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2980 121),Z7343,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z671,Z4408,Z671,Z671⟩,⟨Z1531,(R Z5374 u36 36),Z1531,Z1531⟩,⟨(R u16 Z2451 16),Z6390,(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3208,(R Z7563 u116 116),Z3208,Z3208⟩⟩,⟨⟨Z906,Z4712,Z906,Z906⟩,⟨(R (R Z1733 u36 36) u38 38),Z5533,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R Z2668 u36 36),(R Z6700 u116 116),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3312,(R Z7793 u116 116),Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3745,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u85 Z1187 85),Z5089,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2122,Z5818,Z2122,Z2122⟩,⟨(R u24 Z2866 24),Z7089,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u74 Z496 74),Z4128,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u27 Z1403 27),Z5184,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2359,Z6130,Z2359,Z2359⟩,⟨(R (R Z3099 u108 108) u116 116),Z7365,(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨Z724,Z4508,Z724,Z724⟩,⟨Z1547,Z5401,Z1547,Z1547⟩,⟨Z2551,Z6536,Z2551,Z2551⟩,⟨Z3258,Z7704,Z3258,Z3258⟩⟩,⟨⟨Z931,Z4945,Z931,Z931⟩,⟨Z1791,Z5601,Z1791,Z1791⟩,⟨(R u101 (R u85 Z2745 85) 101),Z6765,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨Z3375,(R Z7845 u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3789,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u24 Z1219 24),Z5109,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2211,Z5850,Z2211,Z2211⟩,⟨(R u121 Z2932 121),Z7134,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4240,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u85 Z1481 85),Z5221,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2392,Z6164,Z2392,Z2392⟩,⟨(R u121 Z3149 121),Z7395,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4572 u36 36),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u91 Z1584 91),Z5441,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2585,Z6567,Z2585,Z2585⟩,⟨Z3275,Z7735,Z3275,Z3275⟩⟩,⟨⟨(R u91 Z982 91),(R Z5013 u36 36),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1879 37),Z5720,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2786,Z6803,Z2786,Z2786⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3589,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u85 Z1081 85),Z5052,(R u85 Z1081 85),(R u85 Z1081 85)⟩,⟨(R u104 (R u101 Z1987 101) 104),(R Z5763 u36 36),(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨Z2824,(R Z6852 u116 116),Z2824,Z2824⟩⟩,⟨⟨(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38),Z3859,(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38)⟩,⟨Z1351,Z5145,Z1351,Z1351⟩,⟨(R u44 (R Z2249 u36 36) 44),Z5985,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u57 Z2952 57),(R Z7169 u116 116),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z643 u5 5),Z4328,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1514,Z5323,Z1514,Z1514⟩,⟨Z2432,Z6366,Z2432,Z2432⟩,⟨Z3196,Z7538,Z3196,Z3196⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4664,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R Z1654 u88 88),Z5492,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2645 u116 116),Z6666,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3297,Z7768,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3649,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u6 Z1115 6),Z5077,(R u6 Z1115 6),(R u6 Z1115 6)⟩,⟨(R u104 (R u72 Z2056 72) 104),(R Z5783 u36 36),(R u104 (R u72 Z2056 72) 104),(R u104 (R u72 Z2056 72) 104)⟩,⟨Z2850,Z6881,Z2850,Z2850⟩⟩,⟨⟨(R u1 Z417 1),Z3888,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1390 91),Z5168,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2325,(R Z6016 u116 116),Z2325,Z2325⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7349 u116 116),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u6 Z679 6),Z4424,(R u6 Z679 6),(R u6 Z679 6)⟩,⟨Z1535,(R Z5378 u36 36),Z1535,Z1535⟩,⟨(R u104 Z2469 104),Z6510,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3219,Z7688,Z3219,Z3219⟩⟩,⟨⟨Z913,Z4728,Z913,Z913⟩,⟨Z1752,(R Z5545 u36 36),Z1752,Z1752⟩,⟨(R u37 Z2703 37),Z6712,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3322,(R Z7833 u116 116),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3750,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1193,Z5093,Z1193,Z1193⟩,⟨(R u74 Z2150 74),Z5828,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u24 Z2874 24),Z7093,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u74 Z500 74),(R Z4152 u36 36),(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u91 Z1423 91),Z5190,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2367,Z6136,Z2367,Z2367⟩,⟨(R (R Z3103 u108 108) u116 116),Z7369,(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨(R u16 Z728 16),Z4524,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1552,Z5405,Z1552,Z1552⟩,⟨Z2557,(R Z6553 u116 116),Z2557,Z2557⟩,⟨Z3263,Z7721,Z3263,Z3263⟩⟩,⟨⟨Z935,Z4949,Z935,Z935⟩,⟨Z1811,Z5656,Z1811,Z1811⟩,⟨Z2766,Z6773,Z2766,Z2766⟩,⟨Z3382,(R Z7849 u116 116),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3813,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u24 (R Z1226 u8 8) 24),Z5113,(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨(R Z2220 u108 108),Z5854,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2936 121),Z7140,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4264,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u85 Z1493 85),(R Z5258 u36 36),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2405,Z6239,Z2405,Z2405⟩,⟨Z3160,Z7516,Z3160,Z3160⟩⟩,⟨⟨(R u16 Z780 16),(R Z4588 u36 36),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u91 Z1591 91),Z5456,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2589 u116 116),Z6579,(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3279,Z7739,Z3279,Z3279⟩⟩,⟨⟨(R u24 Z1002 24),(R Z5020 u36 36),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u101 Z1894 101),Z5733,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2794,Z6830,Z2794,Z2794⟩,Z3539⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3613,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5057,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 Z1997 101),(R Z5768 u36 36),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2830,Z6869,Z2830,Z2830⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3866,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u27 Z1377 27),(R Z5150 u36 36),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2284 37),Z5989,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z2956 57),Z7309,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z656,Z4352,Z656,Z656⟩,⟨Z1519,Z5334,Z1519,Z1519⟩,⟨(R u44 Z2436 44),Z6379,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3200,Z7555,Z3200,Z3200⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4680,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5499,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2651,Z6678,Z2651,Z2651⟩,⟨Z3302,Z7785,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3665,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1139,Z5081,Z1139,Z1139⟩,⟨(R u121 Z2093 121),(R Z5787 u36 36),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2856,Z7058,Z2856,Z2856⟩⟩,⟨⟨(R u65 Z443 65),(R Z4084 u36 36),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1394,Z5175,Z1394,Z1394⟩,⟨Z2345,Z6022,Z2345,Z2345⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7353,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u16 (R u6 Z686 6) 16),Z4448,(R u16 (R u6 Z686 6) 16),(R u16 (R u6 Z686 6) 16)⟩,⟨Z1539,Z5383,Z1539,Z1539⟩,⟨(R u121 Z2516 121),(R Z6518 u116 116),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3239,Z7694,Z3239,Z3239⟩⟩,⟨⟨Z921,Z4914,Z921,Z921⟩,⟨(R Z1760 u102 102),Z5552,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u37 Z2714 37),Z6738,(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3351,(R Z7837 u116 116),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3756,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1203 24),Z5099,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u74 Z2162 74),Z5841,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u104 Z2888 104),Z7123,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u74 Z507 74),Z4175,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u91 Z1427 91),Z5194,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2376 u102 102),Z6148,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u57 Z3118 57),Z7386,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z761,Z4540,Z761,Z761⟩,⟨(R u27 Z1559 27),Z5414,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2563,Z6557,Z2563,Z2563⟩,⟨Z3267,Z7725,Z3267,Z3267⟩⟩,⟨⟨(R u91 Z964 91),Z4972,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1815,(R Z5709 u36 36),Z1815,Z1815⟩,⟨(R Z2776 u38 38),Z6777,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3388⟩⟩,⟨⟨⟨Z175,Z3823,Z175,Z175⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5125,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2226 44),Z5869,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2940 121),Z7144,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4284,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1502,(R Z5270 u36 36),Z1502,Z1502⟩,⟨Z2413,(R Z6278 u116 116),Z2413,Z2413⟩,⟨Z3174,Z7521,Z3174,Z3174⟩⟩,⟨⟨(R u16 Z787 16),Z4604,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u91 Z1598 91),Z5463,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2593 u116 116),Z6590,(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3283,Z7756,Z3283,Z3283⟩⟩,⟨⟨Z1018,Z5029,Z1018,Z1018⟩,⟨(R u101 Z1899 101),Z5737,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2803 u102 102),Z6836,(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3635,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z1106 24),(R Z5063 u36 36),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u104 Z2042 104),(R Z5772 u36 36),(R u104 Z2042 104),(R u104 Z2042 104)⟩,⟨Z2834,Z6873,Z2834,Z2834⟩⟩,⟨⟨(R u72 Z331 72),Z3875,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u91 Z1381 91),(R Z5154 u36 36),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2307 101),Z5994,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2976 121),Z7315,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z666 u69 69),Z4368,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1527,Z5366,Z1527,Z1527⟩,⟨(R u44 (R u16 Z2442 16) 44),(R Z6385 u116 116),(R u44 (R u16 Z2442 16) 44),(R u44 (R u16 Z2442 16) 44)⟩,⟨Z3204,Z7559,Z3204,Z3204⟩⟩,⟨⟨Z898,Z4696,Z898,Z898⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5507,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2658,(R Z6690 u116 116),Z2658,Z2658⟩,⟨Z3308,Z7789,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3727,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u24 Z1157 24),Z5085,(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨(R u121 Z2109 121),Z5796,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2860,Z7065,Z2860,Z2860⟩⟩,⟨⟨(R u74 Z489 74),Z4104,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u27 Z1398 27),Z5180,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2354 u38 38),Z6028,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3052,Z7359,Z3052,Z3052⟩⟩,⟨⟨(R u74 Z704 74),Z4472,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1543,Z5394,Z1543,Z1543⟩,⟨(R u121 Z2529 121),Z6530,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3247,Z7700,Z3247,Z3247⟩⟩,⟨⟨Z926,Z4930,Z926,Z926⟩,⟨Z1765,Z5584,Z1765,Z1765⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z6744 u116 116),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨Z3357,Z7841,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3780,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1210 24),Z5104,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u44 Z2175 44),Z5846,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u57 Z2916 57),Z7128,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u74 Z511 74),Z4192,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨Z1447,Z5211,Z1447,Z1447⟩,⟨(R Z2381 u102 102),(R Z6156 u116 116),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R u121 Z3138 121),Z7390,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z768,(R Z4556 u36 36),Z768,Z768⟩,⟨(R u27 Z1566 27),(R Z5421 u36 36),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2573,Z6562,Z2573,Z2573⟩,⟨Z3271,(R Z7729 u116 116),Z3271,Z3271⟩⟩,⟨⟨(R u91 Z973 91),Z5008,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u104 Z1851 104),(R Z5714 u36 36),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2780,Z6797,Z2780,Z2780⟩,Z3445⟩⟩,⟨⟨⟨Z181,Z3830,Z181,Z181⟩,⟨Z1307,Z5132,Z1307,Z1307⟩,⟨(R u44 Z2233 44),Z5958,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2944 121),Z7161,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u44 (R u16 Z584 16) 44),Z4299,(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,⟨Z1506,Z5285,Z1506,Z1506⟩,⟨Z2418,Z6283,Z2418,Z2418⟩,⟨Z3181,(R Z7527 u116 116),Z3181,Z3181⟩⟩,⟨⟨(R u16 Z796 16),Z4624,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u24 (R u16 Z1620 16) 24),(R Z5470 u36 36),(R u24 (R u16 Z1620 16) 24),(R u24 (R u16 Z1620 16) 24)⟩,⟨Z2618,Z6598,Z2618,Z2618⟩,⟨Z3289,Z7760,Z3289,Z3289⟩⟩,⟨⟨(R (R Z1038 u88 88) u116 116),Z5040,(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨(R u37 Z1969 37),Z5748,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2808,Z6842,Z2808,Z2808⟩,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3575,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u85 Z1072 85),Z5047,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u37 Z1974 37),(R Z5757 u36 36),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2817,Z6847,Z2817,Z2817⟩⟩,⟨⟨Z187,Z3841,Z187,Z187⟩,⟨(R u74 Z1345 74),Z5140,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u44 (R Z2244 u36 36) 44),Z5968,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u57 Z2949 57),Z7166,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z634,Z4316,Z634,Z634⟩,⟨Z1511,Z5319,Z1511,Z1511⟩,⟨Z2429,Z6359,Z2429,Z2429⟩,⟨Z3193,Z7534,Z3193,Z3193⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4652,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨Z1636,Z5488,Z1636,Z1636⟩,⟨(R Z2641 u116 116),(R Z6660 u116 116),(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3294,(R Z7765 u116 116),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3644,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u24 (R u6 Z1111 6) 24),Z5072,(R u24 (R u6 Z1111 6) 24),(R u24 (R u6 Z1111 6) 24)⟩,⟨(R u104 (R u72 Z2047 72) 104),(R Z5778 u36 36),(R u104 (R u72 Z2047 72) 104),(R u104 (R u72 Z2047 72) 104)⟩,⟨Z2843,(R Z6878 u116 116),Z2843,Z2843⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z3883,(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨(R u91 Z1387 91),Z5161,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2317 101),Z6010,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2981 121),Z7344,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u16 (R u6 Z673 6) 16),Z4412,(R u16 (R u6 Z673 6) 16),(R u16 (R u6 Z673 6) 16)⟩,⟨Z1532,(R Z5375 u36 36),Z1532,Z1532⟩,⟨(R u44 (R u16 Z2454 16) 44),Z6394,(R u44 (R u16 Z2454 16) 44),(R u44 (R u16 Z2454 16) 44)⟩,⟨Z3209,Z7564,Z3209,Z3209⟩⟩,⟨⟨Z909,Z4716,Z909,Z909⟩,⟨(R (R Z1734 u36 36) u38 38),Z5535,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R Z2670 u36 36),Z6702,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3314,Z7794,Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3746,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u85 Z1188 85),Z5090,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u44 Z2128 44),Z5819,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u24 Z2868 24),Z7090,(R u24 Z2868 24),(R u24 Z2868 24)⟩⟩,⟨⟨(R u74 Z497 74),Z4132,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u27 Z1404 27),Z5187,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2361,Z6131,Z2361,Z2361⟩,⟨(R Z3100 u116 116),(R Z7366 u116 116),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u16 Z725 16),Z4512,(R u16 Z725 16),(R u16 Z725 16)⟩,⟨Z1548,Z5402,Z1548,Z1548⟩,⟨Z2552,Z6546,Z2552,Z2552⟩,⟨Z3259,Z7718,Z3259,Z3259⟩⟩,⟨⟨Z932,Z4946,Z932,Z932⟩,⟨Z1797,Z5606,Z1797,Z1797⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6768,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨Z3376,Z7846,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3799,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u24 (R Z1222 u8 8) 24),Z5110,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨Z2214,Z5851,Z2214,Z2214⟩,⟨(R u121 Z2933 121),Z7135,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4244,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u85 Z1482 85),Z5224,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2401,Z6166,Z2401,Z2401⟩,⟨(R u121 Z3150 121),Z7396,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4576 u36 36),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u91 Z1585 91),Z5443,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2586,Z6568,Z2586,Z2586⟩,⟨Z3276,Z7736,Z3276,Z3276⟩⟩,⟨⟨Z985,(R Z5014 u36 36),Z985,Z985⟩,⟨(R u37 Z1880 37),Z5721,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2788,Z6804,Z2788,Z2788⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3596,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u85 Z1086 85),Z5054,(R u85 Z1086 85),(R u85 Z1086 85)⟩,⟨(R u104 (R u101 Z1988 101) 104),(R Z5764 u36 36),(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨Z2826,Z6853,Z2826,Z2826⟩⟩,⟨⟨(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),Z3860,(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38)⟩,⟨(R u74 Z1352 74),Z5146,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2276,Z5986,Z2276,Z2276⟩,⟨(R u57 Z2953 57),Z7170,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z647,(R Z4332 u36 36),Z647,Z647⟩,⟨Z1515,Z5326,Z1515,Z1515⟩,⟨Z2433,Z6368,Z2433,Z2433⟩,⟨Z3197,Z7552,Z3197,Z3197⟩⟩,⟨⟨(R u65 Z866 65),Z4668,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1655 u80 80),Z5493,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2646,Z6668,Z2646,Z2646⟩,⟨Z3299,Z7782,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3651,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u85 Z1126 85),(R Z5078 u36 36),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u104 (R u72 Z2057 72) 104),(R Z5784 u36 36),(R u104 (R u72 Z2057 72) 104),(R u104 (R u72 Z2057 72) 104)⟩,⟨Z2853,Z6882,Z2853,Z2853⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3891,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1391 91),Z5171,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2329,Z6018,Z2329,Z2329⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7350,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u6 Z680 6),Z4428,(R u6 Z680 6),(R u6 Z680 6)⟩,⟨Z1536,(R Z5379 u36 36),Z1536,Z1536⟩,⟨(R u104 Z2475 104),Z6512,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3232,Z7691,Z3232,Z3232⟩⟩,⟨⟨Z914,Z4732,Z914,Z914⟩,⟨Z1753,(R Z5546 u36 36),Z1753,Z1753⟩,⟨(R u37 Z2706 37),Z6732,(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3326,Z7834,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3752,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1194,Z5095,Z1194,Z1194⟩,⟨(R u74 Z2152 74),Z5832,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u24 Z2877 24),Z7094,(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R u74 Z501 74),Z4156,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u91 Z1424 91),Z5191,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2368,Z6145,Z2368,Z2368⟩,⟨Z3105,Z7383,Z3105,Z3105⟩⟩,⟨⟨(R u16 Z733 16),Z4528,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1553,Z5408,Z1553,Z1553⟩,⟨Z2558,(R Z6554 u116 116),Z2558,Z2558⟩,⟨Z3264,Z7722,Z3264,Z3264⟩⟩,⟨⟨(R u27 Z941 27),Z4957,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1812,Z5661,Z1812,Z1812⟩,⟨Z2768,Z6774,Z2768,Z2768⟩,⟨Z3384,(R Z7850 u116 116),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3816,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u24 (R Z1227 u8 8) 24),Z5114,(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨(R Z2221 u108 108),Z5857,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2937 121),(R Z7141 u116 116),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4268,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1496,Z5261,Z1496,Z1496⟩,⟨Z2406,Z6249,Z2406,Z2406⟩,⟨Z3166,Z7517,Z3166,Z3166⟩⟩,⟨⟨(R u16 Z781 16),Z4592,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u91 Z1592 91),Z5457,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2590 u116 116),Z6580,(R Z2590 u116 116),(R Z2590 u116 116)⟩,⟨Z3280,Z7740,Z3280,Z3280⟩⟩,⟨⟨Z1005,Z5021,Z1005,Z1005⟩,⟨(R u101 Z1895 101),Z5734,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2797,Z6833,Z2797,Z2797⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3620,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5058,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u101 Z1998 101),(R Z5769 u36 36),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2831,(R Z6870 u116 116),Z2831,Z2831⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3868,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u91 Z1378 91),(R Z5151 u36 36),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u37 Z2285 37),Z5990,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2973 121),Z7310,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z660,Z4356,Z660,Z660⟩,⟨Z1521,Z5348,Z1521,Z1521⟩,⟨Z2438,Z6380,Z2438,Z2438⟩,⟨Z3201,Z7556,Z3201,Z3201⟩⟩,⟨⟨Z883,Z4684,Z883,Z883⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5503,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2652,Z6680,Z2652,Z2652⟩,⟨Z3303,Z7786,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3666,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R (R Z1147 u70 70) u88 88),Z5082,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨(R u121 Z2096 121),(R Z5788 u36 36),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2857,Z7059,Z2857,Z2857⟩⟩,⟨⟨(R u65 Z450 65),Z4088,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1395 27),Z5176,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2348,Z6023,Z2348,Z2348⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7356,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u16 Z687 16),Z4452,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1540,Z5387,Z1540,Z1540⟩,⟨(R u121 Z2519 121),Z6522,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3240,Z7695,Z3240,Z3240⟩⟩,⟨⟨Z922,Z4926,Z922,Z922⟩,⟨(R Z1761 u102 102),Z5568,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u101 Z2729 101),Z6739,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3352,(R Z7838 u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3757,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1205 24),Z5100,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u74 Z2163 74),Z5843,(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u104 Z2893 104),(R Z7124 u116 116),(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨(R u74 Z508 74),Z4176,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u91 Z1428 91),Z5197,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2377 u102 102),Z6150,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u121 Z3132 121),Z7387,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z764,Z4544,Z764,Z764⟩,⟨(R u27 Z1560 27),Z5415,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2564,Z6558,Z2564,Z2564⟩,⟨Z3268,Z7726,Z3268,Z3268⟩⟩,⟨⟨(R u91 Z967 91),Z4976,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1817,(R Z5710 u36 36),Z1817,Z1817⟩,⟨(R Z2777 u38 38),Z6778,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3390⟩⟩,⟨⟨⟨Z176,Z3824,Z176,Z176⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5127,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2227 44),Z5870,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2941 121),Z7158,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z560,Z4288,Z560,Z560⟩,⟨Z1503,(R Z5273 u36 36),Z1503,Z1503⟩,⟨Z2414,(R Z6280 u116 116),Z2414,Z2414⟩,⟨Z3175,Z7522,Z3175,Z3175⟩⟩,⟨⟨(R u16 Z789 16),Z4608,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1603,(R Z5466 u36 36),Z1603,Z1603⟩,⟨Z2594,Z6592,Z2594,Z2594⟩,⟨Z3284,Z7757,Z3284,Z3284⟩⟩,⟨⟨Z1029,Z5033,Z1029,Z1029⟩,⟨(R u101 Z1901 101),Z5739,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2804 u102 102),Z6837,(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3637,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 (R u6 Z1107 6) 24),Z5065,(R u24 (R u6 Z1107 6) 24),(R u24 (R u6 Z1107 6) 24)⟩,⟨(R u104 Z2043 104),(R Z5773 u36 36),(R u104 Z2043 104),(R u104 Z2043 104)⟩,⟨Z2837,(R Z6874 u116 116),Z2837,Z2837⟩⟩,⟨⟨(R u72 Z332 72),Z3876,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u91 Z1382 91),(R Z5155 u36 36),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2310 101),Z6005,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2977 121),(R Z7316 u116 116),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z668 u69 69),Z4380,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1528,Z5369,Z1528,Z1528⟩,⟨(R u16 Z2445 16),(R Z6386 u116 116),(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3205,Z7560,Z3205,Z3205⟩⟩,⟨⟨Z901,Z4700,Z901,Z901⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5510,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2660,(R Z6692 u116 116),Z2660,Z2660⟩,⟨Z3309,Z7790,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3729,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u24 Z1158 24),Z5086,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2112,Z5799,Z2112,Z2112⟩,⟨Z2861,Z7066,Z2861,Z2861⟩⟩,⟨⟨(R u74 Z491 74),Z4108,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u27 Z1399 27),Z5181,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2355 u38 38),Z6114,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u44 Z3066 44),Z7360,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z707,(R Z4476 u36 36),Z707,Z707⟩,⟨Z1544,Z5398,Z1544,Z1544⟩,⟨Z2537,Z6532,Z2537,Z2537⟩,⟨Z3251,(R Z7701 u116 116),Z3251,Z3251⟩⟩,⟨⟨Z927,Z4934,Z927,Z927⟩,⟨(R Z1786 u36 36),Z5587,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u101 Z2738 101),Z6745,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3359,Z7842,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3783,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1212 24),Z5106,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u44 Z2179 44),Z5847,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u57 Z2929 57),Z7131,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u27 Z518 27),Z4212,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1469 u21 21),Z5214,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2382,Z6158,Z2382,Z2382⟩,⟨(R u121 Z3142 121),Z7391,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z770,(R Z4560 u36 36),Z770,Z770⟩,⟨(R u27 Z1571 27),Z5431,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2574,Z6564,Z2574,Z2574⟩,⟨Z3272,Z7730,Z3272,Z3272⟩⟩,⟨⟨(R u91 Z977 91),Z5009,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u104 Z1857 104),(R Z5715 u36 36),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2781,Z6800,Z2781,Z2781⟩,Z3446⟩⟩,⟨⟨⟨Z182,Z3833,Z182,Z182⟩,⟨Z1329,Z5134,Z1329,Z1329⟩,⟨(R u44 Z2235 44),Z5960,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2945 121),Z7162,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u74 Z593 74),Z4300,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1507,Z5292,Z1507,Z1507⟩,⟨Z2420,Z6284,Z2420,Z2420⟩,⟨Z3186,Z7528,Z3186,Z3186⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4632,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u24 Z1621 24),Z5474,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2632,Z6600,Z2632,Z2632⟩,⟨Z3290,Z7761,Z3290,Z3290⟩⟩,⟨⟨(R (R Z1040 u88 88) u116 116),Z5041,(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R u37 Z1970 37),Z5749,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2810,Z6843,Z2810,Z2810⟩,Z3568⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37925 ok37925)
