import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s35462 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391845) (lf 1044949469739221060) (lf 57349)) (node (lf 1044936279962468488) (lf 783720904437121064) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 134154714497172) (lf 936847138716516372) (lf 134154714497172) (lf 134154714497172)) (node (lf 9224480056518695862450) (lf 9395798028) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 9740061028098481635332) (lf 92368305192990) (lf 8781695128555888640080) (lf 9740061028098481635332)) (node (lf 466967) (lf 116559775957056) (lf 466967) (lf 466967)) (node (lf 139652943757518) (lf 1071965570347876403) (lf 139652943757518) (lf 139652943757518)) (node (lf 70926889492541) (lf 8191093037137563779086) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 2080579607) (lf 131954482987054) (lf 2080579607) (lf 2080579607)) (node (lf 4362592315) (lf 131953878368314) (lf 4362592315) (lf 4362592315)) (node (lf 1908841) (lf 639585918440816648) (lf 1908841) (lf 1908841)) (node (lf 141304291885304) (lf 9932668948) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 55528088969251) (lf 1135023667417153620) (lf 55528088969251) (lf 55528088969251)) (node (lf 1695883) (lf 806229004821676040) (lf 1695883) (lf 1695883)) (node (lf 139104127590573) (lf 127552476479496) (lf 139104127590573) (lf 139104127590573)) (node (lf 3375413) (lf 846766894463025188) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1138823) (lf 3211631) (lf 1071978764487606340) (lf 1138823)) (node (lf 129754989961356) (lf 6862999535715749363752) (lf 129754989961356) (lf 129754989961356)) (node (lf 1108007568553853078) (lf 11006828580) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980549861) (lf 8117504218126684389388) (lf 16980549861) (lf 16980549861))) (node (node (lf 17985282052) (lf 878297596123529256) (lf 140753058660456) (lf 17985282052)) (node (lf 2023591) (lf 125355869110368) (lf 2023591) (lf 2023591)) (node (lf 8634112179769926238370) (lf 1062963873282097232) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141304224522429) (lf 1044913185855406094) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1261038683667202056) (lf 1116999922052169780) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 8657575997) (lf 138546787385408) (lf 8657575997) (lf 8657575997)) (node (lf 132506789388489) (lf 8707529810309797806088) (lf 132506789388489) (lf 132506789388489)) (node (lf 3211529) (lf 9445669795834234535956) (lf 3211529) (lf 3211529))) (node (node (lf 125906229469349) (lf 139651063988320) (lf 125906229469349) (lf 125906229469349)) (node (lf 7449747535) (lf 1071955126732570632) (lf 7449747535) (lf 7449747535)) (node (lf 140203907735787) (lf 5460875833932270125068) (lf 140203907735787) (lf 140203907735787)) (node (lf 3178813) (lf 8707755005684329529380) (lf 3178813) (lf 3178813)))) (node (node (node (lf 1409392645) (lf 3473785) (lf 130855172161606) (lf 1409392645)) (node (lf 1071961176664227982) (lf 1026913080728879144) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16846151899) (lf 990895284127760444) (lf 16846151899) (lf 16846151899)) (node (lf 13872528070710259515496) (lf 8560289126291302236172) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14026924169) (lf 95669055479854) (lf 14026924169) (lf 14026924169)) (node (lf 1531963) (lf 1080966176827719726) (lf 1531963) (lf 1531963)) (node (lf 128108474425509) (lf 15838666860) (lf 128108474425509) (lf 128108474425509)) (node (lf 141304358985951) (lf 8707800029585975410702) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 1810587) (lf 116561319460928) (lf 1810587) (lf 1810587)) (node (lf 127008023060679) (lf 131956697792612) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315742819) (lf 8781388844198808289288) (lf 7315742819) (lf 7315742819)) (node (lf 3375385) (lf 8707601877799440515098) (lf 3375385) (lf 3375385))) (node (node (lf 3154436131) (lf 139654083993726) (lf 3154436131) (lf 3154436131)) (node (lf 14966972559) (lf 9396215820) (lf 14966972559) (lf 14966972559)) (node (lf 141303419363565) (lf 81373255860236) (lf 141303419363565) (lf 141303419363565)) (node (lf 3162439) (lf 8191345250811324891172) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1543626759) (lf 92368305192984) (lf 120960238452816) (lf 1543626759)) (node (lf 1482805) (lf 1135002775152721966) (lf 1482805) (lf 1482805)) (node (lf 16980353237) (lf 135804584968260) (lf 16980353237) (lf 16980353237)) (node (lf 8389615675) (lf 6936669404126758780942) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161240211) (lf 16107536451) (lf 14161240211) (lf 14161240211)) (node (lf 68723839311931) (lf 131953475452980) (lf 68723839311931) (lf 68723839311931)) (node (lf 108203214782563847118798918) (lf 1153051258992459884) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 70927023808609) (lf 9445777878926756741134) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 17044242358287) (lf 125357748936804) (lf 17044242358287) (lf 17044242358287)) (node (lf 127556839325832) (lf 138554572243040) (lf 127556839325832) (lf 127556839325832)) (node (lf 200118431989860) (lf 108860778528776) (lf 200118431989860) (lf 200118431989860)) (node (lf 3227941) (lf 114359544709146) (lf 3227941) (lf 3227941))) (node (node (lf 2751766537) (lf 139651399532568) (lf 2751766537) (lf 2751766537)) (node (lf 14698602707) (lf 98415820701710) (lf 14698602707) (lf 14698602707)) (node (lf 679987) (lf 7674584201973245181964) (lf 679987) (lf 679987)) (node (lf 3359063) (lf 122058407919676) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 155655) (lf 3408231) (lf 14764703812) (lf 155655)) (node (lf 163831125229602) (lf 94569275064360) (lf 163831125229602) (lf 163831125229602)) (node (lf 52232641470535) (lf 1044933529773604884) (lf 52232641470535) (lf 52232641470535)) (node (lf 8121131093) (lf 1062926485121695756) (lf 8121131093) (lf 8121131093))) (node (node (lf 1188972293469052932) (lf 13423370270) (lf 9445804936808404729936) (lf 1188972293469052932)) (node (lf 1515699) (lf 138550008840256) (lf 1515699) (lf 1515699)) (node (lf 70925010329681) (lf 1153057307581481030) (lf 70925010329681) (lf 70925010329681)) (node (lf 114852675792889672658419772) (lf 9445471634152094990350) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 5838659603) (lf 1144009972192886830) (lf 5838659603) (lf 5838659603)) (node (lf 4228341807) (lf 125357748158528) (lf 4228341807) (lf 4228341807)) (node (lf 66527500738601) (lf 8117206978352254140424) (lf 66527500738601) (lf 66527500738601)) (node (lf 3162371) (lf 1153002877057794068) (lf 3162371) (lf 3162371))) (node (node (lf 10773348921001831055364) (lf 1135024766928781398) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1794187) (lf 135798813392904) (lf 1794187) (lf 1794187)) (node (lf 9298240007368016167084) (lf 8191345235418162102280) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3506485) (lf 891802890871013412) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1204363) (lf 3482023) (lf 1153052355081388100) (lf 1204363)) (node (lf 909359) (lf 837761893963087912) (lf 909359) (lf 909359)) (node (lf 8255152219) (lf 999889285216452644) (lf 8255152219) (lf 8255152219)) (node (lf 16443547829) (lf 8781587004781436207116) (lf 16443547829) (lf 16443547829))) (node (node (lf 1171471) (lf 107213658521640) (lf 8560289170271767347292) (lf 1171471)) (node (lf 3825639449) (lf 138550008840288) (lf 3825639449) (lf 3825639449)) (node (lf 55531981545509) (lf 1153035865829670992) (lf 55531981545509) (lf 55531981545509)) (node (lf 139104127525053) (lf 7674737325460087685134) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1270064574955216914) (lf 107214866481210) (lf 1270064574955216914) (lf 1270064574955216914)) (node (lf 581699) (lf 138554572243008) (lf 581699) (lf 581699)) (node (lf 128108474212521) (lf 6936669400828223897608) (lf 128108474212521) (lf 128108474212521)) (node (lf 3195149) (lf 129752305074196) (lf 3195149) (lf 3195149))) (node (node (lf 125905692565637) (lf 1117018065000661092) (lf 125905692565637) (lf 125905692565637)) (node (lf 5302181903) (lf 806229005090111500) (lf 5302181903) (lf 5302181903)) (node (lf 140203907735727) (lf 639588117464072204) (lf 140203907735727) (lf 140203907735727)) (node (lf 3375425) (lf 8117504231320823922724) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630683653) (lf 3219847) (lf 8707854103567829532742) (lf 4630683653)) (node (lf 20401471528) (lf 1134999473396383784) (lf 20401471528) (lf 20401471528)) (node (lf 9224371956933029675162) (lf 108856349327411) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 13872528070710259417144) (lf 8781695091172493295628) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1712269) (lf 102266125246522) (lf 1712269) (lf 1712269)) (node (lf 8254906427) (lf 1035937877135769646) (lf 8254906427) (lf 8254906427)) (node (lf 134705812644005) (lf 15972884590) (lf 134705812644005) (lf 134705812644005)) (node (lf 141304358756543) (lf 122055320911886) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 14832607387) (lf 126456924258368) (lf 14832607387) (lf 14832607387)) (node (lf 8486466157489772093634) (lf 1117019164847833190) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8255299691) (lf 103363220307976) (lf 8255299691) (lf 8255299691)) (node (lf 3522841) (lf 936833390257668122) (lf 3522841) (lf 3522841))) (node (node (lf 11342766215) (lf 1144050654123114616) (lf 11342766215) (lf 11342766215)) (node (lf 184724396580942) (lf 999876091076919308) (lf 184724396580942) (lf 184724396580942)) (node (lf 141303419363537) (lf 9445399575458545303564) (lf 141303419363537) (lf 141303419363537)) (node (lf 3195211) (lf 891816085010546748) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9597689991) (lf 95666840125464) (lf 130855843250256) (lf 9597689991)) (node (lf 93091568007182266614972436) (lf 109963243782196) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 69825498701911) (lf 135805658841156) (lf 69825498701911) (lf 69825498701911)) (node (lf 16980599019) (lf 84671925010446) (lf 16980599019) (lf 16980599019))) (node (node (lf 46730922074131) (lf 138550008963196) (lf 46730922074131) (lf 46730922074131)) (node (lf 1423205656265465914) (lf 131954818580532) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 128108608643271) (lf 6936606350433440595976) (lf 128108608643271) (lf 128108608643271)) (node (lf 70926889590849) (lf 8707556838504631844884) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 52228882882575) (lf 136352864755832) (lf 52228882882575) (lf 52228882882575)) (node (lf 745551) (lf 1144052852273938528) (lf 745551) (lf 745551)) (node (lf 139104396091627) (lf 8707754990291166740488) (lf 139104396091627) (lf 139104396091627)) (node (lf 3457321) (lf 8781587012478017601562) (lf 3457321) (lf 3457321))) (node (node (lf 7046766601) (lf 11543248926) (lf 7046766601) (lf 7046766601)) (node (lf 1744981) (lf 936847138313863182) (lf 1744981) (lf 1744981)) (node (lf 2007267) (lf 8560027917512914272268) (lf 2007267) (lf 2007267)) (node (lf 3195229) (lf 140750105870396) (lf 3195229) (lf 3195229))))) (node (node (node (node (lf 548883) (lf 3309929) (lf 15972810820) (lf 548883)) (node (lf 1342130966965370914) (lf 6862972514117985091624) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 12618104419007622332438) (lf 10335182874) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8389566517) (lf 108861046964236) (lf 8389566517) (lf 8389566517))) (node (node (lf 900812293645844612) (lf 13087014942) (lf 130856648556636) (lf 900812293645844612)) (node (lf 2023609) (lf 125357748748388) (lf 2023609) (lf 2023609)) (node (lf 1585337444088922192) (lf 16577593424) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 139105067180253) (lf 8117414147233648443406) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 117657878806662) (lf 107214463828020) (lf 117657878806662) (lf 117657878806662)) (node (lf 8523341855) (lf 138551887888448) (lf 8523341855) (lf 8523341855)) (node (lf 128108608659625) (lf 9445372551661757775880) (lf 128108608659625) (lf 128108608659625)) (node (lf 3252619) (lf 8560181044298291658772) (lf 3252619) (lf 3252619))) (node (node (lf 99517145063587) (lf 16107266144) (lf 99517145063587) (lf 99517145063587)) (node (lf 15906513101) (lf 12013600776) (lf 15906513101) (lf 15906513101)) (node (lf 9298240007367613317292) (lf 9445723832432693313544) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3424567) (lf 999889283538518052) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597587) (lf 3473779) (lf 8560226107782356140102) (lf 1597587)) (node (lf 4228243471) (lf 92365419708456) (lf 4228243471) (lf 4228243471)) (node (lf 6376087579) (lf 1071946879254511652) (lf 6376087579) (lf 6376087579)) (node (lf 1040503) (lf 127552744914956) (lf 1040503) (lf 1040503))) (node (node (lf 1216014783430647814) (lf 107213658783784) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 8120705081) (lf 136355549380728) (lf 8120705081) (lf 8120705081)) (node (lf 57731139018789) (lf 14764925020) (lf 57731139018789) (lf 57731139018789)) (node (lf 9445872513899808129212) (lf 8560181040999756775438) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12550627475) (lf 131953878720570) (lf 12550627475) (lf 12550627475)) (node (lf 55531042021381) (lf 131955624050772) (lf 55531042021381) (lf 55531042021381)) (node (lf 136904835670185) (lf 8191047997842755108872) (lf 136904835670185) (lf 136904835670185)) (node (lf 3326221) (lf 8707854076080038838292) (lf 3326221) (lf 3326221))) (node (node (lf 8412490009117514285188) (lf 131956831969382) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14027448519) (lf 98415686483980) (lf 14027448519) (lf 14027448519)) (node (lf 140203773255855) (lf 8117206980551277395980) (lf 140203773255855) (lf 140203773255855)) (node (lf 3522881) (lf 8781587017975575740452) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11074084997) (lf 3359103) (lf 8707863110767084290118) (lf 11074084997)) (node (lf 434227) (lf 1117024660258488360) (lf 434227) (lf 434227)) (node (lf 68725987057749) (lf 135803645329476) (lf 68725987057749) (lf 68725987057749)) (node (lf 1153058410315284712) (lf 6051198666989325418510) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1812111379) (lf 13423181963) (lf 1812111379) (lf 1812111379)) (node (lf 138001528610971) (lf 131953073061934) (lf 138001528610971) (lf 138001528610971)) (node (lf 1062977070778040484) (lf 1044956071842349148) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 9445881521099734106302) (lf 140747018862606) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1548429) (lf 136352529055808) (lf 1548429) (lf 1548429)) (node (lf 8486466157489704943750) (lf 139654084493438) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040960235) (lf 936823494653018120) (lf 16040960235) (lf 16040960235)) (node (lf 3277083) (lf 1071941381092048922) (lf 3277083) (lf 3277083))) (node (node (lf 11745419399) (lf 92365419511832) (lf 11745419399) (lf 11745419399)) (node (lf 22549364817) (lf 1112516660705427468) (lf 22549364817) (lf 22549364817)) (node (lf 141303419314385) (lf 84671790792716) (lf 141303419314385) (lf 141303419314385)) (node (lf 3178833) (lf 1071960072789721148) (lf 3178833) (lf 3178833)))) (node (node (node (lf 10134610055) (lf 13423370264) (lf 8707854109065387671632) (lf 10134610055)) (node (lf 103915996881045) (lf 1135006073687605300) (lf 103915996881045) (lf 103915996881045)) (node (lf 69825364451359) (lf 1112503470458011718) (lf 69825364451359) (lf 69825364451359)) (node (lf 17114816731) (lf 8781343811501069385742) (lf 17114816731) (lf 17114816731))) (node (node (lf 10182981059645083369476) (lf 810743599766863918) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12685107381) (lf 131953475715124) (lf 12685107381) (lf 12685107381)) (node (lf 131407143526599) (lf 76974940848136) (lf 131407143526599) (lf 131407143526599)) (node (lf 14167680482238421270592) (lf 7674584206371291693076) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 1335331) (lf 139651399639166) (lf 1335331) (lf 1335331)) (node (lf 1695949) (lf 1135043461646352504) (lf 1695949) (lf 1695949)) (node (lf 139104127639725) (lf 8117504215927661133832) (lf 139104127639725) (lf 139104127639725)) (node (lf 3309867) (lf 127553684439066) (lf 3309867) (lf 3309867))) (node (node (lf 128104447402121) (lf 109963242799134) (lf 128104447402121) (lf 128104447402121)) (node (lf 51132995510293) (lf 1044933529370951694) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023635) (lf 846753700323491852) (lf 2023635) (lf 2023635)) (node (lf 3318163) (lf 999907975236206660) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138821) (lf 3260781) (lf 1062970465587003460) (lf 1138821)) (node (lf 130304812884109) (lf 8486285992607378423848) (lf 130304812884109) (lf 130304812884109)) (node (lf 122609976533143) (lf 891811143516471332) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980582645) (lf 8707754992490189996044) (lf 16980582645) (lf 16980582645))) (node (node (lf 1155085) (lf 139651063988254) (lf 130856782774366) (lf 1155085)) (node (lf 1564839) (lf 138551888281724) (lf 1564839) (lf 1564839)) (node (lf 6778806307) (lf 999913478498795600) (lf 6778806307) (lf 6778806307)) (node (lf 141304224719069) (lf 936826793187901454) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1261021641035644936) (lf 107214464090164) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 139650796044462) (lf 125351037239360) (lf 139650796044462) (lf 139650796044462)) (node (lf 136904835915977) (lf 7674512142180183867400) (lf 136904835915977) (lf 136904835915977)) (node (lf 3514795) (lf 114359142055956) (lf 3514795) (lf 3514795))) (node (node (lf 125906229436579) (lf 136352529055840) (lf 125906229436579) (lf 125906229436579)) (node (lf 1062970472298815628) (lf 999897532694511624) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 13503584176538450182190) (lf 9445732839631948070920) (lf 13503584176538450182190) (lf 13503584176538450182190)) (node (lf 3359035) (lf 7674737337554715590692) (lf 3359035) (lf 3359035)))) (node (node (node (lf 872488965) (lf 3375481) (lf 120959567364166) (lf 872488965)) (node (lf 104465350049934) (lf 1035937876733116456) (lf 104465350049934) (lf 104465350049934)) (node (lf 14832853203) (lf 12616958003) (lf 14832853203) (lf 14832853203)) (node (lf 2089207) (lf 8191345237617185357836) (lf 2089207) (lf 2089207))) (node (node (lf 9597722761) (lf 1116999921246863400) (lf 9597722761) (lf 9597722761)) (node (lf 12416622761) (lf 1144050656337707128) (lf 12416622761) (lf 12416622761)) (node (lf 107598678076773038304280644) (lf 15570722920) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 70927023726687) (lf 114358739402766) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 981886983751221386) (lf 1135014320964337722) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1630279) (lf 136352864600160) (lf 1630279) (lf 1630279)) (node (lf 9150634525732254580904) (lf 7674584199774221926408) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3293455) (lf 9445777882225291624468) (lf 3293455) (lf 3293455))) (node (node (lf 1368103) (lf 136355549110392) (lf 1368103) (lf 1368103)) (node (lf 14966972615) (lf 1112497969007476748) (lf 14966972615) (lf 14966972615)) (node (lf 9372026984762365821102) (lf 8781289767206029213708) (lf 9372026984762365821102) (lf 9372026984762365821102)) (node (lf 3227973) (lf 127554355527716) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1006706695) (lf 3539327) (lf 9445777909713082318918) (lf 1006706695)) (node (lf 1482931) (lf 95669055127598) (lf 1482931) (lf 1482931)) (node (lf 1567320846287716436) (lf 2023492) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 1153058410315186360) (lf 7674512145478718750734) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10403094675) (lf 13087637600) (lf 10403094675) (lf 10403094675)) (node (lf 1126003273486450842) (lf 1135039059170656302) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1892455) (lf 1071984266676387944) (lf 1892455) (lf 1892455)) (node (lf 2105473) (lf 9445723835731228196878) (lf 2105473) (lf 2105473))) (node (node (lf 14832279693) (lf 139651063988288) (lf 14832279693) (lf 14832279693)) (node (lf 128107132035209) (lf 9150621006130030886998) (lf 128107132035209) (lf 128107132035209)) (node (lf 16846282987) (lf 1044909887320522760) (lf 16846282987) (lf 16846282987)) (node (lf 3440927) (lf 8560181047596826542106) (lf 3440927) (lf 3440927))) (node (node (lf 1384489) (lf 13422297112) (lf 1384489) (lf 1384489)) (node (lf 5839167571) (lf 806225706689396750) (lf 5839167571) (lf 5839167571)) (node (lf 1153054011731804368) (lf 9445426597056309575692) (lf 1153054011731804368) (lf 1153054011731804368)) (node (lf 3293521) (lf 8560181066288524214332) (lf 3293521) (lf 3293521)))) (node (node (node (lf 13356032135) (lf 16107266072) (lf 8707863116264642429008) (lf 13356032135)) (node (lf 6936804533563976614036) (lf 102266124894266) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1144036915530088654) (lf 999907980940656710) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 9372081034554964132026) (lf 7305649321597894688782) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 14295670933) (lf 109962840858670) (lf 14295670933) (lf 14295670933)) (node (lf 139100905971885) (lf 102261024358458) (lf 139100905971885) (lf 139100905971885)) (node (lf 9076870068535266394278) (lf 9445363544462503018504) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 141304358969585) (lf 7305757411287486660628) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 11208532131) (lf 116561319559252) (lf 11208532131) (lf 11208532131)) (node (lf 1679499) (lf 806221308240166920) (lf 1679499) (lf 1679499)) (node (lf 139104396091597) (lf 8781587002582412951560) (lf 139104396091597) (lf 139104396091597)) (node (lf 3244337) (lf 8560280126788628873242) (lf 3244337) (lf 3244337))) (node (node (lf 128105521160329) (lf 6442975262) (lf 128105521160329) (lf 128105521160329)) (node (lf 12544308438262509879316) (lf 1153019920428040206) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2056371) (lf 8560136003903971360780) (lf 2056371) (lf 2056371)) (node (lf 3490145) (lf 1153030364848504900) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 155653) (lf 3457381) (lf 1062963868517138500) (lf 155653)) (node (lf 1044936279962452104) (lf 810742502201393192) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1098999269653364884) (lf 9932529684) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2007157) (lf 990868890010025996) (lf 2007157) (lf 2007157))) (node (node (lf 1188963496369373188) (lf 11543863326) (lf 9445777915210640457808) (lf 1188963496369373188)) (node (lf 516135) (lf 11543511104) (lf 516135) (lf 516135)) (node (lf 1144036915530088654) (lf 1071965574978715718) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 70926889361469) (lf 8560027918612425900046) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 1677910023) (lf 1116999921649516590) (lf 1677910023) (lf 1677910023)) (node (lf 4362592303) (lf 1135009369001033786) (lf 4362592303) (lf 4362592303)) (node (lf 66527500755045) (lf 7305550239107557474312) (lf 66527500755045) (lf 66527500755045)) (node (lf 141304291885296) (lf 990873288056537108) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 55528894308389) (lf 117660831187030) (lf 55528894308389) (lf 55528894308389)) (node (lf 1794243) (lf 806234502379896840) (lf 1794243) (lf 1794243)) (node (lf 130307497500845) (lf 129751499767816) (lf 130307497500845) (lf 130307497500845)) (node (lf 3391797) (lf 7305757420083579682852) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1204359) (lf 3285391) (lf 1153043558988234820) (lf 1204359)) (node (lf 1062952877763625100) (lf 810740296198815784) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1794139) (lf 990882084149420068) (lf 1794139) (lf 1794139)) (node (lf 16980549845) (lf 8191291194421656813580) (lf 16980549845) (lf 16980549845))) (node (node (lf 1155205) (lf 878300894658461736) (lf 130857722298476) (lf 1155205)) (node (lf 9076653869361316282518) (lf 126455380754528) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1876069) (lf 1062963869255565392) (lf 1876069) (lf 1876069)) (node (lf 139104664527069) (lf 1062927584633323534) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1269787) (lf 1135014320561684532) (lf 1269787) (lf 1269787)) (node (lf 11806492703664705601592) (lf 139646433230912) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 132506789388457) (lf 8781316786604770230280) (lf 132506789388457) (lf 132506789388457)) (node (lf 3227913) (lf 120956211920916) (lf 3227913) (lf 3227913))) (node (node (lf 125905424130181) (lf 1035953271707844708) (lf 125905424130181) (lf 125905424130181)) (node (lf 5436465167) (lf 1153019920025387016) (lf 5436465167) (lf 5436465167)) (node (lf 140203907735783) (lf 5682236762817187397644) (lf 140203907735783) (lf 140203907735783)) (node (lf 3277117) (lf 8781541981979301953572) (lf 3277117) (lf 3277117)))) (node (node (node (lf 2483134469) (lf 3506553) (lf 140750776959046) (lf 2483134469)) (node (lf 4362461225) (lf 1035920280117837864) (lf 4362461225) (lf 4362461225)) (node (lf 14967070875) (lf 1112510066856788028) (lf 14967070875) (lf 14967070875)) (node (lf 113643749955258445950943288) (lf 8781650055176219508748) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1712271) (lf 107214062059566) (lf 1712271) (lf 1712271)) (node (lf 67624193466427) (lf 131953072799790) (lf 67624193466427) (lf 67624193466427)) (node (lf 130307497681061) (lf 16577822828) (lf 130307497681061) (lf 130307497681061)) (node (lf 141304358985919) (lf 8781587005880947834894) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 14832328853) (lf 9328918592) (lf 14832328853) (lf 14832328853)) (node (lf 118210990497927) (lf 1117018065336205412) (lf 118210990497927) (lf 118210990497927)) (node (lf 8255283307) (lf 9445471630853560107016) (lf 8255283307) (lf 8255283307)) (node (lf 3408153) (lf 7305757414586021543962) (lf 3408153) (lf 3408153))) (node (node (lf 6912598055) (lf 139654084452478) (lf 6912598055) (lf 6912598055)) (node (lf 16040714383) (lf 990868890009886732) (lf 16040714383) (lf 16040714383)) (node (lf 132507192107217) (lf 8559955859918876213260) (lf 132507192107217) (lf 132507192107217)) (node (lf 3211591) (lf 8781650068370359042084) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2617368583) (lf 107213658325016) (lf 122059750096976) (lf 2617368583)) (node (lf 33538661720085) (lf 1144009974407479342) (lf 33538661720085) (lf 33538661720085)) (node (lf 1135028616763703500) (lf 127555362160708) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 8523833435) (lf 693632412504244238) (lf 8523833435) (lf 8523833435))) (node (node (lf 7748434236364146507923) (lf 16107724972) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 68723570860085) (lf 1135006070465888308) (lf 68723570860085) (lf 68723570860085)) (node (lf 108203214782563847118798886) (lf 1153052358504087662) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 70927023808577) (lf 9445795893325266255886) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 52228882915351) (lf 126457260564582) (lf 52228882915351) (lf 52228882915351)) (node (lf 1044949476249747592) (lf 139654083887200) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 200119438647402) (lf 8117459179931387346952) (lf 200119438647402) (lf 200119438647402)) (node (lf 3309861) (lf 8117504225823265783834) (lf 3309861) (lf 3309861))) (node (node (lf 7046766629) (lf 837761893560287262) (lf 7046766629) (lf 7046766629)) (node (lf 14430134419) (lf 78073312083982) (lf 14430134419) (lf 14430134419)) (node (lf 111830139851395718072385586) (lf 90169349013516) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3408215) (lf 127555966140476) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 286727) (lf 3457383) (lf 14898937924) (lf 286727)) (node (lf 163834346455074) (lf 1026915284315570216) (lf 163834346455074) (lf 163834346455074)) (node (lf 47834326425623) (lf 1071955127537877012) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121131061) (lf 1071933684510654476) (lf 8121131061) (lf 8121131061))) (node (node (lf 11342520455) (lf 116561319460894) (lf 122060555403356) (lf 11342520455)) (node (lf 1564857) (lf 139649520484416) (lf 1564857) (lf 1564857)) (node (lf 70925010313297) (lf 13959299123) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304224768237) (lf 846754799835119630) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 5838725143) (lf 1144021519413788718) (lf 5838725143) (lf 5838725143)) (node (lf 4228341791) (lf 126457259802688) (lf 4228341791) (lf 4228341791)) (node (lf 1621353597059760168) (lf 8559928836122088685576) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3187075) (lf 7674737328758622568468) (lf 3187075) (lf 3187075))) (node (node (lf 10773348927598900822020) (lf 1144031966183538774) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1925259) (lf 891811141637423112) (lf 1925259) (lf 1925259)) (node (lf 8855504637150434525356) (lf 8560280116893024223240) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3522869) (lf 936838887815807012) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1335435) (lf 3359091) (lf 114362497499206) (lf 1335435)) (node (lf 4228243471) (lf 900822191330246696) (lf 4228243471) (lf 4228243471)) (node (lf 6241869851) (lf 1044933530847346724) (lf 6241869851) (lf 6241869851)) (node (lf 16443416757) (lf 9445669791436188024844) (lf 16443416757) (lf 16443416757))) (node (node (lf 43433863667727) (lf 109964250382376) (lf 8781650099156684619868) (lf 43433863667727)) (node (lf 8120639541) (lf 139649520484448) (lf 8120639541) (lf 8120639541)) (node (lf 64328745951333) (lf 1153035862407045200) (lf 64328745951333) (lf 64328745951333)) (node (lf 9445872513900345131228) (lf 108861181181966) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1270064576834289691) (lf 109964250529850) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 1630403) (lf 139654083887168) (lf 1630403) (lf 1630403)) (node (lf 136905372803273) (lf 7674539163777948139528) (lf 136905372803273) (lf 136905372803273)) (node (lf 3244301) (lf 130851816718356) (lf 3244301) (lf 3244301))) (node (node (lf 125906229436549) (lf 1135032463510175844) (lf 125906229436549) (lf 125906229436549)) (node (lf 7449862223) (lf 806234502648332300) (lf 7449862223) (lf 7449862223)) (node (lf 140203773485231) (lf 7305550241306580729868) (lf 140203773485231) (lf 140203773485231)) (node (lf 3408193) (lf 8191291207615796346916) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630814725) (lf 3391869) (lf 8781641079862801956934) (lf 4630814725)) (node (lf 20401618990) (lf 1144006672785342504) (lf 20401618990) (lf 20401618990)) (node (lf 1810525) (lf 108863664209988) (lf 1810525) (lf 1810525)) (node (lf 141303956283625) (lf 9445777877827245113356) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1712265) (lf 107214867365946) (lf 1712265) (lf 1712265)) (node (lf 8254873627) (lf 131954818531374) (lf 8254873627) (lf 8254873627)) (node (lf 134706081079461) (lf 17180917811) (lf 134706081079461) (lf 134706081079461)) (node (lf 140204578824415) (lf 127552879132686) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1220749) (lf 16107266112) (lf 1220749) (lf 1220749)) (node (lf 7896134315035445444742) (lf 1144040762612105318) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 909419) (lf 8117414143935113560072) (lf 909419) (lf 909419)) (node (lf 3162395) (lf 10335322138) (lf 3162395) (lf 3162395))) (node (node (lf 15503532199) (lf 1144050657881211000) (lf 15503532199) (lf 15503532199)) (node (lf 184724396580942) (lf 1044912086343639052) (lf 184724396580942) (lf 184724396580942)) (node (lf 141303419347177) (lf 693631312992616460) (lf 141303419347177) (lf 141303419347177)) (node (lf 3260747) (lf 12617023548) (lf 3260747) (lf 3260747)))) (node (node (node (lf 10134560903) (lf 107214061027352) (lf 140751448047696) (lf 10134560903)) (node (lf 103916265447589) (lf 954862088592457780) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332690001951) (lf 936857579513495603) (lf 53332690001951) (lf 53332690001951)) (node (lf 16980599003) (lf 8117261024846317568014) (lf 16980599003) (lf 16980599003))) (node (node (lf 46732801155093) (lf 138551552737404) (lf 46732801155093) (lf 46732801155093)) (node (lf 1423205656064114740) (lf 1135017069340753972) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 131407277777095) (lf 630578719186059272) (lf 131407277777095) (lf 131407277777095)) (node (lf 70926889394241) (lf 6936714443421567451156) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 52231030431759) (lf 136352865214584) (lf 52231030431759) (lf 52231030431759)) (node (lf 876623) (lf 1080990369707769956) (lf 876623) (lf 876623)) (node (lf 132507057873069) (lf 8781541966586139164680) (lf 132507057873069) (lf 132507057873069)) (node (lf 3162411) (lf 9445669799132769419290) (lf 3162411) (lf 3162411))) (node (node (lf 89464347826474012186542088) (lf 11543511070) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 51132995625029) (lf 9529876494) (lf 51132995625029) (lf 51132995625029)) (node (lf 2007251) (lf 8707601870102859120652) (lf 2007251) (lf 2007251)) (node (lf 3277149) (lf 936857579513495620) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 548899) (lf 3178861) (lf 17180917828) (lf 548899)) (node (lf 103915460010125) (lf 783718698434543656) (lf 103915460010125) (lf 103915460010125)) (node (lf 122609976631495) (lf 10335739930) (lf 122609976631495) (lf 122609976631495)) (node (lf 7852564565) (lf 8117459182130410602508) (lf 7852564565) (lf 7852564565))) (node (node (lf 1155211) (lf 16107266078) (lf 140752253354076) (lf 1155211)) (node (lf 1564851) (lf 126457260376166) (lf 1564851) (lf 1564851)) (node (lf 1585337444088905808) (lf 990906273405468723) (lf 1585337444088905808) (lf 1585337444088905808)) (node (lf 139105067180221) (lf 8560136005003482988558) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 13745439023113) (lf 109964250480692) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819325103) (lf 139651399532608) (lf 12819325103) (lf 12819325103)) (node (lf 136905372803303) (lf 5682263782215928414216) (lf 136905372803303) (lf 136905372803303)) (node (lf 3293443) (lf 8707754996888236507156) (lf 3293443) (lf 3293443))) (node (node (lf 125905424130211) (lf 16106913859) (lf 125905424130211) (lf 125905424130211)) (node (lf 15906611405) (lf 990866690986631176) (lf 15906611405) (lf 15906611405)) (node (lf 1957999) (lf 8560289124092278980616) (lf 1957999) (lf 1957999)) (node (lf 3473719) (lf 1062939679261229092) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1597603) (lf 3506547) (lf 8707800060372300988486) (lf 1597603)) (node (lf 7449468943) (lf 131952670146600) (lf 7449468943) (lf 7449468943)) (node (lf 6107586587) (lf 103366106054716) (lf 6107586587) (lf 6107586587)) (node (lf 974951) (lf 129751768203276) (lf 974951) (lf 974951))) (node (node (lf 1216014783430770703) (lf 1026927928699289640) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 3825541145) (lf 138554572636284) (lf 3825541145) (lf 3825541145)) (node (lf 64328745918533) (lf 14898937907) (lf 64328745918533) (lf 64328745918533)) (node (lf 9335178535360133824700) (lf 8707754993589701623822) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14698111123) (lf 131954483085370) (lf 14698111123) (lf 14698111123)) (node (lf 1459212463387459588) (lf 1144030867007455316) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 9150666052579048063176) (lf 8559982879317617229832) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3162383) (lf 8781641052375011262484) (lf 3162383) (lf 3162383))) (node (node (lf 8412526037914533249156) (lf 1117019164512288870) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14966989007) (lf 76973800456204) (lf 14966989007) (lf 14966989007)) (node (lf 9372026984762366017742) (lf 8190993956846249820172) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 3547567) (lf 9445669804630327558180) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074117765) (lf 3383707) (lf 8781650087062056714310) (lf 11074117765)) (node (lf 483379) (lf 837765199745728558) (lf 483379) (lf 483379)) (node (lf 12839492374438441861204) (lf 557107) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9445854497302812360888) (lf 6936642382528994508814) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1812127763) (lf 13423370412) (lf 1812127763) (lf 1812127763)) (node (lf 855787295844221082) (lf 1116988373153349678) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1099005867797004452) (lf 1071977669606621276) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 9445881521099733975230) (lf 8191345238716696985614) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1810573) (lf 138547794247744) (lf 1810573) (lf 1810573)) (node (lf 128107132035271) (lf 1144050658216755320) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906726115) (lf 9127362568) (lf 15906726115) (lf 15906726115)) (node (lf 3293467) (lf 7674737332057157451802) (lf 3293467) (lf 3293467))) (node (node (lf 15503581351) (lf 11543511064) (lf 15503581351) (lf 15503581351)) (node (lf 14027448521) (lf 1062947927746248716) (lf 14027448521) (lf 14027448521)) (node (lf 1153054011731837160) (lf 8191048000041778364428) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3211601) (lf 1153024867290349628) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11208351879) (lf 9328918552) (lf 8781641085360360095824) (lf 11208351879)) (node (lf 134702859460773) (lf 1144013272942362676) (lf 134702859460773) (lf 134702859460773)) (node (lf 69825364418591) (lf 13289021510) (lf 69825364418591) (lf 69825364418591)) (node (lf 17114816699) (lf 9445426598155821203470) (lf 17114816699) (lf 17114816699))) (node (node (lf 12147925139) (lf 837765197531136046) (lf 12147925139) (lf 12147925139)) (node (lf 139100906021045) (lf 1135006070466150452) (lf 139100906021045) (lf 139100906021045)) (node (lf 131407143526567) (lf 8117197971152999383048) (lf 131407143526567) (lf 131407143526567)) (node (lf 14167680481138641207360) (lf 90169885884436) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 303139) (lf 139651399532611) (lf 303139) (lf 303139)) (node (lf 1679555) (lf 1144050660901109880) (lf 1679555) (lf 1679555)) (node (lf 139104396091621) (lf 8191291192222633558024) (lf 139104396091621) (lf 139104396091621)) (node (lf 3326251) (lf 129752707727386) (lf 3326251) (lf 3326251))) (node (node (lf 101716168319113) (lf 131953475354654) (lf 101716168319113) (lf 101716168319113)) (node (lf 64327135043605) (lf 1062947927880466446) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023603) (lf 7305757406889440149516) (lf 2023603) (lf 2023603)) (node (lf 3375457) (lf 1044943972181000260) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1204357) (lf 3309933) (lf 1071977664975962180) (lf 1204357)) (node (lf 103365704188044) (lf 9150368779262130241576) (lf 103365704188044) (lf 103365704188044)) (node (lf 1108007568553951430) (lf 1112497970618089508) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16712114405) (lf 8781541968785162420236) (lf 16712114405) (lf 16712114405))) (node (node (lf 17985282052) (lf 94569275416616) (lf 140752387571806) (lf 17985282052)) (node (lf 1564823) (lf 139651399909502) (lf 1564823) (lf 1564823)) (node (lf 7181492323) (lf 1112511167710609488) (lf 7181492323) (lf 7181492323)) (node (lf 141304224719037) (lf 9530015758) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1261038683667218452) (lf 1026927929504596020) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 4362592317) (lf 126450683084864) (lf 4362592317) (lf 4362592317)) (node (lf 136904835915945) (lf 81372987424776) (lf 136904835915945) (lf 136904835915945)) (node (lf 3547567) (lf 8191291198819703324692) (lf 3547567) (lf 3547567))) (node (node (lf 99517413531813) (lf 138547794247776) (lf 99517413531813) (lf 99517413531813)) (node (lf 1695823) (lf 1044933528968298504) (lf 1695823) (lf 1695823)) (node (lf 13503516619794991923246) (lf 9445777875628221857800) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3391803) (lf 108862657576996) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1409359877) (lf 3408249) (lf 122059079008326) (lf 1409359877)) (node (lf 130854635823270) (lf 131954818482216) (lf 130854635823270) (lf 130854635823270)) (node (lf 16846135515) (lf 12617932860) (lf 16846135515) (lf 16846135515)) (node (lf 2023655) (lf 8560280119092047478796) (lf 2023655) (lf 2023655))) (node (node (lf 1171597) (lf 1134999474403246120) (lf 1171597) (lf 1171597)) (node (lf 16711622837) (lf 1144052855360962684) (lf 16711622837) (lf 16711622837)) (node (lf 107598678076773038304280612) (lf 15570231400) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 115457138711704186634747966) (lf 8117504219226196017166) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1269909) (lf 1144021520219095098) (lf 1269909) (lf 1269909)) (node (lf 12027664488512300269574) (lf 138551887888480) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9150666052578913616040) (lf 90169080578056) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3326223) (lf 7305649328194964455450) (lf 3326223) (lf 3326223))) (node (node (lf 2751782947) (lf 136355549569144) (lf 2751782947) (lf 2751782947)) (node (lf 16040714439) (lf 936847138179645452) (lf 16040714439) (lf 16040714439)) (node (lf 9372026984762097385646) (lf 9445372553860781031436) (lf 9372026984762097385646) (lf 9372026984762097385646)) (node (lf 3260741) (lf 129753378816036) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1543577607) (lf 3277185) (lf 8781713137456840015942) (lf 1543577607)) (node (lf 1532083) (lf 1035923583350390830) (lf 1532083) (lf 1532083)) (node (lf 1567320846489067604) (lf 120958292295748) (lf 1567320846489067604) (lf 1567320846489067604)) (node (lf 2056315) (lf 81373390077966) (lf 2056315) (lf 2056315))) (node (node (lf 14161191059) (lf 125357413204068) (lf 14161191059) (lf 14161191059)) (node (lf 1126004372998078618) (lf 837768491032854580) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 61029942616135) (lf 1153049059969204328) (lf 61029942616135) (lf 61029942616135)) (node (lf 70927023841401) (lf 8707863079980758712334) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 14832607381) (lf 116561655914580) (lf 14832607381) (lf 14832607381)) (node (lf 127557309112518) (lf 131956696973408) (lf 127557309112518) (lf 127557309112518)) (node (lf 1126030764565946594) (lf 1071931485487398920) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3490079) (lf 8707755000186771390490) (lf 3490079) (lf 3490079))) (node (node (lf 2751782949) (lf 6442975256) (lf 2751782949) (lf 2751782949)) (node (lf 6107603027) (lf 806234502782550030) (lf 6107603027) (lf 6107603027)) (node (lf 1153054011597586640) (lf 6936714439023520940044) (lf 1153054011597586640) (lf 1153054011597586640)) (node (lf 3342673) (lf 8781541995173441486908) (lf 3342673) (lf 3342673)))) (node (node (node (lf 7305658333200028598407) (lf 16107724824) (lf 8781650092559614853200) (lf 7305658333200028598407)) (node (lf 9002857885867424759972) (lf 131953878990906) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122610177982670) (lf 1112511167039520838) (lf 122610177982670) (lf 122610177982670)) (node (lf 2072701) (lf 7674584203072756809742) (lf 2072701) (lf 2072701))) (node (node (lf 117110136283269) (lf 954870335063883822) (lf 117110136283269) (lf 117110136283269)) (node (lf 16980091061) (lf 131953878106170) (lf 16980091061) (lf 16980091061)) (node (lf 9076843046387410583718) (lf 5460875831733246869512) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 141304224751857) (lf 103364025614356) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 15235063971) (lf 1026937276360065108) (lf 15235063971) (lf 15235063971)) (node (lf 1695939) (lf 806222407751811080) (lf 1695939) (lf 1695939)) (node (lf 139104396091565) (lf 9445669789237164769288) (lf 139104396091565) (lf 139104396091565)) (node (lf 3260721) (lf 8781641055673546145818) (lf 3260721) (lf 3260721))) (node (node (lf 828755251310133384) (lf 16106651678) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 12544308438262509764628) (lf 98416223354900) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1859795) (lf 8781496932788888633356) (lf 1859795) (lf 1859795)) (node (lf 3514795) (lf 13959299140) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 286725) (lf 3539301) (lf 1071971067906097220) (lf 286725)) (node (lf 3959808035) (lf 837764099965665320) (lf 3959808035) (lf 3959808035)) (node (lf 134155184283796) (lf 12013699092) (lf 134155184283796) (lf 134155184283796)) (node (lf 8389599349) (lf 999876089398984716) (lf 8389599349) (lf 8389599349))) (node (node (lf 1188972292462395396) (lf 95666840125470) (lf 8781713142954398154832) (lf 1188972292462395396)) (node (lf 516119) (lf 16107536448) (lf 516119) (lf 516119)) (node (lf 53332690051153) (lf 1071965570952183878) (lf 53332690051153) (lf 53332690051153)) (node (lf 68727329366077) (lf 8707601871202370748430) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 5838675991) (lf 1135002772938129454) (lf 5838675991) (lf 5838675991)) (node (lf 4362592287) (lf 1135039059975962682) (lf 4362592287) (lf 4362592287)) (node (lf 57731273498665) (lf 7674485120582419595272) (lf 57731273498665) (lf 57731273498665)) (node (lf 141304291852528) (lf 1044916484390289428) (lf 141304291852528) (lf 141304291852528))) (node (node (lf 55528088969221) (lf 1026938375871692886) (lf 55528088969221) (lf 55528088969221)) (node (lf 1925315) (lf 846775145363636232) (lf 1925315) (lf 1925315)) (node (lf 139104127393965) (lf 130851011411976) (lf 139104127393965) (lf 139104127393965)) (node (lf 3424565) (lf 103365099356196) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335431) (lf 3309935) (lf 1071984262045827140) (lf 1335431)) (node (lf 1433647) (lf 1080962877890134056) (lf 1433647) (lf 1433647)) (node (lf 6376104027) (lf 990890335318802468) (lf 6376104027) (lf 6376104027)) (node (lf 16980549813) (lf 8560226075896518934540) (lf 16980549813) (lf 16980549813))) (node (node (lf 11610988677) (lf 878304193193394216) (lf 140753327095916) (lf 11610988677)) (node (lf 1515577) (lf 16107536480) (lf 1515577) (lf 1515577)) (node (lf 59930162520133) (lf 1071971072536854608) (lf 59930162520133) (lf 59930162520133)) (node (lf 139104664527037) (lf 1071934784022282254) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 32437673615379) (lf 1144021519816441908) (lf 32437673615379) (lf 32437673615379)) (node (lf 1597507) (lf 131956696973376) (lf 1597507) (lf 1597507)) (node (lf 136904835899593) (lf 9445399573259522048008) (lf 136904835899593) (lf 136904835899593)) (node (lf 3326217) (lf 122055723565076) (lf 3326217) (lf 3326217))) (node (node (lf 99517413499013) (lf 131956697292900) (lf 99517413499013) (lf 99517413499013)) (node (lf 6375989319) (lf 806222408020246540) (lf 6375989319) (lf 6375989319)) (node (lf 132507192058031) (lf 6051171644292049518604) (lf 132507192058031) (lf 132507192058031)) (node (lf 3309885) (lf 9445624768634053771300) (lf 3309885) (lf 3309885)))) (node (node (node (lf 4630618117) (lf 3539321) (lf 8191345269503022563398) (lf 4630618117)) (node (lf 167130062766120) (lf 131952670408744) (lf 167130062766120) (lf 167130062766120)) (node (lf 14698569883) (lf 1044938479656304700) (lf 14698569883) (lf 14698569883)) (node (lf 13872528070710259515448) (lf 9445732841830971326476) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1155209) (lf 98967590363188) (lf 1155209) (lf 1155209)) (node (lf 4094124059) (lf 1116988373153087534) (lf 4094124059) (lf 4094124059)) (node (lf 134706081112293) (lf 15972810803) (lf 134706081112293) (lf 134706081112293)) (node (lf 141304358887647) (lf 9445669792535699652622) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 12684845197) (lf 13087014976) (lf 12684845197) (lf 12684845197)) (node (lf 127007083520135) (lf 1144039663100477540) (lf 127007083520135) (lf 127007083520135)) (node (lf 893035) (lf 846751501300236296) (lf 893035) (lf 893035)) (node (lf 3473689) (lf 103364428267546) (lf 3473689) (lf 3473689))) (node (node (lf 11342766243) (lf 1135043454868357240) (lf 11342766243) (lf 11342766243)) (node (lf 8781650092566125265038) (lf 990890333708189708) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 141303419363561) (lf 8707529812508821061644) (lf 141303419363561) (lf 141303419363561)) (node (lf 3227975) (lf 8781713118765142343716) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4764852231) (lf 11543863320) (lf 127557308317776) (lf 4764852231)) (node (lf 93091568025198314593337380) (lf 837768498280611892) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1826911) (lf 135805256138820) (lf 1826911) (lf 1826911)) (node (lf 8523833403) (lf 7305604285601620901902) (lf 8523833403) (lf 8523833403))) (node (node (lf 1220629) (lf 136350985707640) (lf 1220629) (lf 1220629)) (node (lf 68723839311925) (lf 954873084245606452) (lf 68723839311925) (lf 68723839311925)) (node (lf 108203214755541699262988326) (lf 5460866824533992112136) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 70927023611969) (lf 9445804900524521013262) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 34636696870927) (lf 16107765899) (lf 34636696870927) (lf 34636696870927)) (node (lf 127557309112456) (lf 1135043453861691488) (lf 127557309112456) (lf 127557309112456)) (node (lf 1639378441399517284) (lf 8191246156226359771144) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3326245) (lf 8191291202118238208026) (lf 3326245) (lf 3326245))) (node (node (lf 57727112224777) (lf 92365419511838) (lf 57727112224777) (lf 57727112224777)) (node (lf 14698569875) (lf 891811142040076302) (lf 14698569875) (lf 14698569875)) (node (lf 2023669) (lf 8117306059743079727116) (lf 2023669) (lf 2023669)) (node (lf 3473751) (lf 129754989428796) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 548871) (lf 3506535) (lf 15570108484) (lf 548871)) (node (lf 163834346553390) (lf 131952939434024) (lf 163834346553390) (lf 163834346553390)) (node (lf 52232641372183) (lf 846775146571595802) (lf 52232641372183) (lf 52232641372183)) (node (lf 8389566565) (lf 1152998479011282956) (lf 8389566565) (lf 8389566565))) (node (node (lf 13490004103) (lf 117660831105054) (lf 127558113624156) (lf 13490004103)) (node (lf 1515687) (lf 116561655726164) (lf 1515687) (lf 1515687)) (node (lf 1585320401457348688) (lf 13960110160) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304224768221) (lf 7305757407988951777294) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 14429642899) (lf 837768496066019380) (lf 14429642899) (lf 14429642899)) (node (lf 8523341883) (lf 16107765824) (lf 8523341883) (lf 8523341883)) (node (lf 132506789404901) (lf 8707502788712033533960) (lf 132506789404901) (lf 132506789404901)) (node (lf 3195139) (lf 108861583835156) (lf 3195139) (lf 3195139))) (node (node (lf 10773348927599102173188) (lf 125357412614240) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 8634058124478226382986) (lf 1112497968739041288) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 9298240007368015970476) (lf 8707854069482969071624) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3359031) (lf 11006410788) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597579) (lf 3391859) (lf 8117504250012521594950) (lf 1597579)) (node (lf 7449468943) (lf 837761896110571560) (lf 7449468943) (lf 7449468943)) (node (lf 6376087635) (lf 1062947929356861476) (lf 6376087635) (lf 6376087635)) (node (lf 9298276040562678857908) (lf 120955675049996) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1215997190170861574) (lf 954870334661230632) (lf 9445777921807710224476) (lf 1215997190170861574)) (node (lf 4362543145) (lf 131956697563236) (lf 4362543145) (lf 4362543145)) (node (lf 59930430971973) (lf 14764703795) (lf 59930430971973) (lf 59930430971973)) (node (lf 9445872513900345131196) (lf 8117459183229922230286) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1270064576834265106) (lf 102263910301754) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 1728707) (lf 1135043453861691456) (lf 1728707) (lf 1728707)) (node (lf 136905372803241) (lf 84671522357256) (lf 136905372803241) (lf 136905372803241)) (node (lf 3260685) (lf 140747421515796) (lf 3260685) (lf 3260685))) (node (node (lf 6641602578041397330052) (lf 1144039662764933220) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 6375989263) (lf 846775145632071692) (lf 6375989263) (lf 6375989263)) (node (lf 140203773452495) (lf 7674485122781442850828) (lf 140203773452495) (lf 140203773452495)) (node (lf 3440961) (lf 8560226089090658467876) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9463472261) (lf 3416479) (lf 9445723866517553774662) (lf 9463472261)) (node (lf 20401618984) (lf 1080989266169593896) (lf 20401618984) (lf 20401618984)) (node (lf 53332555817045) (lf 135802974158916) (lf 53332555817045) (lf 53332555817045)) (node (lf 136905641238713) (lf 9445804899425009385484) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 114358739894408) (lf 11543863360) (lf 114358739894408) (lf 114358739894408)) (node (lf 94905178124558541550665754) (lf 1117002670428586030) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1099008067021611234) (lf 17181335680) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 140203773386943) (lf 129751902421006) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1548437) (lf 16107724864) (lf 1548437) (lf 1548437)) (node (lf 8486430125394151096454) (lf 136355549610104) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 876643) (lf 8560136001704948105224) (lf 876643) (lf 876643)) (node (lf 3195163) (lf 990876586591420442) (lf 3195163) (lf 3195163))) (node (node (lf 11745419427) (lf 1144052853146370172) (lf 11745419427) (lf 11745419427)) (node (lf 22549241934) (lf 1044933529236733964) (lf 22549241934) (lf 22549241934)) (node (lf 132507057856721) (lf 7305604284502109274124) (lf 132507057856721) (lf 132507057856721)) (node (lf 3293515) (lf 990895278289092668) (lf 3293515) (lf 3293515)))) (node (node (node (lf 11208302727) (lf 107214866432024) (lf 8191345275000580702288) (lf 11208302727)) (node (lf 101716973625493) (lf 98967590010932) (lf 101716973625493) (lf 101716973625493)) (node (lf 69825498701855) (lf 936857586157355078) (lf 69825498701855) (lf 69825498701855)) (node (lf 16980598971) (lf 8559982882616152113166) (lf 16980598971) (lf 16980598971))) (node (node (lf 10182836929063844724740) (lf 139649520590974) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1423205656265465908) (lf 1144024268595511348) (lf 1423205656265465908) (lf 1423205656265465908)) (node (lf 131407277777063) (lf 7305541231908302716936) (lf 131407277777063) (lf 131407277777063)) (node (lf 70926620958785) (lf 738671707312914452) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 10551960982613777399830) (lf 138551888011388) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 876635) (lf 1117024664285020260) (lf 876635) (lf 876635)) (node (lf 139104127639781) (lf 9445624753240890982408) (lf 139104127639781) (lf 139104127639781)) (node (lf 3195179) (lf 120956614574106) (lf 3195179) (lf 3195179))) (node (node (lf 92919941079177) (lf 16107536414) (lf 92919941079177) (lf 92919941079177)) (node (lf 46734814781461) (lf 12013649934) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007219) (lf 8781388846397831544844) (lf 2007219) (lf 2007219)) (node (lf 3342685) (lf 13288128580) (lf 3342685) (lf 3342685))))) (node (node (node (node (lf 9518817198302440767492) (lf 3195245) (lf 999920069864292420) (lf 9518817198302440767492)) (node (lf 130304812884133) (lf 783718700582027304) (lf 130304812884133) (lf 130304812884133)) (node (lf 122609976631447) (lf 90164517298212) (lf 122609976631447) (lf 122609976631447)) (node (lf 7852564533) (lf 8191246158425383026700) (lf 7852564533) (lf 7852564533))) (node (node (lf 1171595) (lf 16107724830) (lf 127558247841886) (lf 1171595)) (node (lf 1466535) (lf 16107765932) (lf 1466535) (lf 1466535)) (node (lf 6913040483) (lf 990906279244038224) (lf 6913040483) (lf 6913040483)) (node (lf 139105067049149) (lf 8781496933888400261134) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 31337759285257) (lf 954870335466537012) (lf 31337759285257) (lf 31337759285257)) (node (lf 17114325179) (lf 116554675683392) (lf 17114325179) (lf 17114325179)) (node (lf 132506789404873) (lf 6051198663690790535176) (lf 132506789404873) (lf 132506789404873)) (node (lf 3318163) (lf 8781541973183208931348) (lf 3318163) (lf 3318163))) (node (node (lf 99517413499043) (lf 16107724896) (lf 99517413499043) (lf 99517413499043)) (node (lf 14832738445) (lf 990890333439754248) (lf 14832738445) (lf 14832738445)) (node (lf 69826438291503) (lf 8707863076682223829000) (lf 69826438291503) (lf 69826438291503)) (node (lf 3506487) (lf 1071946878650187812) (lf 3506487) (lf 3506487)))) (node (node (node (lf 7158066364012550996100) (lf 3539315) (lf 8781587036667273412678) (lf 7158066364012550996100)) (node (lf 131403384938639) (lf 1134999473396121640) (lf 131403384938639) (lf 131403384938639)) (node (lf 8255135771) (lf 135802303053884) (lf 8255135771) (lf 8255135771)) (node (lf 974935) (lf 130851279847436) (lf 974935) (lf 974935))) (node (node (lf 11745222791) (lf 1035935127954047016) (lf 11745222791) (lf 11745222791)) (node (lf 8120639529) (lf 139654084264062) (lf 8120639529) (lf 8120639529)) (node (lf 59930162274341) (lf 14899142750) (lf 59930162274341) (lf 59930162274341)) (node (lf 9445872510601273245884) (lf 8781541969884674048014) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 14698373275) (lf 1116999922454822970) (lf 14698373275) (lf 14698373275)) (node (lf 1459221259480481796) (lf 1144031966519083094) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 9150666052579048063144) (lf 6936714436824497684488) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3211535) (lf 8560289130689348747284) (lf 3211535) (lf 3211535))) (node (node (lf 8412526040113556504708) (lf 1135033563021803622) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16040730831) (lf 891789696731340812) (lf 16040730831) (lf 16040730831)) (node (lf 9372026984762366017710) (lf 8559928838321111941132) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3178821) (lf 120957285662756) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074183301) (lf 3441023) (lf 9445732873716808532038) (lf 11074183301)) (node (lf 417827) (lf 109962841129006) (lf 417827) (lf 417827)) (node (lf 1567305453124927572) (lf 1466436) (lf 1567305453124927572) (lf 1567305453124927572)) (node (lf 1153058410315284664) (lf 666610814739972110) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5570256915) (lf 116561320181844) (lf 5570256915) (lf 5570256915)) (node (lf 1126004373065261234) (lf 8486529190285791756334) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1099008066820260004) (lf 1071978769118249054) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 9445881518900173848766) (lf 8560280120191559106574) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1810621) (lf 138551552344128) (lf 1810621) (lf 1810621)) (node (lf 114912455614601) (lf 1144052857240010876) (lf 114912455614601) (lf 114912455614601)) (node (lf 16846266603) (lf 990866690986770440) (lf 16846266603) (lf 16846266603)) (node (lf 3326235) (lf 108861986488346) (lf 3326235) (lf 3326235))) (node (node (lf 15503515783) (lf 16107536408) (lf 15503515783) (lf 15503515783)) (node (lf 16174948553) (lf 1071955127001006092) (lf 16174948553) (lf 16174948553)) (node (lf 1085498367919587536) (lf 8559982881516640485388) (lf 1085498367919587536) (lf 1085498367919587536)) (node (lf 3244369) (lf 108864268189756) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13355835527) (lf 13087014936) (lf 9445723872015111913552) (lf 13355835527)) (node (lf 134702859460757) (lf 102266124632122) (lf 134702859460757) (lf 134702859460757)) (node (lf 105785658228184424664186958) (lf 13288529990) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 16846250171) (lf 6936714440123032567822) (lf 16846250171) (lf 16846250171))) (node (node (lf 14295408787) (lf 95666840272942) (lf 14295408787) (lf 14295408787)) (node (lf 139100906021037) (lf 1135039059573309492) (lf 139100906021037) (lf 139100906021037)) (node (lf 131407143297191) (lf 8190984947447971807240) (lf 131407143297191) (lf 131407143297191)) (node (lf 141304359002361) (lf 8117306064141126238228) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 319523) (lf 139651400097918) (lf 319523) (lf 319523)) (node (lf 1794253) (lf 1144052859924365436) (lf 1794253) (lf 1794253)) (node (lf 132507057823949) (lf 8560226073697495678984) (lf 132507057823949) (lf 132507057823949)) (node (lf 3178801) (lf 130852219371546) (lf 3178801) (lf 3178801))) (node (node (lf 128105521160357) (lf 109963645501470) (lf 128105521160357) (lf 128105521160357)) (node (lf 12544308438262509879364) (lf 1071955127135223822) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2056419) (lf 103363488743436) (lf 2056419) (lf 2056419)) (node (lf 3408225) (lf 1062958370958917700) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1335429) (lf 3342701) (lf 1153042459476590660) (lf 1335429)) (node (lf 129754989961380) (lf 9297942731852075089960) (lf 129754989961380) (lf 129754989961380)) (node (lf 1108007568553951382) (lf 936847139790258212) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712114389) (lf 9445624755439914237964) (lf 16712114389) (lf 16712114389))) (node (node (lf 17985282052) (lf 107213927809064) (lf 129757942218856) (lf 17985282052)) (node (lf 2023615) (lf 116559776055380) (lf 2023615) (lf 2023615)) (node (lf 15504023779) (lf 1044949474772582480) (lf 15504023779) (lf 15504023779)) (node (lf 141304224653533) (lf 990869989521653774) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10330428896601853558792) (lf 131953476067380) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8657575999) (lf 16106913856) (lf 8657575999) (lf 8657575999)) (node (lf 128108608430249) (lf 8191020976244990836744) (lf 128108608430249) (lf 128108608430249)) (node (lf 3383707) (lf 8560226080294565445652) (lf 3383707) (lf 3383707))) (node (node (lf 95119098552453) (lf 138551552344160) (lf 95119098552453) (lf 95119098552453)) (node (lf 5436465223) (lf 1112516660436992008) (lf 5436465223) (lf 5436465223)) (node (lf 13503584176538449985582) (lf 9445795890026731372552) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3440955) (lf 8117459195324550135844) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2483101701) (lf 3424633) (lf 127556637229126) (lf 2483101701)) (node (lf 130853629116558) (lf 1117002670025932840) (lf 130853629116558) (lf 130853629116558)) (node (lf 14832853147) (lf 12617441340) (lf 14832853147) (lf 14832853147)) (node (lf 2023639) (lf 8781641047976964751372) (lf 2023639) (lf 2023639))) (node (node (lf 14026924173) (lf 1135014319756378152) (lf 14026924173) (lf 14026924173)) (node (lf 16711622825) (lf 6862999539014284247086) (lf 16711622825) (lf 16711622825)) (node (lf 107598678058756990325784612) (lf 15838576691) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 115457138711704186634616894) (lf 8191291195521168441358) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1269901) (lf 13422911552) (lf 1269901) (lf 1269901)) (node (lf 12027736546106338197510) (lf 139651399532640) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1925227) (lf 8117306057544056471560) (lf 1925227) (lf 1925227)) (node (lf 3227925) (lf 7674584209669826576410) (lf 3227925) (lf 3227925))) (node (node (lf 3154452519) (lf 138554572365948) (lf 3154452519) (lf 3154452519)) (node (lf 13893165199) (lf 9395658764) (lf 13893165199) (lf 13893165199)) (node (lf 9372022478413690945710) (lf 666609715228344332) (lf 9372022478413690945710) (lf 9372022478413690945710)) (node (lf 3293509) (lf 130852890460196) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2617319431) (lf 3309953) (lf 9445795924111591833670) (lf 2617319431)) (node (lf 1466531) (lf 131953073684526) (lf 1466531) (lf 1466531)) (node (lf 14832853205) (lf 135804450734148) (lf 14832853205) (lf 14832853205)) (node (lf 8523849851) (lf 8117234003248553295886) (lf 8523849851) (lf 8523849851))) (node (node (lf 10403111059) (lf 126456924831846) (lf 10403111059) (lf 10403111059)) (node (lf 1548349) (lf 837768493180338228) (lf 1548349) (lf 1548349)) (node (lf 61029808365639) (lf 1071986465699643500) (lf 61029808365639) (lf 61029808365639)) (node (lf 70927023841377) (lf 8781650056275731136526) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 14832607373) (lf 117661167542358) (lf 14832607373) (lf 14832607373)) (node (lf 114362699792520) (lf 1117019159478976608) (lf 114362699792520) (lf 114362699792520)) (node (lf 1941613) (lf 1152996279988027400) (lf 1941613) (lf 1941613)) (node (lf 3522847) (lf 8781541976481743814682) (lf 3522847) (lf 3522847))) (node (node (lf 2751782921) (lf 16106651672) (lf 2751782921) (lf 2751782921)) (node (lf 14430150867) (lf 846775145766289422) (lf 14430150867) (lf 14430150867)) (node (lf 958547) (lf 738667309266403340) (lf 958547) (lf 958547)) (node (lf 3391829) (lf 114361826410556) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1122313) (lf 136352529055768) (lf 9445732879214366670928) (lf 1122313)) (node (lf 9002857885867424759956) (lf 1135009372222488634) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 139652943790294) (lf 1044943977214443590) (lf 139652943790294) (lf 139652943790294)) (node (lf 68727732019261) (lf 90169483231246) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 954862087049461892) (lf 107214061436974) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16980091053) (lf 131954818629690) (lf 16980091053) (lf 16980091053)) (node (lf 9076870068535266164902) (lf 6051171642093026263048) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 1157564759124410608) (lf 891794094777991188) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 15235080355) (lf 131955624009812) (lf 15235080355) (lf 15235080355)) (node (lf 1794255) (lf 806225706286743560) (lf 1794255) (lf 1794255)) (node (lf 132507057627309) (lf 120955406614536) (lf 132507057627309) (lf 132507057627309)) (node (lf 3309873) (lf 9445777885523826507802) (lf 3309873) (lf 3309873))) (node (node (lf 1044936279962468516) (lf 139651399532574) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 134155184283858) (lf 135799618699284) (lf 134155184283858) (lf 134155184283858)) (node (lf 1859763) (lf 891789696731480076) (lf 1859763) (lf 1859763)) (node (lf 3539297) (lf 990906273405468740) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 548869) (lf 3359079) (lf 1153035862406725700) (lf 548869)) (node (lf 7181131811) (lf 94569274802216) (lf 7181131811) (lf 7181131811)) (node (lf 1761367) (lf 9933086740) (lf 1761367) (lf 1761367)) (node (lf 8121131109) (lf 1044912086343778316) (lf 8121131109) (lf 8121131109))) (node (node (lf 1188972293469052934) (lf 102263909990430) (lf 9445795929609149972560) (lf 1188972293469052934)) (node (lf 93696104730989123072213014) (lf 136350985551936) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 70925010329693) (lf 1153030368271532102) (lf 70925010329693) (lf 70925010329693)) (node (lf 68726792364093) (lf 8781388847497343172622) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 2080563219) (lf 1135014320159031342) (lf 2080563219) (lf 2080563219)) (node (lf 8523358271) (lf 116561655005248) (lf 8523358271) (lf 8523358271)) (node (lf 66527500754985) (lf 78074452492296) (lf 66527500754985) (lf 66527500754985)) (node (lf 141304157634800) (lf 1071938082557165588) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 10773132748219717271556) (lf 131955758227542) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1925339) (lf 98415418048520) (lf 1925339) (lf 1925339)) (node (lf 9298240007368016167116) (lf 140746616209416) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3473717) (lf 8117414159328276348964) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597575) (lf 3342703) (lf 1153049056546455620) (lf 1597575)) (node (lf 385039) (lf 9297969753449839362088) (lf 385039) (lf 385039)) (node (lf 6241869907) (lf 999897534573559844) (lf 6241869907) (lf 6241869907)) (node (lf 16443547861) (lf 8707800028486463782924) (lf 16443547861) (lf 16443547861))) (node (node (lf 1417357) (lf 92368305389608) (lf 140753461313646) (lf 1417357)) (node (lf 4362543157) (lf 136350985551968) (lf 4362543157) (lf 4362543157)) (node (lf 59930162520101) (lf 1153035862406725683) (lf 59930162520101) (lf 59930162520101)) (node (lf 139104664395965) (lf 1152999578522910734) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 50031738740763) (lf 102263910039610) (lf 50031738740763) (lf 50031738740763)) (node (lf 565315) (lf 136355548954688) (lf 565315) (lf 565315)) (node (lf 136904835899561) (lf 6051225685288554807304) (lf 136904835899561) (lf 136904835899561)) (node (lf 3178765) (lf 127553281785876) (lf 3178765) (lf 3178765))) (node (node (lf 125906229502117) (lf 131956697751652) (lf 125906229502117) (lf 125906229502117)) (node (lf 7449731143) (lf 806225706555179020) (lf 7449731143) (lf 7449731143)) (node (lf 140203907735759) (lf 6936615359831718608908) (lf 140203907735759) (lf 140203907735759)) (node (lf 3350935) (lf 114360215797796) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483200005) (lf 3187075) (lf 8560280150977884684358) (lf 2483200005)) (node (lf 167130062766120) (lf 1116985074618466344) (lf 167130062766120) (lf 167130062766120)) (node (lf 16846119067) (lf 1071960077420576828) (lf 16846119067) (lf 16846119067)) (node (lf 13872496543863466164280) (lf 8707908114877520871436) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14026907785) (lf 107214464712756) (lf 14026907785) (lf 14026907785)) (node (lf 4228341787) (lf 1026930677881012270) (lf 4228341787) (lf 4228341787)) (node (lf 130307766132901) (lf 15973376110) (lf 130307766132901) (lf 130307766132901)) (node (lf 141304358887615) (lf 120955809267726) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 14832328845) (lf 125357412614208) (lf 14832328845) (lf 14832328845)) (node (lf 127008023109831) (lf 131956832010342) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449960547) (lf 7305757404690416893960) (lf 7449960547) (lf 7449960547)) (node (lf 3490073) (lf 891797393312874522) (lf 3490073) (lf 3490073))) (node (node (lf 11745435815) (lf 1135043458626453624) (lf 11745435815) (lf 11745435815)) (node (lf 1712209) (lf 999897532962947084) (lf 1712209) (lf 1712209)) (node (lf 132507192074449) (lf 8781316788803793485836) (lf 132507192074449) (lf 132507192074449)) (node (lf 3162443) (lf 9445804912619148918820) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4764917767) (lf 13087637528) (lf 129756331606096) (lf 4764917767)) (node (lf 93091568025198314593337364) (lf 98967589748788) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332690034719) (lf 130853897093188) (lf 53332690034719) (lf 53332690034719)) (node (lf 17114833147) (lf 7674539167076483022862) (lf 17114833147) (lf 17114833147))) (node (node (lf 29138736029715) (lf 136352529481848) (lf 29138736029715) (lf 29138736029715)) (node (lf 1423172670715281460) (lf 109963243159604) (lf 1423172670715281460) (lf 1423172670715281460)) (node (lf 131407277777123) (lf 5682227753418909384712) (lf 131407277777123) (lf 131407277777123)) (node (lf 70926889590881) (lf 84672327663636) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 52228882915343) (lf 16107765955) (lf 52228882915343) (lf 52228882915343)) (node (lf 647235) (lf 1144050653250650208) (lf 647235) (lf 647235)) (node (lf 200119438647396) (lf 8560181037701221892104) (lf 200119438647396) (lf 200119438647396)) (node (lf 3375401) (lf 8707800036183045177370) (lf 3375401) (lf 3375401))) (node (node (lf 3825541129) (lf 98967589650462) (lf 3825541129) (lf 3825541129)) (node (lf 8043744303020015894674) (lf 1112497969141694478) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056437) (lf 8191093036038052151308) (lf 2056437) (lf 2056437)) (node (lf 3490135) (lf 130854501072956) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 286739) (lf 3539303) (lf 15838576708) (lf 286739)) (node (lf 163834346553378) (lf 6641611585233067819048) (lf 163834346553378) (lf 163834346553378)) (node (lf 12618104422856248672278) (lf 936847139119169562) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389566549) (lf 7674737324360576057356) (lf 8389566549) (lf 8389566549))) (node (node (lf 13490266249) (lf 9328918558) (lf 129757136912476) (lf 13490266249)) (node (lf 1515671) (lf 13423181920) (lf 1515671) (lf 1515671)) (node (lf 1585337444088922204) (lf 13959618640) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 141304224768189) (lf 103363622961166) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 14429642887) (lf 878304193998700596) (lf 14429642887) (lf 14429642887)) (node (lf 4228243487) (lf 136352864600128) (lf 4228243487) (lf 4228243487)) (node (lf 136904835916005) (lf 8781289765007005958152) (lf 136904835916005) (lf 136904835916005)) (node (lf 3227907) (lf 8191246162823429537812) (lf 3227907) (lf 3227907))) (node (node (lf 95119098552483) (lf 126456924258400) (lf 95119098552483) (lf 95119098552483)) (node (lf 14832771277) (lf 936847137911209992) (lf 14832771277) (lf 14832771277)) (node (lf 9298226494919463764140) (lf 8781641045777941495816) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3408183) (lf 990882084149559332) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1335443) (lf 3424627) (lf 8191291226307494019142) (lf 1335443)) (node (lf 3154436111) (lf 9297996775047603634216) (lf 3154436111) (lf 3154436111)) (node (lf 8255168603) (lf 1071955128611618852) (lf 8255168603) (lf 8255168603)) (node (lf 991351) (lf 122055186694156) (lf 991351) (lf 991351))) (node (node (lf 1216014782356905990) (lf 92368305651752) (lf 9445777922907221852254) (lf 1216014782356905990)) (node (lf 4362543129) (lf 1117019162968784998) (lf 4362543129) (lf 4362543129)) (node (lf 59930430971941) (lf 14765416540) (lf 59930430971941) (lf 59930430971941)) (node (lf 9445872513900345000124) (lf 8191246159524894654478) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10404369013426501148690) (lf 107214866743354) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1859779) (lf 1144052852273938496) (lf 1859779) (lf 1859779)) (node (lf 132506789159081) (lf 8117261021547782684680) (lf 132506789159081) (lf 132506789159081)) (node (lf 3293453) (lf 8560280123490093989908) (lf 3293453) (lf 3293453))) (node (node (lf 8412526040113757855906) (lf 131956831510630) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 7449731087) (lf 76970377764876) (lf 7449731087) (lf 7449731087)) (node (lf 140203773452463) (lf 78074720927756) (lf 140203773452463) (lf 140203773452463)) (node (lf 3506497) (lf 8707800041680603316260) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10000343173) (lf 3539325) (lf 8560289158177139441734) (lf 10000343173)) (node (lf 1466419) (lf 1080990365681238056) (lf 1466419) (lf 1466419)) (node (lf 68725987057755) (lf 114361222430788) (lf 68725987057755) (lf 68725987057755)) (node (lf 141303956185273) (lf 5682263785514463297550) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1543675923) (lf 13087637568) (lf 1543675923) (lf 1543675923)) (node (lf 138001528627387) (lf 1144024268192858158) (lf 138001528627387) (lf 138001528627387)) (node (lf 9003074085041039229092) (lf 17180917879) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 9445881521099734106334) (lf 130851414065166) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1810581) (lf 136348770959424) (lf 1810581) (lf 1810581)) (node (lf 8486466154191170060422) (lf 138554572865660) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1007723) (lf 8781496930589865377800) (lf 1007723) (lf 1007723)) (node (lf 3244315) (lf 999883785980379162) (lf 3244315) (lf 3244315))) (node (node (lf 15503515811) (lf 1144052856904466556) (lf 15503515811) (lf 15503515811)) (node (lf 184724396580942) (lf 1044912087350706188) (lf 184724396580942) (lf 184724396580942)) (node (lf 141303419347153) (lf 7674539165976971395084) (lf 141303419347153) (lf 141303419347153)) (node (lf 3342667) (lf 1044938474622844988) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13355786375) (lf 13086752792) (lf 8560280156475442823248) (lf 13355786375)) (node (lf 134702591025317) (lf 131953476337716) (lf 134702591025317) (lf 134702591025317)) (node (lf 69825364451415) (lf 936857582130823238) (lf 69825364451415) (lf 69825364451415)) (node (lf 17114816747) (lf 8707556835206096961550) (lf 17114816747) (lf 17114816747))) (node (node (lf 10182981044251920580612) (lf 139651064365182) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 103916399665325) (lf 1080980470881746996) (lf 103916399665325) (lf 103916399665325)) (node (lf 128108608413863) (lf 7674476113383164837896) (lf 128108608413863) (lf 128108608413863)) (node (lf 14167680482238421467200) (lf 7305649324896429572116) (lf 14167680482238421467200) (lf 14167680482238421467200))) (node (node (lf 10551960982613777367054) (lf 138551888470140) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1486246157188972610) (lf 1117024664419237990) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 130307900350637) (lf 114358336749576) (lf 130307900350637) (lf 130307900350637)) (node (lf 3244331) (lf 122056126218266) (lf 3244331) (lf 3244331))) (node (node (lf 128104447402149) (lf 138550008840222) (lf 128104447402149) (lf 128104447402149)) (node (lf 64327672045637) (lf 9530433550) (lf 64327672045637) (lf 64327672045637)) (node (lf 2056439) (lf 9445471633052583362572) (lf 2056439) (lf 2056439)) (node (lf 3162463) (lf 990900775847247940) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 1106053) (lf 3244397) (lf 1044956066809086020) (lf 1106053)) (node (lf 130303739076749) (lf 8412499016312405999656) (lf 130303739076749) (lf 130303739076749)) (node (lf 118211661586583) (lf 98417297096740) (lf 118211661586583) (lf 118211661586583)) (node (lf 7852433461) (lf 8560181039900245147660) (lf 7852433461) (lf 7852433461))) (node (node (lf 1269899) (lf 139647305891870) (lf 129757271130206) (lf 1269899)) (node (lf 1466519) (lf 136352865026168) (lf 1466519) (lf 1466519)) (node (lf 7181475939) (lf 990906275217506384) (lf 7181475939) (lf 7181475939)) (node (lf 141304224719085) (lf 891790796243107854) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10330428896601853558792) (lf 98965375418420) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 17114325167) (lf 131955623100480) (lf 17114325167) (lf 17114325167)) (node (lf 132506789404841) (lf 6936642379230459625480) (lf 132506789404841) (lf 132506789404841)) (node (lf 3326211) (lf 9445624759837960749076) (lf 3326211) (lf 3326211))) (node (node (lf 125905692565667) (lf 136348770959456) (lf 125905692565667) (lf 125905692565667)) (node (lf 15906480269) (lf 990866692798906376) (lf 15906480269) (lf 15906480269)) (node (lf 13503584176538450182222) (lf 8781650052977196253192) (lf 13503584176538450182222) (lf 13503584176538450182222)) (node (lf 3522871) (lf 1153011673150816292) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1089541) (lf 3252619) (lf 9445669823322025230406) (lf 1089541)) (node (lf 131404458745999) (lf 1026930677478359080) (lf 131404458745999) (lf 131404458745999)) (node (lf 14967087323) (lf 891816092325429308) (lf 14967087323) (lf 14967087323)) (node (lf 2040055) (lf 140746884644876) (lf 2040055) (lf 2040055))) (node (node (lf 927837190347636870) (lf 131954482937896) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 8120639513) (lf 1135043457082949752) (lf 8120639513) (lf 8120639513)) (node (lf 64328208785445) (lf 15570108467) (lf 64328208785445) (lf 64328208785445)) (node (lf 2089087) (lf 9445624756539425865742) (lf 2089087) (lf 2089087))) (node (node (lf 120409073868947) (lf 1135009370007896122) (lf 120409073868947) (lf 120409073868947)) (node (lf 11953940565910645915652) (lf 16107765856) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8855486620552901755048) (lf 7305649318299359805448) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3244303) (lf 9445732846229017837588) (lf 3244303) (lf 3244303))) (node (node (lf 8412526040113757855876) (lf 1144040762276560998) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14027448463) (lf 891811141905858572) (lf 14027448463) (lf 14027448463)) (node (lf 8855513644349823500462) (lf 8707502790911056789516) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3195205) (lf 122056797306916) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1105927) (lf 3473791) (lf 8707908146763358076998) (lf 1105927)) (node (lf 417811) (lf 954858790057574446) (lf 417811) (lf 417811)) (node (lf 1567320846489067610) (lf 974916) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 1121531563521933496) (lf 7305577264003856629774) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10134659219) (lf 11543863392) (lf 10134659219) (lf 10134659219)) (node (lf 9224227824150620029082) (lf 9150620984139798331438) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1099008067021611172) (lf 1062977067421630568) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 9408965512754617893054) (lf 8707854072781503954958) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 12684796045) (lf 139647305891904) (lf 12684796045) (lf 12684796045)) (node (lf 128106595147913) (lf 1135039061720793172) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943843) (lf 999873890375729160) (lf 16040943843) (lf 16040943843)) (node (lf 3359007) (lf 8117459189826991996954) (lf 3359007) (lf 3359007))) (node (node (lf 8486285992611741450374) (lf 138550008840216) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1080978823360118984) (lf 1153019920293822476) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 1153054011731837136) (lf 8707556834106585333772) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 3260753) (lf 8117459208518689669180) (lf 3260753) (lf 3260753)))) (node (node (node (lf 13355901063) (lf 125357412614168) (lf 8560289163674697580624) (lf 13355901063)) (node (lf 134702322458773) (lf 109963646435386) (lf 134702322458773) (lf 134702322458773)) (node (lf 140202699612375) (lf 1112510067527876678) (lf 140202699612375) (lf 140202699612375)) (node (lf 16846119099) (lf 738668408778031118) (lf 16846119099) (lf 16846119099))) (node (node (lf 117110136283283) (lf 107214061174830) (lf 117110136283283) (lf 117110136283283)) (node (lf 12685058221) (lf 1144046258828066868) (lf 12685058221) (lf 12685058221)) (node (lf 9076870068535266394310) (lf 8707493781512778776584) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 141304359002353) (lf 846758098370002964) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 811043) (lf 963886881576763476) (lf 811043) (lf 811043)) (node (lf 1925325) (lf 1466487) (lf 1925325) (lf 1925325)) (node (lf 132507057823917) (lf 8707800026287440527368) (lf 132507057823917) (lf 132507057823917)) (node (lf 3211569) (lf 140747824168986) (lf 3211569) (lf 3211569))) (node (node (lf 128104447385737) (lf 13422297118) (lf 128104447385737) (lf 128104447385737)) (node (lf 12544200348022960848916) (lf 1152999578522771470) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2056403) (lf 8117414146134136815628) (lf 2056403) (lf 2056403)) (node (lf 3440993) (lf 1071965570347876420) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1597573) (lf 3162479) (lf 1044957166320730180) (lf 1597573)) (node (lf 129753983254668) (lf 9371729708147047514152) (lf 129753983254668) (lf 129753983254668)) (node (lf 1108003719927611542) (lf 12013830180) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16712114357) (lf 114358605185036) (lf 16712114357) (lf 16712114357))) (node (node (lf 2195469) (lf 783718703467708456) (lf 130857453863016) (lf 2195469)) (node (lf 1368215) (lf 1135023665873649748) (lf 1368215) (lf 1368215)) (node (lf 15504007331) (lf 1062963868517138483) (lf 15504007331) (lf 15504007331)) (node (lf 141304224653501) (lf 999877188910612494) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1261038683667218440) (lf 131954483036212) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 4362575929) (lf 136347495694400) (lf 4362575929) (lf 4362575929)) (node (lf 136905372803301) (lf 8559955857719852957704) (lf 136905372803301) (lf 136905372803301)) (node (lf 3178761) (lf 8781587009179482718228) (lf 3178761) (lf 3178761))) (node (node (lf 125905692598437) (lf 139647305891936) (lf 125905692598437) (lf 125905692598437)) (node (lf 6376005711) (lf 1062947927477813256) (lf 6376005711) (lf 6376005711)) (node (lf 13503584176538181550126) (lf 9445804897225986129928) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3522875) (lf 8191246171619522560036) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630585349) (lf 3449251) (lf 129755660517446) (lf 4630585349)) (node (lf 130854635823246) (lf 1144024267790204968) (lf 130854635823246) (lf 130854635823246)) (node (lf 14967070931) (lf 16577429564) (lf 14967070931) (lf 14967070931)) (node (lf 2039929) (lf 9445723834631716569100) (lf 2039929) (lf 2039929))) (node (node (lf 1171593) (lf 1144021519011135528) (lf 1171593) (lf 1171593)) (node (lf 136351858458792) (lf 9297969756748374245422) (lf 136351858458792) (lf 136351858458792)) (node (lf 130307766132963) (lf 15839158380) (lf 130307766132963) (lf 130307766132963)) (node (lf 141304358985967) (lf 8560226076996030562318) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 1548443) (lf 13423370304) (lf 1548443) (lf 1548443)) (node (lf 12027736550504384708614) (lf 1035953272043389028) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449976939) (lf 8191093033839028895752) (lf 7449976939) (lf 7449976939)) (node (lf 3277077) (lf 90170288537626) (lf 3277077) (lf 3277077))) (node (node (lf 6912548903) (lf 138554572824700) (lf 6912548903) (lf 6912548903)) (node (lf 16040845519) (lf 12013633548) (lf 16040845519) (lf 16040845519)) (node (lf 132507192107241) (lf 7674512144379207122956) (lf 132507192107241) (lf 132507192107241)) (node (lf 3342661) (lf 140748495257636) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4764803079) (lf 11543863363) (lf 9445804931310846591046) (lf 4764803079)) (node (lf 1466515) (lf 1116988376643207214) (lf 1466515) (lf 1466515)) (node (lf 16980353243) (lf 122052099473459) (lf 16980353243) (lf 16980353243)) (node (lf 8389615707) (lf 9445399576558056931342) (lf 8389615707) (lf 8389615707))) (node (node (lf 14161207443) (lf 16107536523) (lf 14161207443) (lf 14161207443)) (node (lf 35738222026805) (lf 98962489475124) (lf 35738222026805) (lf 35738222026805)) (node (lf 61029808136231) (lf 1112519965682810988) (lf 61029808136231) (lf 61029808136231)) (node (lf 70927023841345) (lf 8707908115977032499214) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 990895282450497676) (lf 13423370336) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 1044949476249747592) (lf 136355548954720) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 68726792478821) (lf 7674737322161552801800) (lf 68726792478821) (lf 68726792478821)) (node (lf 3195173) (lf 9445624763136495632410) (lf 3195173) (lf 3195173))) (node (node (lf 3825541157) (lf 13422559256) (lf 3825541157) (lf 3825541157)) (node (lf 14698586323) (lf 78069889392654) (lf 14698586323) (lf 14698586323)) (node (lf 811091) (lf 7305649320498383061004) (lf 811091) (lf 811091)) (node (lf 3473749) (lf 120958896275516) (lf 3473749) (lf 3473749)))) (node (node (node (lf 22541666164743) (lf 138551552344088) (lf 8707908152260916215888) (lf 22541666164743)) (node (lf 9002839869819446395028) (lf 13423181888) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 139652943790286) (lf 1062958375723958342) (lf 139652943790286) (lf 139652943790286)) (node (lf 70926889492573) (lf 8117306060842591354894) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1237015) (lf 131953073414190) (lf 1237015) (lf 1237015)) (node (lf 1135011022429913260) (lf 1144024268998164538) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 9076870067985174806694) (lf 6936615357632695353352) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 1157564759124410608) (lf 936830091722784788) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 1351717) (lf 1117009268907638868) (lf 1351717) (lf 1351717)) (node (lf 1925327) (lf 666607519627640840) (lf 1925327) (lf 1925327)) (node (lf 139104127590605) (lf 122054918258696) (lf 139104127590605) (lf 139104127590605)) (node (lf 3326257) (lf 8781713113267584204826) (lf 3326257) (lf 3326257))) (node (node (lf 1044928033423917192) (lf 16106913822) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 120960574963860) (lf 891811142442729492) (lf 120960574963860) (lf 120960574963860)) (node (lf 1728691) (lf 936825693676273676) (lf 1728691) (lf 1728691)) (node (lf 3375461) (lf 999913472794427460) (lf 3375461) (lf 3375461)))))))
set_option maxRecDepth 524288 in
private def p35462 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fa2902c017004a47aa901c63d083d480682e91ed1c3947fe82d91ed1c3547f61b5822523f70b1410651f99aca35ac6b691f7886e46f28fac43708fd47c61d191f11d5547ce1d18eaaa3e302ec1b5903f0ac6206c3f8872f074647bc04f8daaa3df0dac81f856310361fc439791ef017e027c67651efa07e38448f6c03923bd47ae1768261044206b28f4c729102a0dac2b18d691c32479e01c809ca3cb0f448f1c24d23c346fc3ec51df86d647128eec37506e2476e31e863908f1476614a85fd09f1142e28583348c9b193430051d78dd6092a3acc03901091d464118750820f04ac09681070eb205ba347c68f0d3618028eac2390b79474e2578f8ca3a3078c89451cf86ee0dc42e284eb0b6547168e2809ca39b1a1c8e5c563219a027a8e4c37306f2471e12f825d006947168668562a3870e7c81d51278072449a8e0c039044a449e0f49126a37f1fc43be51bd8d8a11fa8ddc39f201546660229198869f0cac86282a3069a0d3c0e28381077200d41f1841ca37307e40485163837e42d28a9c04122930284866856089031fc440d447d89020df423e49cd86fe0e1c23d49c58b4e16841c649bd821a10724dcc639062a454a369c6390da5255e15e820092a727144dc89530db6255a4dcc6e30dd227324cbc9bd13711cce39988470e3d253e4a791632292265a3e7c7cf06dd46de3db87d2a36b01148d9c09d23630f2c8d7c7310f4e1f6a32ac6370ca944ce31b9132a35b0214391c8370e45196631b8658a357158c8d4c735234f212440a50f38c6e43ca44bc52d23490b3612982cc910f0c0418388870f16225a428c85310a1253e8b1894ea34b18dc15e8652a34710c40b38128a343034409447b790921eda8cfd13b0669467609490d30e4d46668cc809aa26714c4899519b87ba107a8ccc333232f1cc43d387bea32b1f1441b87368f631ec43d9884ea327024c04a83d5011e03323c2c83f0f09464607582668f33214c3cc518f8a2e4632179c09705e645028c6c1cb09f5462e25f8600a29b18dc15e914ca31318dc2938652a30f18dc8a65185838e08e28c0c637057a18642968652a2ff14b4415517b8bee1aba8b9c3170b6d45ae4c889b90dda252a8b3c62122cd451e049916aa26345cc8985137a28e27023f0c62f0c12431c32391810fc11d6614391370eb145ce8b9917a8f170c548bf471b8e361e2a133c25104cd460e31c86670d9d1f7642687dca303214c41c49bd937a1ba44a5476990521da28bfc09704b619cc16d517d8366086a8bdc9570dda267a41ec7ad107e20f28b8c09522e145e631086aea2ef047c8bac719108545ce37086e3128545c62d4823ca2df199c356516d8ed220a4420516b8af608828b4c5770365459e2b986aca2cb1e0c41d5163a2c6266c3748942a2c71b9c3768952a2c31894357515f8e361ec28aec7e5101720a4405515b8c6e186c8aa828d0ca520ae31b861f0576194a38ec71d1056178a8acd1430e81455e3c18742a2ab127427d4783909a1e0a8a9c6730da51e3638e878d050d201e42988069deb3bd42458ef0a2a3046c872c28721ca1d028a7c1d30b4a13f28a6c6190ca5452e2fc82a2a187199c300474782220a8a38cc7190e8d272612d90c29177096c31c86730c0109ee12c827a84ff096413f48af9176229c37588ae938b27144e486df129d430e33990c2a2931bac4e251478dca252a8a2c5450ac5450e42987e0847f199c368423d847a0a6411f41d782f2075a39fc8230e7d1ad61ee840084f3096413c46b18d6a179c358514184b619b416c42d384b60b4a89ec637227944fe31186b289af18ec0e7849f09f1134626885e909ad44f615e861d0cad2dc65938b710dbe2dca408c62709991c5636387048a171ef42858715102144ee40b9139906e1ee289bc83f0f210d36195834ca26b18dc899c2bd0cb144c64e489970dca253a202c63d0b420e341f084770ce2107414d86d287ff0ffc2f584048407179c2fb83fc83ff07fc1468202a25f0af432b512d83a6127427c512b8c361942894c043224f0274892c24922471ca44248776a243211c3b5511f864e12b401f8334a23b12b42b0511b8e5a446641187eaa22f0c9c25a804b066944560f48084a22700f40f28084a2231c543b8510f8aa20e32886c3350e231c443dc510b8f7a1d8e3f88762a21310fc30051078b8615442c551058162433c105476d90921db2881c065220308b405850ff8162433e867876ca1fb110c1c650cb8086432c04e470ba1f60ea438f870b0e66089c87050fb8096078487cc05f010943de393870b0ed643d62a58229041543ce30c8654a1e3012c0f184b1031143be15e81faa1db103c2f187e321d7213441647118e221cac04e47c1908e1f02874c5450ac1439e143878121cb214c3c650e38ed6211c39350e180ca02c286fc7350161437605890db86d6082a86cc0b121af1c9c86ac8470e65434e423874aa1a31d34867c8490e69433640d87f10e5d432e0c4872b0ec320dc3b050c9895e1582142c281050a0c8a3fcc7fb0ff1431e1ec840ea18b18ec0e582a2a1870c5416d50c1862a19cc16b50bf878602da85ec193034600d285dc6390b5e2dbe0e984fe94a32dbc2828a50a173072c28e834109f542de053822296b318cc31a8b58a16b125427150b387160e14858c18f033a00d2320c62f0c812abe3178633155d) (ReplayFast.packedGroup 6 0x128c9104815873a02541cd836b102e1e8e8f68563102a206442488230eee1e8c125824d044a07640f080b7240a378240bc05f073a02541cd83670d0238ac01c809f0e5e1ca480387f110921df4390910d010a092c87d84a303b208947d98d6b016d1ee605f8089073a42141b58ca70f7233bc6b891cd1aed1ee60449085073a02fc65383a506d63d5c0449085073a0e6c05f8ca706360c7c19083a9074a0da465587b9193e328c7139087007246f404f84430e4e1ca47b3884710920b143a58721020e077487c47b981120e741cd836b0ac6205c41b87b923da38ac36291bd088247e435986191e361c128fcc7031e371714712911f1bfd32ae1ce867b1e361a1c713908700721b1404f87030e5217144248cab20fd3c6e1ce8e2120ea00e4362809f0e061ca42e2884920de32ae390919e994f0c841d2839d0736329c6b991f71af5329e1d2839d194e388c83c91ed013e0b8439388470e9632ac0a08f6499570e741d28369025a03440a78f1a994f017c18d831f06420ea41d2839d07360da48fb90871c5632ac65391ed0072027c17087270e52211c424874b0e4202140ee810702823daa842c36b073a0e9c8428e29073602fc6bc8039013a1cbc3f8881b0ac2128c39388470e961df48f691cd20e602548fc824b049a08940ec81e1016e35ac7d851ff87ba18028fcc3a7073a0da417091c3025a03440a78f1ea38705047b4519f83d243e2416c82d0bc5466e1628d2aa0b70b147b15057804a06c27abd06d1c46473483c475b8ff61d6a789c4a30ac1340e02284ad221933b63658600990b1fa43e940ab902a21243e9408981563f52043c0890002021a055d03f1a0602ac6424c6ba23a12b48cf40ab815633b481d83ad1d551d3e86680a08157054c6768d030cf631ac1c7843708c60fa47ab8eb31c32027c39388470e961cbc3f8877d029e05047898f5b008203448d0874f015541462e383d68e9f0b84172874f01e23e8641b873c8e9f0da4395874f013e37347aec0d102593d5e3409043073610dc8de8eab075e410278ac1c7047533b60618c6a85ab096c16a4c878ba20f5a635cd0318d640fc642c687207131ae0a98c6a98df18f48cd4c6b9a060e6c1b58c6b18de321c1d183a1073e321490680951e2a47fc7ae86c5237a02fc1c3844319da00e404e872f0e521fc442487710e423d5c8e68f5b23fa02dc2dc80570b8a445482b4f57812a0e6c7ab91fd016e16e402b85c5222a411a7aec36b20a13c5634086832091321e81986872059321675986871d5931be70c86871c2531ae6818c6b190a48748e190331c1e40bc1d68ea9012a321c1c38c6f1fd5321e33d836908c6053c0a083e9190d321633d8369086e118c0a7814107d232147078c879e163c547a94c85886e0e6c1d183a1190a3acc75a8681190d32161d08369190a1a0470c8f131eb63c5604f804101a21c9c3958847106e1d2c39e8d68990b0e6c05f843708ca0da464291f9013e00e4393872b108e20dc3a5873d1e2a47dc78b8fa11ebd3c561b48f151eba3e860688d69825a0b8c0784c6b9a060de41bb8c6b243a470c8198e0f205e3fac1d68ea918df1a0481b804518da31c433d839b06d6027439787f110361df43b8911d2062171463785b90b6e1b1c2768c8100e242fa640c2a30c9e1c1a637c36b044a092c170820c98d7340c64090331c1e1a0481b8feb008a0dd41cd809d0e5e1c9c3f888470efa1d2c6358ea9075e46f481a4c6b88ca0e6c05480bf23ee357c81a822918de31ac1b4824b04920c7c170831b03ba041c0a08f5299030e841d1837907360d9c6408eb31c32416c7fa80bf008a47dc6b4809d20ba1cbc39883210fe21e9c3be87bf0496093419a822503b2078425180b71f4235ae00b8025244132061d083a306ea340c1cd868119023ad4643d1bd1d6d3206681868107420dd41cd80bf1902321670e91bd1c3532061cd83a108ca340c34091f906f20dac04f872f0fe2206c3be856109463204125824d044a07640f080b7002e00949108d6b23ee3e92640c36b013e1cbc3f8881b0ac2128c39488490e421c9c423874b07360dd4681868123ba11941bc831f05c20c6c64280b7002e009402b807300e232048fb9213190e3fe4151911d096a41647d281f5244308840d84c81807232040ee8084990b027c39787f10ee20dac112820c99030e841d183691902321408381411eb9487e0d9826d0545487690c9035075640ba90cc3a1073e414a8f8c2211509340e7ea91f10192340a8f8d1f1205502ae055824aa4271b3423f52018bd217d43595051a0a2473482251ff86d6387482e91cd209947be1ea8b1099db0dac6768d69239a358a8f4c6c50b71340e8f892190196340a6b2c5c90d8a47dc90e87029a0747c48f792191a060eb46b283af23fe47a4424877707360884909824b064248042e486c523ee2acc90ec47f0e0a19ac90dc6190d65340e7598dab23da340a90cd0331c1e477c0228feaa42f19b416a4fa3865e18026b5cd6b03c23e8a90ac2270495484e1b592130ac6206c3f8872f013e089c6d55213844e3aca517ca2f05be289a908c48708ad47ee1b591faa41f448440951ef817647ba8d0c369234148069008d6ca41b0dac82d8e1b239a412a6b2d0511c2a47b46b251ffa3fe35aa905c8230f4548263d38730a40f1ddc125476b8ed6211c3ba47e99092)) (q (ReplayFast.packedGroup 6 0x4354057524781d602022afc55f08b149160b9820aa1fb0efc87e524380de00d2920c67f0ac5437e11390df0eda151411387c70026082a91fd1f90669467611390ff233948f610587730f9d48ee02c9100a4730e1c2d944c182f6130291bc82d101148d6119820aa4671eb419152318e4e027a917c4250f9d48b60bc8034825710ac095522b80820282914c443108d489e0b48796a44b0fc419b5223a2be178a910c6c50e054876869842b025a00443c94f5d88563d7290dc4db067948661dd921789d616da909c4311a05483602c80aea40b0eec1a544c18982139c25051f780b202c28ecc3bd237b01d405b51b9813a0004058519d8a8a463e113820ca2c719cc18a82d4a21b08b487050eb82ce468c00480aea1b314fc116859ca18f13ac1a650b580b243620e0c0b10016082a0ddc1c103760922285c3270a1510162d384049aef01148864d038082467242ec39d1ecd216e1ce83cc90a70c9c681484d8db21952425c32721d51e8e1e187a29093013c8dc4847877e46f241fc3c3237920de1df9212906b18cc8b148338c6642d2272c63309c9138631984e089c718cc2714333864e0cca19bc327066d0cd61938334881f18d420748318c6a431a322c62f0c89192631786488c8718bc32146478c5e191a208c63508211af631886bc8d7718c435d433f86520cfa19ec329067920a62818b4c84cb0944132426984a209a219dc32906751fee12d92168f9735dc1ce92188f670efc8fb479f8f661e7a3aec7b30eb91d263d987488f4f20fc3e5478f907e1e3a38bc7a70e2d1dce3d387728ecb1e9c3b247558f4e1d5239dc7a70e751f1e42487c6802b212400a475f90921d7a3f3c7fb0fcd200e4148802905b2134416482f909a212a400c84d10011e6e426879a8eaf214c3ab47f18fe221723d2c7f10f49208e411885a8e1f20dc38747c5906e1f123c9c8470f251c264238708903f211c40f47ef908e1fba2f1c8350bc51f3641985e28f9720bc2f147c99062178a1b7c7cb06dd1f1e3e4836e8f2b1f341b747938f8e0dba143c795050d1e463c982868f1f1e44143470d8f1e0a1a00ac70d00291c5e38b80148e271c4c00a470f8e1e0052384c709002941b619384ad007e41b2870c3a921c1463631d918ca31318ec8c749bd87c626f211fc639047d456e15e9188a29f18ec8a7450f8a1e456a8aac63b22a944ae31b912aa25f18dc897512d8c7644b209cc09702710d46195835086930cac1a450bf812a42fa05bc095016d1b3e31c86ce85b7096c16d42d984b60b6236bc6390dad1b4631c86d087cf0cb41f346578c6e195a329c6370ca5194631b86508dab18e436a40e384be038a13ec25904f913ee31d84fa96df18ec5b744ff8c7613fa27bc63b09ed13e631d84f889fb18ec27e434b86560d2a250c32f094142e631e90b8883718f420d441d8c7a1072210c63d084117ce2f991d8a3031bec8c04887860a221a5acc62f16b14676068919d014147e63db8720a3e30eec1c64ed988763b62412c7f11049454e2a29152a3df1ae42ce51eb878241e28e5c055036143ae02284b5221901b6035806ca183136429b406d80da0a8a842c53f0b3941f61df9079886e11ea836c33520b744ec2b04fd3808a3d8a7b3c0391ec51c963d387249ec70f343e9872901353d5e02f87589e370a1c2f190eb0f1d06de0fa82a2835f06dc00e81ae9db310e43004d77a43a0e941d3907a83f307e41514753a2221d4a6b5c7fd0f2f0a1c3d987969ad31c0c90d87048e9b21243a64815805e03f239ec05103ee06da044c73d01120ea440a8e8e98871c84394c8490e5131066208c43054535960cf81fe9a1b0cb41c64ca78072467a40dcfcd0cfe3f4a39ec089102a1cf41d283a91d911fae12d90c08efb25144ac86e112a11d2e3f588230f751cf61b380c901120ea41d38367102a3b3c065873d1b6e34346538ee30642205c76f85c723e11cf61b3808907520e9c40a8ecf0752329c1b5873d0d621df42b1881b0fe21cbc04f8dbb064247bc594473d86d60da41c78437029e050439e8dbb1b46368434080d10ac6204c423874b19570b14096473d86d60da404f872f0e4e1cac3f88847106e206c3a5873d0ac619ec34084631ce6397c1f480d1008235a2653c39b1ac9328e34091ec993f19c43694c9b8d0e158a40bc03903d20274891824c902b030c1b347b9a246092a3d1c6c7046e16e23bfc89d119e090c461441f8c7a17ac20f42d784b60b5a3bec6810d0e3b621b3c089073a3f7404483a9073a3ae405d83668ee31e9c3bf4367817e02241ce9085074a0dac1b38cef1ae635dc3b891cd1ae11dc61cd80bf06d647dc6bd868123950d9e3dc8089073a0e941b3877120da388c83c868723d91dc604487b906ce0e74842809507361dc48388e27013e1cbc3f8877d0f4a092c126822503b2078405b8faf002e00948f5868319551dc604487b906ce0e74842809507360dac3d1839d07360dac1b486810d0e388483a809f237a1cbc39384430fe2211c7b1905b0ee21d2c398c12d001e083a1b3c39d210a02541d2839b06ce388c64c8c9b20f247b404f867b0d021cbc83e87f10efa092c126822503d202dc83b807300e2171438186c719010d9e1ce9085012a0e6c1b391f7102a389c01c809f0e5e1cc43f887a70efa1efc125824d044a07640f080b71f5e005c0129003066a) (ReplayFast.packedGroup 6 0xb8c5334a6585c20b945325401a36e0f2a9ffc03f01054ff61d180b0a7f7016402f8be4a7f32f6c02c8b82a7ef4dbc5bd53f5807e00f460b537397e62fa45bd937317c14fce3e883cca1d7434c86a83ad21d54fc639487d307994fbe2568334a7db17049b553eb811e07fa9f4c4bf1db14f9e08680348ea31d4439680a0a7cb0e1c1be8e478c7618e42de4de99bd212d472353e380b202b29f0c8510fe54f7e052822300a203329eec3a307994f6e8db83cca7b3012419953d7879a01249cc5303870e0dd42e08586909f182c981471b8e36213a9eac04527a71c4419953d1870e0df49e7c63b0c7216ca9e6c03d2797016404253c980ee0d328fcc03f23f135de1938d76a78f092c1b39333a37e4cca9e2c5190cad4f0e25684af182d4f0606893bfa592468e86891a2a77b419c7fd93bb90a641929dcc06d01214ede51d8b410a122d329dac3b50b920f5a9d9c53f07421e4a9d8d22b223611529d7c7b724f14eb62158456a75710941cf87c6a753019419e53a780ca0cea9d2c44308f54e8e7ae80f105c611629d0c74b08b14e7e3a58454a73b1514107539b80be0cea9ccd1b706654e5e022809a8abf0c9c02283f101361c9c395872d0f2644e488c855f066d4e562ae821ea72706fc28281eaa72306b40d8851f10554e3e36a86cf0516179c32a45918a6244ba2c4c58906ee164227cc5a503a613e29c6c29f09f54e2e08f849127131d243fe41cd806a471c0e682a2a70f040408f46698cd219ac1c653858a0620ca9c1c017004a06d29c0c22904194dfe1ab806f218d4df638287030c3244ba8a4c043095e45229bdc60b0c8d4de633282cca323197435d460f8c1e0abc1729190a6ef1bdc18b85a9047d2d2636f8b43860e0c8a59fc305064528f6075811a94732cfc51e8a390a0628da59fcb430a12141c59f4b43969214145a15375860a20f637482b10c8a20f41915373a23e41b489c937186d61f541e6536f87460f349b6d33f01614dae2a8858ca6d3199c36953678b9a4d961c883d6a4231094908531f82ce10c498f80aea6c710dc9b0c3bf07194d7e021809ca6bb0dac2b0535b87420f329acd33f21c14d5e24283c8a6ab017c90d9353a66a216a9a8c48b07914d3e91b84e2a69b1e4c4098562a68f4d1c0d8534b870e162a926c3bf24994926924871ea69318dc29a534782e2005295fc5910b1619a495f53458e1e1caa9a1d0d724bd4d060b98014a67f1cec3ed47658eca207299ec03d25b6216c99dc7250fb54cbe997833ca197079486553398d3a118a99bc7fb027106260b98188a66b1f143ea53338fb20f32998c42b0f8d4cbe28290f8a65b0924059932ba1aa1dd2994c22721aa4484880932780164c12992c02301214c8e1d4919ca64315442dc531f8e761f3a98ec1f303da42c406b82a28f7b0cd43de87bf0ec61c940c4931b801602121b7c36f025948fe01f923ea62b14fc98a92fca217442c0c452b3874e4aca98cc725010948fe87d84b5247d4c5e24e8600a62b12043ca53138f2e2112988c065075202ba987c5450f8d4c3636285b2a61708b40595309844e0822983c227260b15141055101875e4402981c2ab0c850c5633983150da11f363fc87cca1ff43fc91a5279809249e2980c82f0d114bfe8d381f8a5fb12d40fcc53f0ac107c60f881f8a5f7151488e52f987561e4a97bc40d1e354bd611a823705454bce1f19202a5e310dc23152ef8e52479a976c0db08260f9a975c19900691e7e166879f0bc54ba619e833f074a103a973c54b04154b9603880730545486e1d3921a8fbf200c3ef47e387b2103c1fc87dd0fc54b8e01281b2a5c3151410790e3013d4b7e86780b2a5a30cac96852dd80f20a8a8d0d1a1015d49be93780aea1fb154404b90fca5b7079487c52d980b2020a863c3bb218d4b5e113817321b94b5616382cb1e35039e0b9818701ce1c3a969c4eb0a6d4b462a891f0a32f465c91252cf8c3e4aaa966c1671a054b2e93790e0a5930eb40b380b2a58f011425892c5813a4b0e8cb8334a583155495fc5530c014af62c6838d0cf6108c22c52bb81a2468a95cc33d044a13642db52358a9605cc91a52b78a96479c90487cea56b3b64300855507194a7e04a83c30b7e1544263929ea567152c3e352b1875a47da957c1d901094ab62a89217877616fc90b5289875a4a22955c2bb0ca94aa606d83e6a54f00bc0d852a583c24a8e9458f56a397472c13e52a1867a4654870529f89824a4a94ec1e12537479c6218758a533111430052979886027294ac809100212ea949c3930b0e343635186911db23434300529186261fea947d28b194d4a3687d928b9886479a8ccc3f123314a260b380aea50f1c9c942d0d524d14a0e1f880eea5031a5c300527f872649f634e858683831cbc393911121aa070293dc04302e643dc050527987e20cca93bd26924eb1cd4394809ea4e70f8423b841ca4e31c9c050526fa1ae028236bc7070e0a199c36b526d862a19cc36b518b898a462a935c4bb10061f22934c22721c1499e86d91f6a4cb1bd4357526386e20dfc2c5526190161e4292fc3af24750dbe3a8836ea4bb15442df858aa3f307a404291f90665496e1e0847ea4b310ac09652578832044292ad2090135494e2588334a4a3188c357524f8f821c7a8e7c6c5239d48e62e288470d8a48e2926c6c508f1492e112820aa493))) (q (q (ReplayFast.packedGroup 6 0x496342885f08661c3c09282270159033e12982dd0866025c60982cd1e7e1e741388ee7058e1c3c067878f045e4372163c06100c61e3a081d0d321aa040a118c231058e082276fc35510ca028439390d321aa10cc46688d71106221c15781011dbe1bac93390eb2416047c9c587490e320e8c3fe87af091e0c8c215949b1955499e33d82af0e4e4354397911106f2025c6088f451e363ddc170925f273a3dd49f68f729dbf219408082af10be1c9c86a872b0866098404b88e905e623241298edf1e36482e11390e58e4e4354397911124cd3c6e6098d2d023e032c3a08f610f1a0e8c03194529dbf094c080920b024a30f438780591dbd20be872811e86ab028421982f729420d544174edf823e018c872435585ee528421987290fa61c9c86a872f22220064010822724ee082410582c506d63f548fb8d4901220d541e68fdc905f1ca43e9872721aa1cbc888809700320084113927704163d541b591f71a5a02441aa83cd1ec11e9e3979111058a4c223cdc2bb04f9129e15d86568207040ca5240d58f4e0bdc13080a10e5e1d8c0c587a705f623a4466868506020b7478d88e504c202843978763030e062c3d382fb11d221941598edf119a1a14180885f05ba05fc39390d321aa444439584330576195413f86d901ca03543d5832281ab1984129860d0f3620bc1668689096a4c142538c57045e035278dc60d10793b7e46686850602183416e861f107a23923d3c0a10e5e1d8c130818b0946061c0bf843307160de404b87a7257223942848f1b25c2529c2f3862505b2163c46482c51dbd529e251817f06f2025c13d828b05a623241628edf1fc649747f352e188660284397911124693c6e3979111246a3c6a95cc2bb0c3e09ea78dc0971eea128c1bc88e50a123dc492e8f73096a3d2a3d3c17f0126086a08ec3a92571035606a805900c2439408e40d58e1e529406a8f1a8867098404b80951cd210cc73e817300861e9c74782c501421cbc3b191110f4a061c104824305cd1e9e04a84331cfa010c0b9826101420bec39787630316128c1c58379012a0bdc74d858f096a3b32219c095012e39a42198e8f04e2396c13080d1294e02843958fa101e2055476383f11d351a1617b82f1119110ce04a8bef012e39a45f5826107020b14a548ecd013e4b843938005001e05dc869920b025a19f434386850d0210c42198ec71d921e9c8fa87f70f16123c49654a9812a025c7348261295219ec90580451d3552a6a55838b06f252a42c754ab812a128c6bb8e9aa953025404b8e69058a09841c58379034e161c04f872f22221e949c082e71d9e0c842e08ed0a4170b1405082eb24161cb2a53c0410086396c1388e7ca94b040406994a386d202baa50c0930336086aa4fc0432365527618982d2a9370024a294343821e0d0c63754998dea43caa4bc6c908fd46568ca921aa92b10ac1628cab0ea64e02a49d3a70fa1524619086830de14d669ac885aa91f0924156824aa91b05cc87a524f874601640f4924e8d4f1a9c300548b886e0ecc23f54898642205aa43c1e10491034e06981010251507602d941ca90b01d401a547fa4be08b4a3f53f3a8a643549f95403875a500aa41c2272903514ca3fd32b049151f61138248a8bb0c84a2e53818a964e02a3dd33b07a1518e02f946310b551e60ec9128a8ef152c0b9859b28da082aa39d47301614876162854b243932166428456a8eb1b945875057802e415aa39c739104a167296dc03d25b551c6372859ca8df0e9ca18546d8ee6209aa35c3b106aa51a6037834ca8cf127427b5465874601641e69463a6760212927c3cd26761d6287cc05f21f2493c90d5461845a517e892809ea8bb1a0c174545ba222083aa2cc2710359515e0f681790359515606b80fca8a7089c05854518996130c30051b1a36248aaa27c485073e0f3aa26c3a1073e40829a5c3752695512e1b283b106c15126343853f2389511e0df9445892a1392a21c3c300ea13c41a6532f807e1f4c3e887d50f6e1f04391932f066951061d083cea74f0ea49d3543f86a60f5aa1ec54520d9152629f854924d550ee2a8839326c6327c1c6485590aa1af29f7d3db27dd50e62638397042e497295cc06521aa1f0495c80b0a86f02ac2b05435807e0ccaa19c045066548de24a84ad0a8648dc41953a78f824e9c203847aa863017c19e542f844e449aa16c3330e96114a99cc4c70b1144b6286912ca4ab115c3f6d2550fd928f6221841301c20f9a1fdc69f0b110fde21b933885030fec2ee83f682430aa451e411982420a0408c542b8556191296ec07725b950a60209427813650968d7885aa847497c8515421858a29d2a0fc05907461c9c39590d50e4602c4057808527fe040418781bd05664542a0ec05d0f19506e1ce939a803b00bc00e80fc902b015440a81b4a833029c11047d78fae0f2a8f8c32b23e1505e03a83bd069548568df9214a82b191c400883aa827005c9715411a2ca09a2a07d3350799503602a80fd281700bc0d9531386024c4aa04c3a9274d501e1168248a80b0e8c1e5540382ce483276fcfe5096a3f2a751c6090c893a0e7518e771d0612b47424ea39d4612c425a8ede9d473a8c2578ea0a4930164924808493eb059c16289f48ea3034402087510259299e27585b7047201d420e835094cb29945448a7105be29f2532ca6514ea) (ReplayFast.packedGroup 6 0x12404d52538096494a9d4c03d24a5495e03b9256a3330c9c8cc5225809248929c9c04f28a921a61558868a7170144a2b537b87524ea29bcc505288d4d1630e93c4a64f0aac9bd430d861a4de241ac5051069416e82d83348aaf0f0418b80b68983155c26049bd8c7a26f28adc61b22b54c661bf858ca6134aac1e652f98e121c7c04251cba39606ba970c32b07194a462a59290a5bf10f48f850e3813a438c10752aba36e0cd294bc72f0a96516a948c25304aa083a933c04524ce438c04e525984ae094c92c528b84ae09540229345272d45ce8b985b2a4eb0154a2c5197808a465c915526784a60954984471787460c9c12b825500b200fc1e687170fb5491e02f93fea32b0e74a18510380ca0ea48ca9102a46708b4894522d89b6142a905c3b9071946be3e890d50fa61db41139193a64e514a8b2d0f10ec21dba8a3cc43010d44de1f493d4a19705cc25890caa2170e347d1c32d1f4541461da9050a1cb07a447c911ea1bb085c2c750c786d20f2a78dd43710b53b7e01e8cb583c2518a653c61d0ca131ae08e871e98434a5c6534c13865210941d28792982303e40d749c189b250c23ebc455073e44643eb49af83ca00f4a3249a5a2160cd24c8c1e100b200f449bc90d010924c60f09464925b49e408d490d8e3e4354390876d25ad241611390dc91f34c643df48f1884a4be2476c32718d50636923818c85eb0bd494845bb87720efc27b45b58b760dfc2da48e590d24594427436f858a152c1b748af865601e491645b1899a0e4c20145ab8b5616c41c647b18cba1ec45a448a78c0e1424449c2b50c85223e15b8ea2910f041408d4885862608e2440c61104cd21e6158860505c2198419187b18f621a22439c52d226921a6305826490c3189413d485f8c1650aa426c6190ca120f604b949c905f0c5c36a47af8cba1af23d3c3130b7108c60158019259e44d40d94127812a3b3c0938d850f4e024c71a800101421cbc04b8f750e4e032c83483a30016444411890d500c601846648cc5004208f411388f111ea02cc1538869050e1c649c347a7824e36140498e352462435404a8ecf28a60e8c0659068824f049c6648cc5012e3dd404a8ecf012638d4010803900b2028439787272222435411e822728a623c49f190e5118247ec0b2816102ea3f9c47a82fd054e24143c786eb2465049e44780951d9e025c7ba81672132024c71a802107120e0423f89170f1621cc49682c5024e3f9c0a681551e56424407593b08d0b14642d942e785ce249a175c16711090b9e48682e5126d00861c58379012e024c04a8261004236bc6e8868505ba0b14113820d0f420b9c17583210cf638dc3d382bb0c3e195c95c827d029e38b43438e330b96131c2c347a78e021c1c3c5917111e5083689090d3041a08241b6800f02591a1604980211bea0bdc43288cd055e1a1418082fb11d20354472861f0576195436c83230f52214404b8dd1029a370406880951b5e089c460823d0b26464447686c5277e38ba3cecdf50e8b0b14498470f875e4b7c91a4665875e51ca219d33f2591049604e872f0902451206ac6051079033e1ee83fc80430084332870f05ee033c0929147115d033e01086650e1e229c4438861055e22040808433019e047c38c87af06461d1406a80050f4e027a3a2c097182249d478d40cf8042199438788a7110e220406788608e1f0bdca5046658cca008444d466591a2464c46f44a780720bce02c928b010905b631586b4819f0abc0808433012e00e402c80a1019e0354393825502ea304c86a82870eb605b41d69452859b0ae431481a104fd049636c92cf22d500860ec8021024a024c04a8965127a090c47c88d1047a0bdc2e18220824b07640108433012e02541ea88791296090c93b88ff047a049401c81e901aa3d541a98f70804310cc93b8020845f216c094d1af013d008600c8021012602540668129012108162518d768253024c04a80cd0866025c04f872f0e4e1ca48df911121aa1f4c9ee8f6120563fec02280cf044e002c12580b101aa0d5c0b991fb10ca4ef47d382151fb904961c583790126237c43c82f70566086c11089911296224c0bf81a7270e090c4438587134a1d043a288ff05e621443b48931272626bc2d789c1226e199423686bc82070d4c86340d5819e05d421980cf01421c9c86a90d30016003c06a8165059a0abc08190eb04aa0e240929453075e04a43c787ad045d04a665a8129199d049621980cf01421c9c86a90d30016003c06a8165024a0b3410282c505ee30f2102c0cf04aa10cc050872721aa434c005800f01aa040c0b28125059a0abc04980950f1a1d0408f807d040a497c87080cd05ee0b141bc809307023f9c7ea82210b8645aca1f83558c3e129a166c0a10e4e4354869800b001e04b41b494528253211c6644125819e0284393843321d6434c0078175055e040c12a8125119204b43c582f3086a23b447486310dbe1e3c42a4125855e10cc050872721aa033c87588d7024a04a4117c2c5064504a600587af0ff2124410293fc824b1b6437586ed11d2239431292aa81ab528c09440cf81421cac39390d50e5e444421980d506aa219442f8edf05ba0bec34288e9119a094c1808661055e033c081812500b2018c117826b04e62334157811f0e821c643c687af0c5e0c8c42688e4845f040c1578c21105d)) (q (ReplayFast.packedGroup 6 0x2da666c4eb078650f4a6291d92472089411a824b0dd63334a949092aa9740e4aa1c15501114296162820c99870f0c02280bf2a5e40fc03a950d2a8613ac03a8cc3197e0f0ca629523247208d48529529013a423c394954789165272a9fd53f0cc20114aa388531ec60e8484f5547aa7e551c3305549838e255aaa3c045214655161d08f62aa7f19841e180452a7e02744298f6327aa509c394839f23be40f43e9909500ea0f4405f952308a20d94846834d086e16bc23f553faa7e4272aa1d0972a830e7c7b1553f817e360ca97903f238347048ec511da13a12c47dd48f18a7e44721fcc7c128624e6c1ec810502361d043a1880722861f74271883111e20fe2a8ac4b300be1f041b5836d27360f64a8a553d8cfe4712a78d4f10105499e1d29266a1f307a487c553b813a433497d5539865e05ec01a553784b203f2a9ac62109a94f8635e93e1091d547e1d0951eaa670b84125454980ae548a2a3c5470a9154c628b85d4aa5f0114a13466181761982a96c3ab24cd19863308e1eaa5710dc41b552989d6130421b8419082611fc36585a92a4f1804264864caa4b0b149c05523878202daa90c5a90b5e14d2330c0bb0cc1547e29f859aa9f349e43a5845588560fc422a54aba406120aa1ec63d0c7211f2a00c2290a9605cc91e53ef89b626c289dc4b129552f263e388208cc319841d08e352a3619841ce839f1c662f247088e2f1c5a50f471894f909d6120491c87d91c6e416e24583d0979319841d08e352a3619841ce839f073638cc708937100fa01d4a8694ad1c5e531421b84130832476423f8225046a16a42d786cb069a416c1b284a32a3d1986a8d803f1c660f343e987d90fa2469c3b687b7237e2094a1a83350c2612943308bc91c660f343e893ef08ca0c9c89d813b2801533e09d8dd0a7df164c5e4951b007e38cc1e687d3234e4fbca6794f99c5e38c471684eb247238dc33f9144a99f00fc3e987b7066a50d43ea87230fa21f048ae8e10979338cca678bc88cc30c9c5de8bc10cc238d2a67c3cd0fa20c9c0a09401a99e37425e4ce332a3600fc1e687d30f6e0cd425294350c261f6441291bf0eda469c3e883272802548ca9094f917920ef421b91d908fe089435b90851c6953e670a8e1b078210dc29f94f9016d548e03a8e10aa43546c71983cd280200fc3e987b7066a128c9b88e111c5e01f41e1950d295a10dca6284130832476423f82350d9616a42d7834d2a3e0d92326c2a3036e1932a8fcbbf1bc60a8c0db84c10c9b193429a54018fa21f049cd94011c5d457602f803f22ba02125e4cbc92a12390aa8ec105106145769cd833d248e04148ae551b817e33c2a00c40723d544ee6e08e2f1c5a49e42429400815702ac2b34565866a44ec2b248f18a7e23c2a8cd0f50ed653d23aec75d0ff9545e1129304aa2b0c9c3e08793246e0cf298dc53f074e1e4a4d2c03f222e12d40f087bf134a1c9498d50ed87de0fac8765513a37e53d2a88c08503b25032a87d30f0fa553062a294c08ceb19d416c550d86960d442758364aa1713d41a85509a52219828aec83122ba20d2a83c365146d54160f08fbaaa070764a31550182f61282a7fc4d9069953e6a7c847ea9fb1a1ca7dc53f0ac553e635b82250b3953de3658678a9eb08a412554f3805e06d2a78c0e90e114a5624a929509c553be453922390162102330c53f04524e043c985630496523c2ce866105c20f6c9118b48901320b44048834a9db07640d854eb9e3249e483054e98d6e16f2a73c2f70365539621593b2a97b52f41e4505b8a8a43a482d94e390260014a70d12126090dbe218836ea9bf037401a516da2da07aaa6ec25904ba06caa6dc04927dd53661e694d7a3c20922a6ac50916bd534e12c825d0bda17f426681b2a36f46dc92954d183e607b415154cf8a8a499a3b3c78d0ece07aa90dc7c1243553362a29244a99312b42a294c9000a416a9b8d117009612d489c937120b5532e29f905aa9934bec9079304a5bf152c96f54c7805e06b2a62c23723b152b61de94aca987120487454c18d02158aa5fc2290b394d3629f934c89db15142765315864e4c52a5ed3b30fa106de0f781b6a977037409c44eda97652d20ebc4ed03ad52de11494b6a977483c92254b9a34e1ddaa5bd2e7241e4bf2a5ac4b50ac14b7e114859a872b0e5496f54b3903e204a034c09500d201448e352eb83564baa953c01b254d52c612c825d036952be1ba83870b1952b631d863d00ea0d429cfc3f1273e49e294bc045058a4a5c0504d99890a122c6cc4caf995e0fc460254ab82e62692a54c63b06a14b9e0b992e6a56b0e4c95a54a78726161c1c38462a6330dc498c54a5874e4e6a933c4310f25438e9338beb0186322c022809d0e521f4c871836b07994a662239298a9471ca4a2d54a1a36e0f42a4ec7d307a1438e1298255008a438aa4dc37528e70e1c2c7545b8fa6513a3edc7730fb551661b2834ca8af007c01981aca8ab09ac0d7544786e20dfc2c7543f827e0b6aa1bc35106c14d2631d9348a3df0eac8f7542b8c42134a955c0452556216a9ffc33527c746dca2753c584e206ba4d2c04b13491ec636f87b0a63f0eb498f51b9874646e2387c2330e1d21e63748878a59b10c496653758c0a4dd2991c06526454efe1d09350a4730efc91c48e585562392655c42b195508c68958230a77b) (q (ReplayFast.packedGroup 6 0x30dc2df8263144956ce2c995a9073a0f343e890d5030249a405d8b7a83030e741e687d30f6e0ccc19a86130faa1c8c3e887c1064e017ca3191952736491c159915d106a06fc206880d252a1c640c094f1023556c65bc8bb7196a2eaaa81d5a9197e32bc2c9817f2a06085c5bc8ba7176e518c42d81dd0fa61f443db87c1286a0cd48ca83f32529540e12c95b1098e50e40d78b792a062edaad8c2950512097412c8201179a014c0d64caf995e56be022942718e532be022809d0e5644e45c8943523fa32bc2df8cb8995f154414a8293195e2fc411c9218995f32e404a83bb0656154414984eb265616cca1d8caeab5b07848945485812a097412f832b290956ae2a8839326c556a6ad480bf17d956a6062955f177d569e27d85b6ab4b010c7b155a38eea0922ad0c17303c21dae87a82290ed60922acfc1e1183d56763e987d10e5243548dc559b8452566aacbc21505fd4cae14a82930bfe0a5cacb4245a6560912acdc22717e9566602c9452ab2f13ac9868a668e7b0854263873cab2b247c16f893289db089c27653f7844e4fdaac9d0cf2999564601d81e928c5563e39a91a721d156365d081e1185d562e5c581e118314d661139358ab130db422c404d812601320c5c173008e062a026c04d2485561e1c992d0a487097412f832b2485561612d82592b0a561c58182df15e5561e12d825905c20b9456e558584b6096456f8af905c62c8294bc04501424a5c393800f21a632aa262c4c52569560e9af90cda19a07e2ac0c00d276555fe34787070e06193c36482a2aafb19ec8e2557b8c521802abcc7412286103aaa6c0392a894fa6a7287d0a437553447880012436204a876c4c527d13c6e29f8f1a988700e40418c432455042608490eca60b00149825577918e060c46d418b84c6062aabad5751b7a011c6ee557580860104776557380a2378aa15c32f06e60e142c6942b0b1548b6258922caae3012c6f1556f9b8249e4716556d87420e7c7214cdf99ba337c151517b8bd645ea3f0c1050fc1452e09c813f05a91a9e0c18fb88d2b1a5435345ef8bde452aab5cb4d168e141c51d420f86da083aab4c39d0795559e34e94a6a5df4bbc3e9544b874646d2970d44b25c20d828a8d25f213106f6159805923ee02bc0de9150aacb18643574d919b3236242448d9086d30da41b58730aac312248da47ed808a1fb4ab055638e92046aab0c68324212f9e5f28be70c01430625190c0aabf01148fe51938a96464aaaed1e7008a507a8a8c101061e4542aadc43f090555661ab834aa943528419a55578d520e4c2c755558be20ff2aa9d2cf0caa186c0d9553784be54da8c9c0452325554612c825d0359553e7d491991de1487e65382be804b0154a6e802500e2487a0ebc07303ad553629f88ecaa9719ec2cc5543aa3e2094a9fc7d926b554a61cf8fd2aa2f12241e4474f8e9e159aa8ac82b036554468508d8726fe410aa86d11908b154268cc908c973b2e745cd82a2aa0b4b7420c8350a9d7109422954c3896a12b47dc52d386a64b4a9e9d2cf03654e6634091c4a5e3128c96252d5896a3ee2909c6370c721c128fec3a31ec51d3e022874ea3af41841f88f18a3270ebc8a3c2330383070404e4fada53204e2648c09d0e5e1c9c88890d52325321e9cc83cc8cfb1fec8b187028993132431281ae841b0b1410692708cc31ca49cb4599808a118c1f493d28b2f18c4319859687f3348c1f88d8e82eb0e3c6434163a95a31da083c38f25e102260839067017e041c0448d6f134a3e9a044c661017e041c0228599078632446478c8d191635bc8f38d7727aa214c397872b0966129483291110e4644e40448f1929d60fb41fc80752a1a19f483181411ec2484c21881630ea247641129305001605d4041811525a919f603a83c3298a3eb4a9143f99ade479c395913929d61c8c39393d51aee322c6478593064e40ac7ab81dd2a2a0fe4831926702823d821fcd1e70e5644e4a7591eb080e19f2044cd6f23ce1cbc888885320ca4f541f48d770946323464883c3012a0154044832b00ea54341fc89bd006a05c4a8b80b687f301d4a6284192a464bd40db826d2819022607291e70e561c8c9ea83e91aee129425984a30e4e214c022832720563d5c02f81e703ba020ca88808907f13eb611a95288cfb011404e872b227253ac39387c12056550c9cd408984e202222ccc661017e041c6b790690a7e479c39784810ac607e425284b30e5644e439387c1222220948df8c8f064e4f547d68f1929d60fb42cc9063075654222ccc53f1916323c1e0843723d6055423f84071fba1adca52867d20561f248ec880b044a09249bc85989f5b14fc0a79061239a05347ee4f6f83c2451c9af4ccd9f5a4dfc7cc4cc3a9861cba083ccc32a7e19840838045199a02749b88f63284e1cbc3948f9b073e477c8df87d300ea13ac7db83d12a4648e411291d71f7d33360228fbb1ec6509c1cf903f017e425c03a8d832a4654141129128998754fc3308cc3020f0114054809d1ec64f54a13872f0e4e1ca41b483a1073e46fc86987d321463314664904121320f448ef8075017e1144a918d85212208940aa824b291e09247f3814105c20c6c0ee81071ee9330e0228cc3013a3d8c9ea94270e5e1ca41cf91df237e44443e983d108a20f0c05f954b00ea5434666908b028205547b78fe123fa) (ReplayFast.packedGroup 6 0x20eaaf1d5f32bc634f2af9c1e303c2362a8e9c4b5095e405a590d1d320192bce57982df16412dae2fd85f50891293e19595f2949b2dac5268503149d2dae284850716d557ce1d8838cabe33fa41628f7cabdf0a6414581fa8257059c113812aa807514c12287350ebe1db40c382df041149260b39248a1cb00fc872476583121d94874510ba6224cfcab445698d2215a4351910aa1a34aec8689402abdb0ecc1eb5583896a560a2afc425075a157a3a9c237217d04ae095875304114ea69e587210f6e4ea2af5c2b910c113e628984f89bd7096415c82a296eb0f5c0664a1186060c045084b719bd62dc45ba8b2aa5f30ca402f92f8abd31c8404255e78fa6216aae2d5c52bcb0784af1c1e91f7157166a681e31a694b5696a8fce9bd71adcae241ef8dc637aa0ebc1ef03ad4b4e2e392d2a4cf0ca49334395812e0e5243cc30110f14ace19492b2a1b30ebc86c558b8986562a134c61704d157860279536ab7b0e5cade52ed887e4bb2aefc61d019d4bce1e091da821b04349794ca188de3282533c3bb14cd4f1e2ae93c6a46f12cc91b434fa5ba0d3aaeec66f0719576e19983352bb30fbc94a55d78d7e16ca950c0650d8a0efc2dc85b3044a1364950531b86524c6a482c001000a24128dbd1b70799131601e81e1010912fe25f84c48e970cd43a58456ab1705ec278958aa79b07849e655d5842e162aae9d173047157462d99173193d573e11691d086ff0dfc2c355cd86a64142985c3af261544b62d2912cab970a2c11c55c98d6e11d2ae3c4db0a7e0e9c2cd54e7a9ce06c2adac5a9062e1b422f2c5e52b6a534288ed4c3223957165b895c516eb1b8c5ba55c58db62ca25bac6e916e937ae36d86e1164117fe14b85ff083937a66f484ad096237aa122c227048a514aae1c08525b306f496c4497892e49aaa78c03b29e132461138c90ab830224066520b8886025c195920aab7f43548805317887e11041c383bf0d8a17049f6858b0b661a5c98b55bd843256ee34f93ec87ef0e4c1fb449f839e127c27d4269855203ac13455b98a3e44aa404c633092a2022aaac39107aa16322f2c5e52aa956d62ff85ed07f956c602a8271036956bead79093090a41aaad7c48709124182ad4d09b20c6122c845558b8aa61282a83c05f073a4cbc1e65503a0b63fa2a13d101267e0f42971c05125c602429a9c05103620ae4a68806d29bd4cae1c9869d27d91dce1f1810d01c51d5630e86548e631d543b98730a477010c8fe5217a6a646525e3c075077a0d322a4c1e10a91028e14a8289178e028c263820088df11bc62a4c79a6b61f4c7b1876d186f001487a4c2b874647da5ffc5ed0bfe013c1fe95369733110c5c5c25b04be04e2512c3bf23d1028e12e8259014524de14a828904022f1c5e640a3842e028c0da454980b224da237d5a9197e11bc2a48b8b144a2ffc5c14a25971628942518549007e052c19a8b990e222eaa5c5ca250946152414a829305120a5c02a84c7173a0804ada8bc7290a2f349558c7c944b0a54144825d04b230ac02a8c27036a07641008217144a2de4022809d0e5e46fc124822504522e8495694271715289601f946328ca30dc5f28bb72a524a6c5128c7900ae0894a914c37852a0a4ca428239255a566c5124c2b8a9217b414a828903f630dc6158b83007e052c5d58f63284e0e6c1d08c19185e15442df84eb2656436e32a8534986f15245ffc04b02962e665cc8f63284e47f404e836b07420e7c3979111248a08945ff8c3723b22fc25ffcbff18f2562c5c5952300ae4a6a61bd2ad23b22fd25cccb792b6207845129465044a47645d24549852a0a2428082010a922e646138c3702962de45d589af174930de02291fd258e2f6a613c25d04b201540d94b998a920a54144850104020f1c2fe85ed09a62f1c0664549852a0a242808201078e097412d82590176152402a81ad0366521410a85770b020d7c5748afd169e0b8c5d6952f186d152628085fd0bda134c5cc8bab170607a48939529253608942a48c2697330a54144850104020f1c25881e32a0d11bead48cbf08de0a54144850104022e645e395030176436c89dc1e32275436e5c18bdb195f07a4a324bc784ba0964029821703592e66a818b99178e2f545bc935503d22edca328caf17492f1e5cc95032b5e3d8c8fe8caf07422fd25cccbc7173256bc1e391d901992e662a89503052a0a4c1128239012a449c5be9199172a56bc7b1839306560e7c9b18b98978f540c5bc81e928c651945db8ba500ea42fc1128a2584921ddc3bc91bf0eda1c8c3ec8085079a002c86d446fab52289491d95a9197e289490b9503017656e4ad78295052608ec193825d04b22f545bc8bcd176e0e849ad84c70452152ca3187d30fb21f443e381d9104a1f040d9859d294a005c2379523178d56e6a8195af2b61485e90b80bb24772e4491d95b7a7e62fd291dc3a126b61f4486a923b17d9485e657921717aa2de45d295b3a6b64cfc92f5217aa0655148fe8bf4995f0a54149823b23b12896ad49503197e32bc51295b3177e154414a8293017608e490b95b597e24fce1d1805927e556ce2a8829505260a2414b8b9d16f216fc90c80bb0471540e01f804916f92896ad48cbf195e540cad8815114492ffe5c5958b28ca2f92512d5a9197e32bca8195b105120a540fd82592b6631f460c8bff2b16))))) (q (q (q (ReplayFast.packedGroup 6 0x82e10580a50bf217b4646846f0aba1e1416e824702fe172411181530d6623cc51188f31469172612d8259140a280c16f8a06848f11bc2ae8247185e319c04485c917aa014c05395508b93566ca2f424785ba11bc2ae829505260e8429f85c90452091c5d887ad0112520412080571402228444f93df238d091e16e855d0bf217b40a986b311e6091c3bb91a71936158461284a32c6d1726237809f0e5e12048df85630b9209323d6d63317491e1623787850452157463380892b351e16237855d052a0a4c3c28c47186602241208bdd140251840538bac8f0b28dc36c8295052608ec12d8259142628045088a0f054e0bf41918a1d0f5a18443c28264946f11bc2ae8295052605fc51b81510476087c5004a37a25211bc14a829305120a5c6238bad0742054c09e8c41181a10ac98a8c32945f05fc10e4a2980ca0ea411694809447096c12c8a2305c628a2479c25b04b228bc2e4c25b04b20b841728a20841702942fc829505261b442eb855d08de3294654823b0452082c5008c1d042a28dc7ee420b814a0a541498229291a08ec5008a1f224215ec3ba8a1d0dbe091a052c0a50b861574237820b11e6028c60e963b017600f42a48be8814b23cc10592ab052a0a240528ca12c76335c2e48201184207a463f8b9b185a328405e803d0a922fca5cdcce1052a0a4c12e825900a606b4a42821304722fcc1138fe5146f0c8450940a591e6082c95582950512080466180a51736327405d8bf100b20e8c51b9639290528deb1b84a3141743a48d49452814b330c47992ab04160a2414a8201014a014ca6940a585120a5410096390bda17f42678a3701260d7c9e1832b141602948e3948500ae4dcc8b493f7171d45a69fa90e528ca313a51bd3c3146d330e064820a98430a5419c82890bda194c10085fd052a13ec2f683d5099a28e2479c0c5041730845f692ab19864d745df8227041632744798c6d00ca0ea493494810e6a45a4394876d19424c1404e48f3a5563084661935d177e082c14a8293047223ca105c22708de0e8c2a28c91000a000410594b9a19e4ff2479cc9d044e096c8e88c1d00a2490c04b88c111e6303c1628fdd042a328448284ad189d4d766618c2126ba2eec5bc93f317494d766618c2125564d74237963b193a58c4893535d99863084955935d193a58c48938b8ea6bb4aac610935d17362fc401c9634a6bb4aac610935d16f658f4482535da3ce00e4927872f1ec6590c240935c9987032c6614cdb813a4d7c0228c16998717242e18c212556330c5e98cd72c7650bc5f94cc399b6330c5bc8b7b120b43a4409881d21aa448490489050139330ea5c8cc3174952e6a5c8bcd1987330c8f354b983d2089c87494b90491336eb218cdb2c7b0a541498289052e2e742568b8699b758f45e691e70e5e12042a28cdaac872fc42568be099b7158cb1e8cdb24821a046688155188958f6256942f17613086955963d0aba170c2378c9d177602fcb1d80392c8601d46108c6cac87157423796431775591e3bb96458eda4912b21d1272c83089485f51698aba11bc12e825903b2078c60e805122d206b2b1ed2ab018602fcb1e80891762563c8e08b86ac7f08948ec563d8112318ab1dc46f171e170c5cf5639abca0a541498289052e2e740f18b82ac6f014ca6e52ab8b7e171c95596372c7202ec5f685bf0b8e32848d7c3a3235e0f32b1cc5c7191958deac980ccac6b0e8c648559381123152ac7cb871762313c42e8c4aa55716fc2e38ca12b26031405f805103ee5374251937f2b1e58c41138be5174a4aac5f0558fab1e2eec6368be9189e01141d48c90ab1f563c5db8be51896151402283a30381563e1ce958f2a5e0f348d78ba4ab1f2f84ac790e0ab2703149bf85bf0b8e564c65080bf013e1cbc393911121aa2fb49348c19044e5332ac9cca1176e2eacb199593174958ce0448bb0ab27089cac99268ac63089c5f4562f80b20e8c04e92d9253558b623b8c9eac571b6c5b14711865e0e1426984d50b9658aa19bc0450e220cdab15c3730b1a13523eec6712211177e028962a87eb210441d88030fba12f42ef83f483fb0ee41af41c5838a07f2b15c1ed2c390e2e1bc838b0b1d51ce1b983850b1d511ea23961f28e611fa9f0c65d08da0c449f047af88da0c443d74b418a0213ec51c482990522d02b14c3970b0d589e0bd8600ac4b002c91e5623890a580ab10c6e72125587e1b8837508fd56be7f48fe109123f72ad4d5af2b51542e03c83bb2a1558760bc81b0a28f0ebc29f91468dfb18dc31c86fc968f131c29d481b968e206c7f24b478d061a0480c482990522d1a528ca511375586e2458fde96db14245534a518a1222da526ca4d14a22db2a13c485284d586629f91cc83930d0490141c583920712b0bc03f075a129c8cc809b25b31cac391872721aa00e496c5615884a12149d856138ae21ac2b08c5a90475583e2ac838cac1b16948ec560b8f26108c23d5609842e06c2b03d17326d14b0e01f92c323cd5816328912b0c32161ab01c3a3235e0f3a92cc09f0aba0f1c393872b21a644e492c8c3d2c06352401c8fcb011250d41f8941f1d1d580e7e580bf2abe3a3ab00c2330cc957fe0cd95ea838b071401a55fd937a106c1f08138abf719bc36755f9a26e0fda9d8c3f1276157de2e19364a21f02541e1910eabeb433404f5301a602) (ReplayFast.packedGroup 6 0x1b443298bf92b36287c50d86e11429174628682470a72140414a8293014a090410585ed05120a5c3d681e900b2242466f85cf0ca6566c2e847ad8a1a091c29c8501052a0a4c0528241041617b41448ba1173e08b42e9c5cf0ca617461ea8a108a1b091c29c8501014a14342e885d3174258f45bc85f38a7e1584409881d21aa482488080010139174e0f4805912122f54acd91268ba32fd45bd9643174a43348f3450d848e14e428080a50aba01ec14a8293048217f42f6850d099a58da286c501014a58e428685d1095e30bc9fc89088ba302942ae85010bda17f426796392b36285a286cbf516f614fc8368be0848f2fb410580a5052a17f427f85f30b9a143426c807b048e01343c2852319ba089c61683af28ed148e05285d117aa30bc63384b50a45174611683af0a7e166c4108729234e336c5d592fd1761091e10580a50be6173428684d900f6091c5d08b9f045a0ebc29f859b143a20845bc91a72c6e227c5c14247852617e4052820b0be6174436885cd00f60a5414482970ba6337c671824717aa479c39390d50e5e1204acd8545140247da123c5f30526173414b82950512337c28696372b1a30bc9fa824718cd14e603d820b014a0a541498289052e1eb429c85d10b9e33645f88b9d19ae08b41d7925f00b2520439a87392c721ca48d391bf0496479c5e6963700a6128caa88567233a084c1708c448a73082c1ea85388ba701641168909141e092c0f089368a731eb403d820b014a17b414485d317ea2fc45bd85cd17e614fc0648ba50072027439784810ac2128c32a85388ba70294acd87ad014a082c2e98ba1143a03245bc4a1da3262e1a2e9c7ad00f6029410585d30b9a283c125824903c2331c49bd25f0e6a1ce439491a7104a479c49b80c9175524de49b853f21b228745eb8f132c6d287636f94fa926f33845e9832100a63f9410995508ba701640528cd90ba62424b1c89372326318a507c059052617e4368829505120a5c3bb8775234e435492f80b119be338c1b58a01875a490466a948b19a51eb6065820a8a4702944828cdd2326403a03dc20b014a1eb4144829500f60804a3581d9052609042f68a010b9e469450785232b3628465648a55159a15dc2818ac6941f0f541054a01814a082c0ec807b05120a5410087ad28d6148c5088a0f140223c490d881d17ca1dc4a034a11852a0a4c144829719be319c2568d77018e2f52291ccd917e228a463e407b814a076410585f90bda0a541498289052e148c29685d10b9a1b4450881f700f6337c6718ba1143a1ab462383210d022cbc0f78b2c943b28745118bd4943b014c10994b080f7029410587ad0a4614b429785d10b9a284412c807b07620d349c1805703ee0a4c2fc86d103b224245bd8a1d04262e94511d59b224a479a50ecbf917e617e42f686ad17ba0c843409585165e1b845964909845a0ebca40407b83b2082c2e680a50a4614b42e88a1103ee280429f82950526090414b807b0bf21b44acd81d904921ddc39491a70ac6032450e819d144628d4484890b238d28d636d86dd15a5288e5eb91e71745287612e8259036a297c53180370db602745eb4a11852a0a2406581fa941f2f845148c4a94032fcc5148c7e8f5b145c2f9420b991a082c0ec80a5052a0a24237855d0bae1754a98852f0f5a07ec5078a01178e157404480bb2b1d28065008a1118ce2f841d0822d14270164a404a0197422dec1168a012b45284601f8a1128ca015c9fd8bd9069a0cac02a8381238d283e052820b08de15742eb85d52a62148c29787ad052a0a240fd81d9141e014c05394b094230214a32872317ea1f549ad4a0f941e2f1c5088b79174a00eca324a11808248ac39587232a8a2e849e58bf4941f563c50780492a5e55146414a0f96f22edc01d9462940f12040fc47ad83b207dc50386d9017e0314237824f0f5a2e945d88bab01664bf23d6c46f049e336c3978727090246fc41294fb11e61eb2503cc2f140e010c0628bd4940f319c2378247896a1d92105c0a5048e3234237855d0bae1b641058a07141e02246334a0f88de2fd41d180c517aa01046484a07940e11bc1278a1321aa207c507804d26b61f4c3ec8729234e46fc91594fb11e62e92507c46f141e284402494cb09461e12509c7d126b528462378a0f296e2f6c8868c18941f2f848868c4a940f11bc2ae959281670e8429f8813103e165c40e877121aa08b486c91010166092ca4783072b0211c4163866310a923ce1d0853f0b2e435411690d9220202cc125948f0cba0c1cac08471058e21523d6cbdb25fa2f823c2c05129b9082e0528c8d048e082c3c287ad17422dec50088130e4e23cc9158b7891e711bc0fc84a311e658dc5c14a01a65211ba479c46f113f4bf45c347adab6e0784237954d26b61f4c3e891a721aa07e492f84a3174a58dc5ed4785814a3234123820b0f0a567c5c8478588de15740448c670f0a58dc02984a3290a3c6c625478588de15740448b87007602a4aa287ac8d670c841254247991a0294123814f02a6302c5d385c9813e1ca43e9935a848f3014237829505260a2414b82470296053409d8c41175a49646064247848e052c2378cd317aa15148e642478bf217b4237855d05ba1acc12d8259048e052c5e295f50946309c1118a64848f11bc29f8c9b10264734237814b02762ea4a7283271761)) (q (ReplayFast.packedGroup 6 0x2ccc30c8b550c1e1e2438c8781100e186c5a285eb01f62cd4901833926f22d2c2f4824316a213e456740fb820a048207bc65913c22c4c4fe861f15da1874599861916aa183c3c48719055203ac30d8b450202045c5a888730a2628fc5a5818303ba18cc50b407f838a03ec51f8b3d162627845a9826915da03dc42187190dda0c6c66b807f020227f203fc2b112e6047c08d803b0c5e01fc12a825304ae1c4c8888208838b2cf45898b5304d22bb407b884522be1bb4158832306060c045678aff15360bbc17a87011fd103ee1348aed01f6066c54d40fb84d22bb415c8b3d162627845a980f7108a457c42187190dda0ac407d82dd04f209ec430862b16aa1c045998451029e588207dc323050a0c0c08f8acf00fa2e0a07bcb13167a1bb4158897512e23a8c59986450c92181c2808b45110e28fc16682b9034203dc07d81c4910f0ac43228607168a19242838b51169644b4443426996a62c4c1348b3c967f029c10f426984d21bb4158885f108a457c59f89fc84d31bb416e82e505be2a6c5aa8aff0cda217c41d878316a2029c2bd822302fe27841348b3308c244fa66dc3a129790be617c95fe99b3181c3214cd784862c4a443c243159d0e9e1568495037e060c30a82650f021e1c4038803106a139425d82430a7e0e9c84294b30ac517769f8809e881f041444387410e92450c422840f0bba191266ad2dd06a1334e02c83a3290532a615b8ca899874b9405b488185522202654d1770c8d327699391750235324631d81d305453236290835a990716cc0e985b898ff2c345a782e115f931f624f84fb065e00d260cc67f09163062635c5510b7e16ca625c5cf0b15311e80c91d31f1d311619095189883172c34585868423184c96f84950976200c1084c3d844e324461cc545000a00048824c37844e4f020c4c04b03112ae693b8e9c956f2adc55c44338866513a617c55107260f0c9e78fa31db2443a616c4bf221d309610a858898430e8c8d94c19a3be46ca606cb5f16c21ba458e4c0b87460e847384c058b461c025fcc72929392fd641091ee801b435429f8793001a44025f9c1e324592dd61c78b7497e30784113912896d317341d8835326c92d9e04e90d722012c8e5b38b690dd22c8a1e4cba507912aee2b6857f07192ade55b8a890db62a1a55bc6e30dbe2ada55ccabb15161ba455c44bf88720e241be84be97cb1114a284bdd8d161a5c7d147c98d261a947d147bdac8e09222cbc03f0f7908463b6854b0452165c3e3859d07b6198c3e4825504a608425edc62504f92f66068842b07e249e43da87bb21a61cfc88c93a297af0a6414582008e9716342c5867b09461d2a5eac0450d524bc42c3418989620622317c62f03ba1e3441c81e90c91035618180d497a715441c885c32c09114e3dd913922321f5486384528faf121421287d6978f12148d84bc580de0d5c0484bb7844e47425cecb9d1f952eae3b6948c974f12148d94b9d974e2e747ef4ba7974e37d401f8bab2a823f825d6c365288517b69ea85ed1aed2eae9f98e8f174e37d45d5809523d610dc20386610f861f4c9ad8fe72b0e506c7ea4bab878e02225d4c7db26b52e9e9f980bb1d1d2e963e88ba1a1aa514a5cec03f187a30e45ce8e8f174237d48f39199283d2e865ce8e8f173e49e40a58efa973f0e8c9ed4b9d878e022405d8df523ce1ca43e9944f1fc20f0442d8fd523b24d6c1128fe70aa2449c7f185bf09d616cc362950297370f8423b84489707071c0fd4b7b8c0203847d64b2f88260d42596c3b3087e0e3256bc3e128a1207e022881e95ab0eb411686b90b3d2b4e1c89106959b01648724ac9844e532227ac07909ea0d32563c5c30b71298e26d8a5f845251da52dd35b252a465252ac44f29f5207e08e9270903b01649e5873322011dc61168813103a1204059881f0ee21f6486c824b146f1b94a204a358a8a326a514c05f18d60212511cc370139287e3439254943b0d94a0b4a1b8d26180250cc3bf0b8247a250bc251060a439c5074a1588a21b749f04a118dea4da2507c61105ca0992500c2bb0c3e472c95c493784d2455c0904909888211e2482c2fb22c11e6e30f879a84ff187c15d827e821f043c9f3489f8c3a1ad23e7d5fb230616323d6c3a3074236e22fec54b074e1f3a2f6c3e90946559a2e9c53f075e1f3a2e8c46f191901365dd804d18d914e62128523890a4952286c6c51ad1133e03a83bd28b112be1e091f4814b0294a7d42478a0a1a9a105d235219e497a063d0b523cd0296240953e80f701ec061820a80f70a5414980a50482082c2f68289052e091c29c85012b3612bc03d85d319bd01ee25780a5041601ec12385390a1a51ac2e8959b052a0a4c12080c7099e2edc8c98c4a899f14042f6828909b6286452d8cbf0b9e15dc3298ad50a122b5a063c20b018e1432257c0a5041601ec12385390a1a51ac2e8959b095e031c2ae85010bfa17b426788f1099a312c3c284db0a45133e409881d103e56fc90495c7000202745db44af852a0a4c12084af0f0a128c063890517a912be2ae85010bfa17b42678c2f03c612bc50b45d18416091c286946b0a7201ec14a8293014a09045f2959b014a2fd426d8a1914b6078c5ed8785094615dc5f995c725fe2082286c2470a72140403d829505260294120820b0bf217b4144850d0ba22fcc5bd85cf03d2) (q (ReplayFast.packedGroup 6 0x131c2b6857f040a316c62e862f076e0e34389caff02bd18be11f820518b631740288539868e014c42287aa876308fc26384a307621d2c1d88055098e128c29c8d771e0914e61d8834700aa014c01b84c70cf6128c3178713233214e480083d318c61eae00c856d003e15fc1c681fd0d161a7c11f805500a627f4a2847139aee3192317c3b1047e015402984c709462b3c389919718ca21721d8c1fd0d1608fc02a8053003e0064263856d0afe19ec2518bcd1c762f446e18e0728a20fc431784251c822cb456741fd847e01540298037098e19ec1d881fd179a38ec5e88dc31c0e392c1f88b451c82217456741fd868e131c1d8805300aa08fc3d5871300a2007c00c856d0afe19ec2518d77202e31947829027245607f439683b722320e34334921128a210fc80f47ab876208fc02a8051003e00dc00c84c70ada15fc2c085730cf6128c6c58d591a3e366c19a83f10f762d1488c8d93257a0ecc56741fd898e318c01b867b1d42026c39693432232409490881fd203d1d2e6bb90168763128c1d88d7712e10ec6567834707a62b3c2bf80190ada007c1c68423166225c43a5823f00a200dc33d87ab1aaa0ec46ab474b80a2131c2c0857309460814a1e874b10b925c6567823f098e16042b984a30dae25c4a1e885c92e3278411f897100aa014c6e08b3100a2014c01b867b07e22d143d58cf4968b1094243942c9663014c5988e3690bb007c00c856d0afe2172598c03709464b148094b13875a566257fc66b17c92b5e1cf9516959f0d1c02884c706c91b5e02986d7176128fe64191550b65217659683b30cd251421a3c347159d14e629c8dc31c0e39041f89225090a114a29cc85d0a72407a42ed197066a4f8c79a45bb8c7618dcab541fd83fa15b42b985bb077e16ca317d3a124490ec62439254868f08fc02a84c70ada15fc2c086210ae60ffc31786370cae581414782890d1651441a383b1151a1f768eb8ffa8763007c00c801b07ae2cb41be83b108420f9a1a3c5730afe15b4029805100aa08fc1ff862f098e581433d80370d3e1f7425183350f7e482451f834716251f768048d531c02217429c8fed2016482c0af462f80aa08fc1ff81a3098e15fc2b9956b15ae1f745988aff0c5e40222ddc63b003e006426184c70ada15fc2dd838d0cd22cd621f94508c5f1574237805100a6007c01b8019002e130c263856d0afe19ec6a98e0110ba14e47f6900b0b760e34317834a95ff014402a8053006e128c19a87bf24122bfc5894b3388825142589cdc123ce346a57fc3f100a2128c01b83350f7e482411f8053147f38b48f38d7c8fbb0ffc7fd90611e320d1e1f88b30847f130c2b981a3047e1f74567956b098e00642b6801f0afe18ec31084a300a6014456b8a3f1db20e342dd86910d3a1aa413d834695af0f5c1d883b528cd2b3e26384a3201a014c6bb8e309537089c75243478c760144029801b0986131c251834707ce28fca284347868e4e342104a3f8aba1e2211fc4a30ae618842c0857f0ada131c00c8051047e005c26192e106fa18bc76c863b286d22065588ab50dc22a92422c3d301990ede1db83bd06bd1f7634e84c70ada15fc2b996048b570c84542423f8d3a1aa412d823f108a2e145d18b810642508211fc43d25c107f6028801f0032131c2b6857f0b0215cc25185ab03fa0a4c4408a3f0d3a10f43ee823e947f014451f488180aa014c44082930cce014400f80190da608fcad58a3f8dae1d2e4228b868daf01540288053108a2de45be9197172907f62d586670c7201540288053003e006426184c70ada15fc310945103fa1b5c3ee8423088a220476c874a93c3014402984c71c0e1eac675497180a2014c2638cf30f5638ea3a5c053006e15b42bf85810ae6128c4b88d771c5a38bc71b84870e9525c602884c71aa61eac80648818d3e1a740af47dd871a47c41da835e8daf18e402a8053003627820fec6390fba2cb40fe838c8b5718e402a80530036130c3108573110228fc34f869d0dea16ac36b926d052625c22d5ca3f00a2014c2bf84a30aba4ed43c4857f1102199c31c84c30ada18842b985aa947f22043338639098615b42bf86210ae61b4c14985ab8b565142440c66700a2014c261856d0afe1884251855d147e0efc36686c52bee22043c4c46f0f1128fe2b6857f003e0064333863900a2014c00b8a3f047e0a4c2ab9451165a033251fc6c90d3a1a7c333805500a6006c0af8443229516ae31c805500a6006c2d589e1a30649b434f869d12e33eb40af45ab80aa0144029801f0032241c4b8869f0d3a16ac2d689fd071916ae4f085ab13fb11140af49e18b6e25ce1e180cc92e3199c00b88810ea60332483c3b52bed221e14c84fb22e51eae2c0857303461eaa440d369003e006431c86d10fba4d82422c07d05120a540518201108a1eac5e64845852a01f414482012586318c3d5c1e914191e265c78bbb2586313a389ccd118122f348cc8c628c5f18f43358ad68c1f0d5489e80fc89f30eb421290de859b04f471542858cce186437a86ac84f71184928427981d62202059c0b329f509a630d84cc84ab241c3748902838b1bdc11f4117812e01aca6f40fb8886496a07bc61f15da1874599861916aa278407b86d916260aa407582e50c1e1e243c187190f560a1408d40f793c22c4c07b82bd147e0a3c30f8aed0c3a) (ReplayFast.packedGroup 6 0x199ca158c5528a12bfe31c86671f4525865a88b790a022bfca39914d12c20f545aa4aff96a2082c2bd8b8316f22d442808aff17022d544b04a0f854e283a57fcaff042a2de410585c3168a0c8443989509707140c4c686e713552bfe2808b7903fe2d445c0808f12c32bfc4b04b8190e62de65a885010066007c5bc857b1702141428389a91056329c0d9850512f626ac1c18373131a118c0f184511f1d2e06280832b11562df61ea835a96f32d4446d850511392d462bb84d916a2140459889fc96ab0cac047835e96a725ac4b786db12e92d468ad85730aee2d4410544db8656313426d8c68953708a454d425584aa23da5a8c8eb11ce1b9c46c4b4b93c222f25a2c32b1f92136c7e84b31865e00cc00f9391165b186c2694aff8a0625aa567c507116d2b1e81282331d41280e1c28373230e194c30d858692ff25fc4da49fd91ce2374283889c93c322a437488b892ff26cc374894892ef24fc4b586e912dd25c645b8183123d24c64df89bb0dd22532494c2c51e9524964e186e31375245648c86e51249234e4e186df137d217602f932e8e2f0ea461e466580ca08b429f86648cbf4a1c9cb46498752514a31dc6250365152648882e31251124e46782df118d08ae31d829d054218e48ea4211a9de20d2105c20b04220cac24980c506ba259a105c21101760cac249901304163adc76280c51a22541c770803f073a2fdc1929463079a485c643930903b207843e987d10c263a248d387c112ee4e6c77185d707b24c3c8a285930cbe2022108c32b0926404c48a820b064a38ac70e8dbb073a02fc0448cf90aba00fca838e4b045605fc2a485bf079a321c9848e4d0fa608443ec4549922a124c809832b041636ec044822b1c3a38ac05f8cf92a0e392c263854903ba05fc01f855d073a0c944d383cd242e321c30987d30fb24a54108c8250421152648a849320260cac1058dbb1c3a38ac05f8cf9007e518a115d013122a0cac249820b1b7602fc67c803f1c56387465a8dee8417404c249832b0416140411580c506be1c5c2a481ff0c92078c45547178a02124c2ed89668c933ecc7d295071a85152610b88d284572454249832b1c564d6470e420b922a38dc809864904160dcc062854904561c5c01f8b9f066a128c42e8fc712e23ee242ec03f0066007c10b94ed28c91c5e6cf8d432872366a115c0c50c9208ac8d78d9c845721748098649041600fca3281dd03ce00fc5cf8333066a01941d1885b0e2e485c9b787d10faa18cc41a822b21aa1f04391915d101e489c906485d8a921924105832b20b23e9482f9439235e41722a4c9152026012c498854910b924c6324901326e2012c062897f126236724bfc0c502fe27f44bf89e093fb124c1958d9b06be57940ff88aa93c3404c02580c5041615246cf497fa026012c1c2837306f616fc08e87b5066a128c4b8c0a724b9192610589152026124c1c2837b065640dc7159083211203146bd803f0c923ecc91f81e1210e16fc5144649a026124c48a8e2b018a35ec01f832b206e49a439a87370f6e1c8c19a93cb0946076424989151c5600cc00f80a70361082e05490130926164c116897100fa00fc105925f019a207486a81d90fa24d6c3248fb312ee175c11e890092ef00cc00f84c72c1125c61d789150926217488690d50fa20f346bd80c51c5524564bf8971202624541d48fd292e3404c022801f00620cac4bb89711f4a3adc9af80bf0e5e1cac6b687630e464f540f08f6f098a0fa4005818704c203ac07e8f1692e325dc80984931da202fc044855d13c23ecc4b88d4293c3124c8098ed1017e4a34a978d7a92ef2454768897712ff0cac82149778926404c0449013017e361c2ae817f12e3541c9cb8d7727aa4a8c39387290c2607743e087d314b52456249906a91170fc49eb485d865638740628d6c908b078497c47ab86560d6a324c5d906560cbc27b903721064fbc844464192aa248c16f89388927404c064884506e600cc00f837b0656410c71b864109264b3c32483d7226614940d9928d1f7d192632080c91c6e21142e380c3214e479c9a18ed08c83032471b832b2086211494790a0892719240648e37108a14043d5864110861fe4249895f07aa2652249cccf1996124a3d5c96b07aa26ea320c6090c81124e1e384930922585c0618ed08c93211401f832b01961eac1e3838506f6256c4bc83610a02410c42e897f0c9222b429780c31da2207451490a68c930cac19682b50c92210c3fc849108ca106c4bb846b11152176019801f22664b3c29288ad122a06cc4bd81831f7d21160658d868f571eac0648e368f5744dc809474b80922f62389c62109991b5e1e080950882583a0d2c1e5275106560ca81a5006901ae037806b240518be03795588adb025c21e95868233123c9c481188a73189c46a43d38aa20ed456343b781f2118a1a3d15b2721097e01f93fe847f443499f935a83fb097c0709450806f128c2b985810ada131c11f8347006e1b5c00c801f0afe2b3c1e9838d03fa1a7c02a805324261c4a1d8c3f1034701648fc4037898e01441a3803701860d9201bc539040a0edc1d883470356015402881a300a6007c01b80190ada15fc2c08573108a026c395872d0e46446495e81e9094e021c50180eb1ca914e6102805117122e1c29c43b783fa1a7c1a3823f00aa0144029801f0032)))) (q (q (ReplayFast.packedGroup 6 0x9544a6881b0066007c43994e68f0300cc00f851f0a5a539a132c5310365030610582650dd62654105825504ca206c3c082f712c222ac0a6821311de00cc00f802706f6403c33f8e031e062ae48a980b7094606cc15e852d038e176c060820092c3258410548ab841609544ce830d1156269c48f8183126f24dc45b499d9f2619fc7c74937a266259a477c32b1fea19fc7f748ab84aa0c3410586eb201e19fc7c78873131a311c2958913030622aa3c0c20b04aa1e04477830d126e238c807852d0cfe3e3c8e988da926f0954105900f0cfe3e3c12a830d113a4b3cabb478184161ba449b88e70066007c3c049378066007c477915b036a45fc47148ef84161ba4473426584ca23bc12a86b105fa2e0c10548ef84ca21d410548198c521352293c255167d099613285270f32206417b92b890331e6440c913312dd20664918255061a26ac45e81831f190c36197830c8f33095419787990c36133428f89be8f3300cc00f8031259e248c0d982bd0eaa260443f80fd126d1e0696781ac8a4f0994475430d8c361352132c2550d621864355866d05f60bf44ce852711de236c17d82fd118e0bec17e8033003e186429381b505ba0a9c30a900f11c6232c8c0889d2aee3e3c13285450f02158c3cc8819061a44649d64527865e133426a852728ad23be30c82550d56199c35882fd11dd267630c82550d561ac417e866704161b94477497780f61a54142493781d63c0244ac89510f626ec4be891f02020aac46ec0eb193918ee019801f0c4218ea469c101126d230e197832b16a51a9e52889a684ab09544a6825511a6254410588c30af61a9c4aa48d391ba0954469890b8a5624fa469c2551299230e12a88ce916b3f741628f48914b2544353c6e71289102e49f840b0a4a24c21d3c3a70817148428f897684ab1a9c452820b04aa234c461890b0a56102a25cc4b9139e1b944ce44b98dd61b7c4d0440b92de1b7c4ba42558d4e2294105838506e609542c383a7926214944b342558d6e1a9c12a820b0642229445a89250a26147c20586eb136a26ac1d392cf1245102e452899d0d4e095445289250a3e144c105831d04860ab445a855d065a0cac47e898f131a56d431981bf0c1a125432d8673097224bc3ff8253100e1e3438e937901fe102c9018982924b240c10546a784162294353890392c221d64e386ed13391a9e10588b506423f3c12a88a5105623dc35386eb10e923de1c28373065e16342c38215165921d641589191056329c45a801f006203f4782897901d621d2353c8eb124615dc10a86a71355230e37188c311dd22964528c5918aa1f22452cfcb0642082a431c033003e131c0d942559206095430c8637168a0e141b9832f003e0cb4016837b006243cc9678289057a218c3e48d0d114623dc1fe88a5115a03f416f80eb1ded09565a2890304aa082c4929377136f26ec3768994924b082c2ae88b511ba2d144928b4b120615ec1978255065616fc5b788e705621b8c4d689b70c0e1254a0a84b896970e141b9858b118626ea492cb451206082c2b989251206237412a855d065a18e418b866723160a544b180c304712d1646e88a9129a25fe297893e920723741058b811205242e4e586df138d240e46e820b169622dc29588aa84ab082c12a88a9120622f437588b09207095445b825512fd23de31b838506e60cbc016837b0cda3434ab248c38dd21b8c4e7857b1385095646e820b11862d1447b890316a20952481c20b1206242c31c87c900f62402481c6e3120214b44814b4591862374105838506f62d145c48b870c6e14b43e485b90452319a5c4c02706f618e43e480b7044e2f825c3c32f06562e1c4a6895900f616fc8c487c9129216546344b87970e1b8c4dd857b11cd2e1e4e1857b11dd2d1646e802706f62d1405b8a9a9187237410588c317032d44498852f12ed2d461c283730a5a149c2c34a03844e3a72461c20b11ba2e0450188c316a21fea461cb81041623744618a02970b0af487948c3abd6009c1bd80b7014e230c4658493044e3a2a501c21b1406233c5c1c8e70dda23625c0c8dd03ea131c1058033003e2e045c18217036a18940a5827c970707dc5c28b83018625341c281f706f62e1c2db851d26cd2e1e1908fd11a8a51fc7454b8583ee17345c1c0cd004e0dec05b4b81898e0e141b985870a5e14b44bb4b51818a57ba5a2c38506e60dec2df85b70a22161a501c38506e614b4293858a92ff15ec44e496388de313a4b0c6e90dd6266246ed00d116b0cbc195850112c2280c46e897f0af6239c5a288b50a12258c8c688aa916b280c4bf85730af601ec4b08501070a0dcc1978033003e00b41bd832b168a14245a886390cce34343e49161036a22d45a9c5a309ed22d69f588b496a3082c5a986e316a12d4e197832b136e463445f4b51865e0cac4a4918d11512d162b9820b065e0cac4d184f70b4626b4371894692ff0cac280832f12c2280c46e897f09ee170c2d1820b06b62d4a4bfc97f04152376280832f0656237427d828d0cb123765018961168a15ec46e4b4592c226d44a4820b0dd6263a501c50112c20cbc19589b1231a13ec1468a0314a22d144a6496192c22d444a64acf959e26ea5a8c9610a020e141b9960516a12de628288b696a325845a2850313752d164dd850104160cb431f86e31262269c4e185810c72) (ReplayFast.packedGroup 6 0x60c4d448ab865e0cac43684f68b2b270c2ca89b0914b0a8414a8bdc8a0f26a428389a2912f0cac2e585cf06b521f645c8503116521d6196862b07f920660d388188c17182c1554641937e247c172894c8a931524320486d870a007c016802706f600c41958c8318fa16ca134c2690db20cbc195891f13762394280918d10d92066197881890230cbc19682592af51526408854890df26ec436c9b10a06269a28ec1cb0a3a13ea42fc28f053e0802322c383065a0dec195847f08350aae155941110bd0ade15b864490d70adc157895081ab21bc43e886d10d60b8406a4873938e33644d54247848e09a44aa4869865e180c306860509aa26a240dc46b1315204617282e1121d1a9e019801f03660d54353451f852e147a3efc3172c211ebe06b92568f33155462045fd865217f23c3c39721b91e0602283348efb1b743d741d7846a075a27ac3bb09e909a633d82688d5b09649a94647878e4f1a073c76101cd18561d492a086df0eac1b745f98a7e48da2d8c375262d155e02093988a4f0104a9e402580e6009228fc28f2a09144e193928a8973189c2d8440baaee2272134c24704d22534205890b1055102e1238269128a12e4488894d003e00c4437840b128203f422880eb1e4512e61238269129a0e0c1b9846308170fd449f4269841609a4373824712890a060cf84d084d32544123c20b048e1adc1404247924a09a4123830d137d091e13489bf04d2091c295896e848f09a44e7840b136a20ac4b79133124626ac019801f117a06cc123440b8a26230a1fac52b194d09a610586eb124a102c25c82692b6a179c44b83f50a56257a205c92504161bac13488fd10e6155a1fac40b131a0c3618683f48817128c4588033003e20ac46181b31232091c4c743f5a2b6147c59843a7848622da186c5770c290a0625c895912aa1b744a2427f8d5a2532134c27f137d09562fc877c838b188c19683fc81830954105832f0066007c19680c104d2071418683a7120617e431c866707ea2664140807b0d2a459c3c081b487eb082c0608269038a0c3420589030bf2199c31c84610a0205fc225832f065a0ac4376899512f201ec304869522ce149c1fa864688170954105830d08160cbc26686210fbd102e1d381c50066007c0da80c104aa102c17e878182a60882205c30d10210e9e12a820b061a09a42058902861b071412a8033003e0c341d393d30c2b0cbc30d851f09990e9e30a826904aa082c1d382850d590e9e18681c504aa082c1978033003e4b3c1d381b2861b082c439826903b21e1c18646158f02082c30a81c504aa0cbc019801f29ce0e9e30d83a709991e060e2878104d2082c30a830d838a1e6413fc6eb1329071606081c5061a4ae40ad827e861b0714134825504160c3437488750817082c17d862522de17e2186c2550815071618681c51023082c3efc90304d107161868269041607144db42818dda26ea0e2c20b04d20c3406085f90c720a0412a832f065a01ec34a81c50dda239c0a98222838b082c2fc93771232266447e81c50aaf090c45841c5a6ee23f403d86390cce3e8c3018255201e082c197832b2312263c28181c30fbe07142e3832125a907169bb88fd004e07148c1855715351f7e197832b2312263c28182a70c8e20e440393850b26175a2fcc5f913421b8c4cc45f98dda1b944e5430d84d20954105830d0c3217e430a82850f0e225c45886e5117d1e1e5c288b68d5b270c37289948c2b18dc060832f065a1a5414490f28bf30c3430c80c10502128c1348255041618542fc8c170d5a0bf4abb46158c3218dc197832d0d2a3e8c142866d122a060c7c082df125e1b9449d430d85020c34491896f0c2a44cc45e46158182060c30a8fb90a5626fa30ac38306e614046538462861b0c341058255201e1a0414080c10c2a2cfc4634615830605547c0430d926e09a410586eb10e622c2140c269018209541058281065e0c34a9a8527931a1bb44d4430d865e0cb431b830d131a1b944d3897713590a06134820b050226ac375898c85030954186828108172cfc4734281841609a4374852711d509a6467826901820954140826904aa42da140c15d043d09a64a6803304d2007c14094e705ba251c20589110c2a1e1c4a887818f0244d2205c2f7119d0a06105828112aa102c4524787928e05fc1978033003e0cac48881b310d246243c389491006140c24a84bc88170a044a6826901820e0c1b98033003e118c30e92cf112e06ca140c2690182112c2308945128225344a3817f0066007c140840b12a24534a8a440b8c26095410586e112b2199c46186ad12921894281891107ea4c9a140c9470c2605fc12a820b0a020a044a886e112b20fd433393270d5a189448842818a02251c309817f0066007c8c08513036625243cd849501ca12f43ef828084d30954105832f04d2102c31086ad128a133433389590dc2253428f8950881709541058955201e1a047e5426981820954105838306e60cbc46782fd0816204423140c1818209a44aa82550d620bf4467426984aa082c134881b09a2251c623867f201d206e105825504d2267440d88ef061a251c49888ab115124c6296894c91df082c12a8269133a206c33d893112fe082c33d89e11156102c4a348ab8306233c17b891084d309a4452820a84d3082c12a881b065e25343c082690416)) (q (ReplayFast.packedGroup 6 0x80c9ea840b027603140a682d907e913fe20780bd048e1c041ea83e9017a091c2e5852f065a4f540a784010c56102c0aa814102a61fac1fa440b843e102c290840e88c31c1c123440b817a091c10f840f0a4a1c1a15bcb59017a091c36c8955130221fc45e89c7131226d449c82b10c120adc08281bf04a64c4a142c0bd0a9109561d083a31d29087e2078799070a0e0c1b9802d0417032c97041c5838e16da05ec20b04aa087c20783d5065e0cb419580bd0c46188431281c50c8a480c20d829f0d8a13fc4378894838b09540648031017a1894311801f01fa087c12a840f04161a6434d8621038a00cc19580cb06c2140411081b51186219c4358285135225ec4c2810511ba2462142c32b096a40fc6c1928d1c6502f612a821f081e0f542398aff04aa087c20781c507aa0a141ac867b172232fc01f80bd094615142b240bd843e103c0e28cbf04aa0f5414283591722269460f832b18e6017c01f801f29ba076404292a30e3e2efc86a80bd0c922fb2142c32b052a007c016802700620a1463e886f1971082e12a821f081e0f5447e820a850b0cbc389421f8c32245412a821f04ff0f54207421f843e09fc105421f850a186431b81c504aa0e141b9832f003e0cb41bd86fb0d1e0f5c1448293052a13342c8865729ba14642d980c90186090410f877e861b032471642858c3209541b9828506f61bec1eb8591038a133412d8033061a1fe4500430d838a00cc00f81b311222352142c1c504160a1418643f58066007c0d982210816124c6ed41c587ea199c0e289110ddd07160e2820b04aa103c1ea88fc838b0fd4333863910b20cbc196869d0d2e2f7445d81c508c2124c3d5801f2a6d118634f888c87eb0fd4345869708c21bbc144865707ea1a2c230863710b209541b9837b0b9e0f5c34f83850a6214944318c4b08d3032410d446184aa0fd42e7847288a7023c10043f584160c3612a840f07aa09fa12ac67b07060dcc019801f005a0dec018840f08c211a4105825504fe233c8c0852b061a0fd412d807b10561c6c0d9840b092603f42ed85690f923e1c7ee84531dd511a623492130a0e15742e88bdc8a0f11842348473081e1be40478507003e00cc30c84cd03621fe40d944cd865e1494266450788c211a4239825b081e1be404785070d2a4ae485b840b0d6242dc249425b84b619b437746b19fca3f7404491af1ce9141e2349213081e0cbc19682fd0d3e1a3c149829501121ac411c808f0efd11e628385090a0a26ca234c40f112e022436c84610cf60e0c1bd832b06b619142e2847908d242648319097196602cc76448d58816124c7c248cb8856437a461cef31f6a46646f148ad9fba46d46fa452f8a5e2d5244cc32b06b60d7404785348ddf18dc30c8fa28d630544ae044618dde11844714695865e54d2230c6ef08c21e6431c866710b2103c29786f70a42515c20586950d62458c44c84938926232a44cc32b1f063f74a9781531bb51a5637793770c72199c42c840f0f3214bc290840b0dee082ca2b807b065e0cb434a88d91f4e0e0c013837b0656122c2448fc11f3a548c42d94931cfd224617e94188ddf0bf4230840f06560d74062822088c3103c1958461011e0d72230c55d0dde174423046f986560d72377c55d0c72199c42c801f006203f437786f90b0211bc600888f91aa231c07588668ddf1bbc31c866710b2102c2bd87e192e2269a3d5c57b0c720e0c01882fd014e057c485813911fa096c5ee820a8ddf00c431c866710b2007c07e879910c6157428086b70cf60e141b9832f005a0dec3d58bdd0f923434105888f0dde3ea47ee8ef107e20c844a046ef86561bbc7758eef1dea0c841ce83cb0fb21fc437846ef865601242298f871f3a34f4190839d00be0f3464394630fb21f443ea81e70fe21f0439186ef0de24e6c04184890fc1223e31c855d0f32199c42c88630f562f74105802d065e0e141bd83731a1a00c400f80fd0cf603144478ef31f6a114e1f892790916114a447d54f1bc11eae2378c1c8f331eac207471b8af6176a344c4c70f3118463088a0f0e361a22446cc3b187e2f72444c8ad1282090c47d481b845a0114965447391fa1c14105446988d2268440d889888d311cc4488469111911ce2368473130521de1c1837b0c8a11e2438c9a9195221da42cc32f065a243a421c60505624c0432143a7929a0e9c48047f985ee50623bec30106451be63108afe881f259c03d840f0efa1be446182468efb259c207896b127e257c376820b0dee25bc302832d065621c415b88430ff21df44ad8451091e119420d888908d625723bec93f12be25ac376820b0dee25bc197832d0efa0b941708913125618ac45d477d92be25ac49f86ed04161bdc4b793751111103e49f895f12ea1b94105877d12d61c04158887110b2188c4ba895f065a1914200895d01ca11a4207485990e225ac4ba895f12b6223c322883912ba450c234951c8efb1b9410586fb12de1df416e82e512261e6c07c895b142a22223bec6e504161bec4b7877d10b2457c5a482af10e11df63be888892331884312891a922b2bfc488c28929311476197832b0a39243e12c86250c01242e333861924c9240e17a893291fb26dc4a648ef8c0e140c32148cf8c6e18e412a48c38c322bfa201c623080511863118afe88070cb423084029163450c41841839242) (q (ReplayFast.packedGroup 6 0x61410e810b0dee070c1b38647079a0c7c18d87d30fb2469c8df85630ace09242a18835100e202c41c885711de1aec4e5421d89b222642074185815e03041c2837b2002314480285c50b661afc8b188592b2a2532052c67b00ce157420780af0a7e087c1ea810b014a3f741348f8b043a236c44e818503c247146a880c51bfd09a619580af081e0f547f58c51021601ec29f80c10c763e8c3468ffd193647344098dff21aa443405d8e98843f019c23c855d09b202bc06086d91376269c47184950c0e087c29a88b718c6229c4208803097a1f843128aff08e5087e30380af01821b6417c891f109e08464208803145e12f20fdc40f011e076405790111aa60cac0578fed070a0dec06180c91d36380401c8a2883f302bc060832d0c46087c1fe4183815e3152033c47900ce060c17e88e2830702bc06086a1081e0e0c1978325065a0dec03d83d50d1e319462891db18ba17146308c69090a0e9a033c40f015e030436c806708c2042c0fc81c30306084423c840f021605fc2ae80af01821b6415881fb1072201c4288269116622f4450883303720a0c3ef9191117d09a60df883509c615042b08813224253320c1c06708c207e4207810b05ba02bc06086d9135222e44a888e7106a077c0c1880f05de457c3be8934838711e40e1830f1171070e05780c10db2070c108c947042222a20e1c1c3015e030436c8243056222cc4779223106507e6207806708c2042c0fc82250efe164c20783d502fe02bc1959395153602e41ae41fb815e030436c887310d2190a0fcc06708c207e4057840f07aa3fea0fcc59303f21f4c3b692e683f302bc195935b079a0e747fb406785ba11e426c840f015e0e141bd806703f23ee429a808f04d20ae40fd81c70b6e3e54114890084d302bc06086d904d107e603388e305ba11e426c80af01821b640fc8535033609a613489c711ca248a0fcc8e30426103c057832b1fe6381c0fc81d9011e4a8c6ac41f9806607e2033c479015e03041838fb900ce17141148f94860f00cc207810b03f3007ca734067881e0f5431980af01821b641958fb91f1230547c585c5073a3e541e684dd09be1f4c3ec87d1234e46fc41287c103f253ec125948f210a183432e8307097a1ffc428878d0d7a019c206833a88f31364207886f08f2042c43e446b815e03041c283730aba312c2c7858b12c617042e58bdd09b63192229c0af01821a7c6198c3517b9102e20780af112e0302200c501015e03041c28373065e0cb41bd8acf0b1a50ac310869f034210049e7886d17ba22ec2498c32880302bc06088a50a02103c26d8bdd0512114a1fac0af018218a40d08710874f109466d430f84862542180c53f0ee2158213fc0af201509462e29010848f1654480421f8d1a3e8a06ac1b3017b1f847c640af815e035405e8247081e1c1c0f5c531043d02be180821f01aa103c1ac80bd048e0c3c325870304a207ac1b983850816161c37e8383065640fc65f8d831f4609fc02f86c10d7e118c84b90a3211e0e9421280af01863b32057c32b207e02bc198d2b30e690c0605e80d5048e1c0c12881eb043e0c3c3258373070a102c2c386fd07060cac0448ca11f461b0413f8463207e423c84b8ecd20ce0a16242910a84ff0cbc05e8247043e0c3c325832d01aa1c0c45d81eb06e60e14205858707060ff420083b702b60a147f2425184a20cb4195827f083603544c3427f817a03541238703043e0c3c32586fd07060cb41bd832b08f61b0490182971f4509460f580bd06e60e1420580d50b0e0e0c1bd840708f6425c235899483d7035405e832d0656087c123830f03d6480c32586fd052e3e8c20d86c10e0507ae06a80bd137e035405e88e3043e091c187864b10f60cc425988b7094a12d44a6898704fe094412981eb037e26c428c840e84a70cbc19683070602270c45d893284a30944129891f12660bbc189879b02760b4a0f5c1050c6a03544a682b3017a091c10f830f0c96140437e86d90f1e1e443cb870d0fee202c3b4878303d6283c03e891f081e096428c86f91f4626c41e3865b288a26542f1840909210cc620580d5134d0c3e195832f01aa02f412386ff043e102c29a90bb074d0906120894c85ef022476642b7873a55a499a833c84ff0354120c2431201047e4d38b791361042e1ea852e81ab03fc06a852b081d03fe13f879881ab0cac20783d506b602f412385c5081e0f5407f83f50b96145429780bd048e1c0493686b707060dcc231832b0f960224207832d06ba106c5ac82b7048203541e6902b20d2199475c40d5817a0e0c1b98463081600cc00f87d30f6e445c06a8ec71cfa1a1ca738e8e81ab1f6441280bd048e1c0493686b70656035486c904081ab1f443e090d50fa61ca403e806521c24c4419d833d044a0c3c08581c3018a0354435811f272e1d045de878c8483423c766903f2146419c84b8065284d03fe207832b07aa02f412387010d820d7403e85cb0b8a02241fa838306e6118c283840b00f60dec8ed8fa30c5a180c36485010a5e0cb42a480a705ee088c1b3847b04ee480c07f829f10e2090444483f1066237047b18f188a93022405e82470e021b241c1832d06f60cac23d9203053e09043bf450787060dec19590911d8e40e4830949326b513fe3e8885a87eb103c1ea83e9017a091c2e5852f06560d7427f887507fe) (ReplayFast.packedGroup 6 0xf3212dc3e528a1075600f8551072e443c2df83c3012656ac0ea84bf09ce58a493f960718d5094e33d962884a3152c21582c50e6217f2123c03b002907ee01f81fa84830b849ce422f84364d2a10fc3210499087602f839d0652216ca3193090fa6076425193468417077452d41fb873a216c42e839d10b6518c9848c87242e1f443ea861307e212543e0872309764e6c9238805020a0accab141f9873a216c9848c87242e1f443ea8613092a06fc3e0872309764a54a5292470ffe041445841eba676513a0eac01f0aa20f0c04a8393185a4a4a0e7c233297248d20e1d05b0642478a0c2c54b04522f248f7411f8176387a085c1cb0a22455207fc167075a49ba06acb9d1a91030631391fe817b38ccb018dae8173007c18a95ab137102be00f81cf03aa00d2052c01f193e57743694067a76e4554ab5403394aa4eca018cc050e0d00b65518aa10a0a2822013c2e50c21007e195840f00ce007c2958b7c803f007c3018067081e009c2ae84cd134e00b405780bd004e007c2558c63014900b64df801f0c06103c03380270aba133430689a6804f019c20780af01820e141bd802700621bd4342886c804f02bc197832b006600b401880bd09ee009c06a4031806600c4016c40f00ce0e141c18373005a1494105403380ce103c057832b12c6029401989a6814b007c03386370c1a184c4df81f912f900ce292835a806302bc1c283730b0e403a013c06703d6103a00fc01f00ce103c013852b1299009e00f80ff1299007e00f82ad055e0a9c0138067081e14c429588b6804f019c01383551145009e207810b10f5007e033840f015e030401386f50df600c405e88ab10da007c63180b918cd007e013832d00ce18dc05780c1065e1a3c5ee80a5017a00c430c8033003e0d5489781b3216d02f605780c100ce1bec37a867b0c6e103c1c2832506f6146462a88770b662f74377900b2022403c34683ab201210949a640b9823e091c0479548814b019c05780c10df6238a018c0670c32096c31b840f015e0304266868b08a6160442c8492804f019c2078027006214ac1aa4031804e096403386370c3e3e8c20780af01820cac05285191fda314c62b8031202202e480586c110ed02e6196832b08ca106c12c80670c6e187c7d1865b1362094c4c384df09ba102497b40a586aa019a013c0bd081e0cac5be80bd00ce103c013861b099a23dc05c4027881e0cac0528027015e035608f900c817b019c20780af0066007c29285310a56035205cc0af0c823f2a018c0af01820e141bd95d6804f019c31b840f015e0304197801f005a009c018832b0a3a22ac63e84f7052a1afc7d1861b201a1a9c05e40678172032c03380b9015e060e0648e0080cf02bc1958fed00ce02bc6a9406780ce02bc060838300be479c39387c1286251bc19f83a5080e09fc9269010817302bc7fd8067081e02bc195835d030602e47f68e9b073a503c9bd4183815e0cac7f68067073a060ca07833c83070e7405780011ec63802033c1fb0386060c20780af01821b641c28373065e0cac0c2806711ce23ac235858d2aaa0fd430285210c5222741af84d3037e0ad4449807d02fe45b2033c1850386103c05780c100ce0f542e085cb0aee409480080af070a4d6c10e87d31f721ca43b687871446381a10ed35b04232eac3e94067830a070c0c180af01820e141b9832f065a161c31482111022196c37f88bb137e253449982e10386019c05780c10db226ec4df88431299084605786fd0181070e0c1825909b202bc06081fb030a1a7c5ee829118ca21842e584c708d60be429a418383f6070c05780c10816060c9098bdc8387103c05780c10656070c05381fb030a11841ea85cb20023fcc1178e068387070c0fd840f015e03041c28373003e00c4235858d0216515c388862701f9070e20780af018207ec0c2821100f60f5408585cb0386319478280a717ba231c235945710ce1c440758538842307ec05780c104222fec5fe8bdd08c1084605780c10e0e100c0fd80af01821a7c34b869d0422029c447421187060cbc196803102be11cc45d813883f702bc033900e830b11e426c840f030a042c2bb89fc830b11e4280840f08022b3c0478d6480cf103c1958067030a0f5464641c3815e0cac8008ff31e0a50a4703418580ce157405780c10db20cbc4dd88e31032247c0c28acf109e20ec3c181c30d2a13544df862712fa07ec13c887a83f70b7485b41c38aba019c4dd88e31032061456788b7123e02bc06086d902fe2394320894d04820b7c4814185881e14a414040a5811e0d82033c06708f2136420780af01821b6405288e31376269c3038495030a12f4400883b114e213c45b891f1132066c2344185814a238c033855d145d029620783d506560d7420780af01820f5405280670aba0cac1b381850a7e08a40e1859d0d6e1c020e1c0af0656209c412873b0fb24d6c7f5910d017e3a620c2c185015e09440604185881e042c1ea806708f21574057832b1fe640041af85d506ce164c1e681c30fa2435487080bf1d410296033847909b202bc060838506f602940c28c331f9e3f442e285b30d8a14d457f8fe103f6265434c8fdd090a3f320c2c06708f21574207818507aa269c24a89bb0c0e238c05780c10db22534158821111dd0616052867b00ce11e42ae84d9081e02bc06086d90656)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38045e080bf19e208fc9a8944f2ad238bc71b843524721f0c4e04531802a38c46d78e01017e541c67844ff802a13fc716452b802a546c6d7426984d236da24bc48529d511ce86a87d126a10ade3088e08847f00fc02f824702fe0e7419487d30faa1edc24b84350e4650d419a82b7010a0fbc1f5880883f316440fc823f078e02242984269817e33da0fcc59103f208fe11f856683f3005471a86090a0209a42ae8473048e05fc00a81f91c0111ce42d807d078e0ce41ae8015073a1f644128e0108e6172c295444d8036502a21ac03f0f6e125ca1a8435089a1f1a283c5550a0d182613480151c6200549aa8e348a5738dc35c82fd8a9652fa134c0bf0a5502be0578c7c848f09a4304824684d30bf499e8268892f10a424b4615ac82092217ec609002a33c430a826903c60bf22a6c4a30f010fee2e083fa84d300543048de304d215349b88609002a0604678885b0fa2435493486158c12005405f8dae8c2302246db460da122121484c4609aa5e1532303d3ab28b5181634586fe8bc71ca43b68a228b2b1a1cac491cc8b23005471a454d8a9a16447c692a5017e354a2a6c54d1d3516462a68567017e091c00a8edf19e1159e00a8dae8acb101cae44561891230822acc5511431153e021848b184115362988f8d0a734a1c9af4531802a3802295c01519e1091e00a8de2828f46a48a24015802a051c123450da42a1ce200ac13d002913fe0328545073a437cb019269089e46aa26ec0e10271133605f8e9a85631b342dc4283884a1214642944e84af39dc93c8e5084a300fc0d2424782a60052103c4df0a19005600a820701764d6474e4207840e0a0cac88015018a02ec295420785620a0c00a84cd04ae054406280bb073a081c7458ea104a250e4752420781a20ca403294530e6a1d349988f5d1956081c1238d4485630ac4266d359017639a212bc39d08560ca412b900e85630a0c9ac80c5056202ec73e42b181a2011c0b9884509fd0a0e9ac8015029602ec72a4257aa1e0f3210ec2b1289d07ee2a884df077e163c19d82fb0d4a10fcb1381b4802b07ec00a855d078e0224105d1af1d8d07ee1ce888b002a07ec2ae814b078e02248d78e4e83f700542ae814b078e022472d801508560e7403290de802b07ec00a817f078e095c10e808904163b5a10ec01503f6095c14180bb043a39aca83823f1ef250e47bd421d842e00fc02980d104390a0e0a58f312a0e02ec79784dd28723cca12bc1fb017603149ac8d0883f707ec0a5839d04ae0a0c4458ee885070a0c3a581511fc90a0e0a580c51a41095e0a5839d02a202ec06282571116344a12bc39d111610ac67d8d17050608fc1568d1d1a460a14692401584ae3db400a82570a7213342988549817639fa29cd507099a0c7c0fc853181a200fc02f83292682579a18fc0d1063d095e00a807d04ad0c7e032831e802b031400a44cd82963c8a00ac4cd002a13fe05d8d06899b13fc0a580bb1a0e08fc26682831af913fe12b8d2e802b08fc1ce80151a7a363c6c691b70aa20efc6c585bf023a13fa00ac14b002913366ca8d971b12347426694f92b7a3662297c4890989082ea83803f173e49a4a1a83350e6e435430987230f8a1f4410593ca8a574d646804257829602ec12b44cd9fc21d2c6984257a6b23a6c68382570e421edc93c8e5a83f700fca3181e103f5095e87d8e7c82132e7c93c4015a4d2005439a93af1a2900560b9804b00ca0ca493484cd0e6a1cdc86a854d0a9e1edc00a87c50fa249e419982572812513c5bf81088a531ed493c4521a27634f228ec90d21f5139e1df84df08d61abc273930c8a2b1b3424144df877e137a283c4410675060601f818089ef08549e244e38112380226fc4410ab20cea26ec23f1cb9136e673841b8a964cc2117c3c3072615442df840b279e08bc876841a899b133493444d58aa249f2269c3c705ed07e601f81f928c507562a885bf03aa0f0c9e74269873a09a2262d47b0989133611396450e6912fe11c85b4897b3a140448f9289570efc9e891da892f153c3e3449380364c92239c7d50e46017c01f92af08e511e6745921d1cc511ce3e987d10f6e1f0419a90c1067911ae1df83a708c111a6a468de288c30efc9e78457a2120cea229c211079d10d619a83330c260fac24b42538a7a094a20dc6a90b0d0656a38824a803f007c0ca4117803e045a207c01f0dad103600f8aba821f007c087440b803e443a204c01f21f9101600f86ac8807007cad54401803e4baa034c01f00d10ff600f92b487eb007ca1d43a7803e19a21c6c01f26c5073600f81cc870b007c98e4383803e27121bdc01f08090dce00f90bc8677007c1c6432f803e42c201ac01f00690cb62a294cd241e4322195c21526710c96112820c845f007c2df8393221e12fc117431fa3464a22007c227001d0c3e9f4935a860f08b49b742fd80ca0e74a41412f89121acc8f083ce801f0b14218816725921cd43a6876d001e04ba163c54b045a549488891210eda1ce43ca877510424c2c88092c9086a092ca47859d02ca0b1c190885485f30c8454142efa50a1f4215ad35b05671f4c3e8876d21aa440400590f4856343ac3e842858aa20a12156c68309163214a0240ab895a02ac1e642858b821852141c1670509003e0078208850319dc16c427f884a121422b427980962fca134d48d0fb6) (ReplayFast.packedGroup 6 0x484023903882431eac021811f008e1f6c34690e323321f240f0935f1aee3dbc94d872f27aa12dc254800b00b61d8c3d283eb08a2061c15481210e821d0c3c1826718ea507438e831b05860ba23e4c11f0f561f243ed87a1008607849af929b0e5e46cc005805722220dac3f0924b2a451f86023903a8d1b011c7f645b18d1a086c2d847c9808e384481c8047023e35843d08eab26be1c9c86a83a30a9e47dc11287c920751f7e39390d52b3107ae0f593cc8fb7011c6b047c98ab2410a08fc0bf023d1eae0238e108f43528c9af478f8f1e3a5a08fc0c5023d1e667ee8e99116a401c7fe8f49044e1a6a3c7cfc91e8e003c7f847819d563d547868c3720751c6e83790830fda41da08fc71b1d721c6c08f8e1f1f4e4dfc5db90648eff24a47e547718746059c113932c8e37047c38d877126fe3b2c74d92c71cf91dc638d955f0ee11df6a8582a28ee31c6c08f937f201a2edc7c6471b823e4dfc7008de30e361da689d8db48e370e8c8db8e30823f047c37c43259ea64b34785411f8e360c940238e11023e3fb2398c5611ebe4b3478b411f8b7e0e4c2a88bd5008e3aac2df8047023e1cc481d84030436237a398c0450ac2410a38dc0470e62011c38586f7008a011c388c71b23fa39e237bce971fe62edc7c443258df2011c7cd80470e2238447f6807d008e0c9481c80471d5614049af854f0e4e5444346903b027e43ac7aa4325808e40e40238eab272e1c9c02285bf0a0201f402385511faa153ca8886f71eaa43ac81d832514491bde91486f68e23011c38887319f32383c81892c71fd51c46023870b0e223e6c023871ba58e40f2388c5511d2e3fcc7c48fef0a9e010c8e88ff9044a30842e08a25090a3fc2385cdab1bfa385c6ef8701874646da37dc28f08391be6023902a8ddf1bbc04e46f7a6be1bbe39487d3289e40ea36bc39f07463aba360c2270d7b0b1434d46bb9aa235c48cc8d188d6308542a881810b821a7c51f82ff0d7e50fa353c487084a4e7a34dd45d214a1e8234cc04504191a5603680df00691a362e0869f2441191610a94548c83446c13f46118b0a18261d391608a3b16249a59336841f0b14107875088c30e4c21e840a808f1184023943902a61842230c51d08c2052c023c0470c11147634680470a3a190405d86448c8300546d68bbb045e1902346c51d008e1a6228ec0470a3a1a6c03283a9002a0ca40a18fa71ade1a3478c468f818a387a28ec5510726011c3048093071a005483180470d1e182400a851d02a23f7228ec00f002a14747a4468f808e1a6a346c03d0101147603280151a56147479e4047802a011c75c80150d190f667b092cd1e31011e05f8046867b4a7c117411f84364caa082c92d0e82201c8a1883525d1011e082817f008e1a5404c8015023e4a349cb868f0e5644e49298d75045e1a9a082c0151ade011c00a811f020a4a3c832410580be0ca42ae85930a024e5c95192c327aa1c9c39581dd0c261f043919295248e0cfca18810507b20e9497487e30fca53c440184990975011e023801526be1cac3918d6f03c23d5a023c44b008e047c00a8d6f01ca112c30885010aba164c19e46ad80724a1c04e43efa5b24a8a19ec05f008a02749ea92a325861c9c39583eb07de07740f392950f821c8c19e833f248e0e94082957902351a9e32f8d048d1f313c9468b8e81030784a29890d01021cda313c3ed07e620b2230c015008e418208fc0151ff5011e00a8ffb008e46643474047808e1a52073c4df08c1011e08f869b0c12184435386ad2872189c0238065075200541949453121a1cdc6a881e10103039c04046ad80ca0ea493c8ba10f691a9ea1c80151de234643858efe8d43121c715469b818a182208fc015023e02ec75c411f802a047c6d64699802a02fc0628dac8d2b0054830468f802a3c62313c0151f4d184600a90650c22005431386090d1b197c7fd46278d1a184400a80c50c4e26447d3468d86720d6c00a8ffb042e00540a583ff23ae2a32286c50d28a51a168e88f8a8cdb02fc75c4611802a419430880151d72005405f928f1add19a62db81c70c8d036606d80d9089119965b5833a8c93025c06c80348c8f574c2db46438a56327a308c6430c220324322c0151d71190e3088dae8c8300546778e251bc2079496d87210ebe06246ff462babca18ac6ba463b82f6015404a80252a7203cc0d94635878602541d391610d5e17a430c8635231a0d8441446358366127c526461181761842315d5e503c634e2313c6271aa118a61f280e28c4f44ec69c46118186182600a8e1e8b230a2414a82012aa1159e205840f166914c601f88f9066914ae14c915522e513fe1f891f889c704ec7bf40338066510226ac21524b90056a12801485df0f0cae8840a802b0bbc8f3801485df0bbc1ce8d5287f7089cace439d85de4d6426642efaa5e005215bc6a91849091e0158021035908fe10a955683f315442e085b2830308541fd4015a6b206042ae8015078e138a0c0c52b078e005415b823f03f214c41c9855108de164c12380150a02130426385bf0b0e1a443518c2f030236a2142c3930b82135211fc28509fe08fa142c23f002a07e47168e3305de00541ce9351289e38dc1428e2e847f00541e3823f0aba138e2718dae886b4c0c34b846a847f14c4280801503f2164c123817f073a0ca47168daf177a)) (q (ReplayFast.packedGroup 6 0x61c1618cfd1a7a34fc69a944f0fa243543ec91bf0fa61db41cf822728a6092c005820905c20a0a12bc1210aba11bc12b817d88ee05f40e8447781260e5c968807508ee099a156c5c10a5d095e09081871f72095c7c7803f195e152212bc2c3030e3ee413f82ad007e11f4a2787d3195e1edc12b447d995e3a02156ceed1cee00ec657427f829604820f5c03f195d061e0908151030e07ac1618187008e12c4090855d08de09fc1cb855101260efc19d843f09be00f41618187008e0ab42df93cf231658a4273869709c213c41d1847c89e33adc0f081c289c3264474642ad8586061c02382ac84ff0b0c0c380471faa0ab413f84b193223ab213fc5bf008e1b5c01e81210aa209fc23ec05903c205cc113940284ff3a5c757825f289e128c3e996290fd219ec13f42ad93223a5c89d8eb0814f029c5024187823e04841cb84e108120b0c0e8818708fa0e5c04992d10846157423784b1055a12762e0849c855b0ab40f181c322763572156cd0b055a366a270c11f02420b0c27881d103fe061c29084e103c614bc2e08d91014e2822297c0a71419148667f8fe11a5257143b841d181260e5c96883bb0aa24ab42df81d082fb024c1cb92d1088a111c1dd85510b7e13ac9e795d1231605f4b1444f1827a0482270cd0b1b26003c69944c5a2c61e9c16a417d8d2e05f494c44b19aaa14846c5447d99fe35143808d4c88ef024c1cb92d1088a111ca5685bf2316029c9a543f58d9a11f20c3c11f0242024c1cb92d1030e0b0c23b85c10b7e57941fa8597096200f4a328e6d1d2607fc1408365096f0b1451544a18dd60b847f44477830e0b0c0908093072e4b441dd811f0aa211dc25044a980f2191a250c1ff06ca579451d449d877615449e78093072e4b4421f84df0d8a16cc27886010d2e1bfc30d9628845f08bc5184477a55a0746275826703a2191a239c5a5099d099e1dd84eb18d60d443388b9a830f061c2df85c1023e0b0c133847285d301642974267807a099c25882e9007a0784a328ee103863a4a239d5e507eb0fd42398e9d14060e8c5094473935e3a9c0e18e8a87eb3a848138fcf07460164190850c85d357cc17443cb8c8e0a7c20e950a85d3519476a4187877615449e7812101260e5c9688445088e110c2ae846f023e0ba42c594af0946462c310867b25322eb413381868103016404042e9814e04820bec3bb09e212840be8646858702ec0904267abca165a0c3c551279e157423784452532462c24e85b7044a061c1d1805901621cd439b87e90e46444c80f827f202d061e74e82831d3d04860908fa7030e048437c41878242387c0c392ad044a048408f80431ade027439791bf290d093694c92d0830f04840c38e1e845f292436f8a4a830f047c09081871aa240048f3872f0e4e444486a822f1d32016496b422f824247641128684830f04840c3913b1c49061e0c3811f02424b1c6ba41878242432c8324121830e378c0c3811f1a76061c090811f019a025420180391ec60e7c7db41eb808e047c6b041e5864212248f2418783ca061c13341e582421574237811f045e047c0668121023e061c04a840303d6364c9638d56830f07943d581210aba11bc08f8187045f08bc066418785860e7c090856d03ca00f40c3824d2bca36a49248dca849b047c0f282c3030e57940ff8075049a383456b87d9237e1852126c5c106ca28ea0c3c2c3073e079409095e5236e0e7c01e859709460a14725848915ae321c26287d30fb21f54005875f237e1c8c0c3824d010e03ac1908dc302b637e2161c2c303ca048404a84031c5d079609081e50aba11bc11782c3823e03320f2c2e90586048408f81e5019a011c04a84031fe10796090811f019a57940f242c3823e0b0c06643058aa216fc9e7839306760fd4876828485870b0c174c39f007a3d8a161c1210aba11bc11780950806425403a83bb23a2089405b41e5812a100c865803d26be3dbc94e872f25864f5400591bf0ec6128c0c3828501d642bc79a815b049a0c847f04121823e048469d81211f6a04846f18121008e3e6c0f281211f190796090803903ca0aa61cf8ba683cb079415482c31f72493c73e42c387764ab4275822518d61b1473e8fbf074611cc61542a9a332438c614955d1d0107960f291c11f7107961dd84eb18d63edc36291e70e52551c7df4121823e04840f28d7c83d70e7cad241e583ca2fc409082c31d8d048608f80cd03ca1e840f281210aba11bc08f81eb058635fc8ec82250552122c17484eb2472361a161c12105860792174d4ad214216c442342c3a3b20894ad642a980860274397872922221f4c922836b079d07ae09081e523b208948e841e59c5a0b0c2128485073e079409081eb00ea0eeca2787d10fde38c427582a918d50b0e0f281210586122c7178e311c6e13ac91c42c384ce078409081eb03ca157423794ad00ea02a41dd80470b2638c495685bf09d608dc63583511c5e48e428f86cb08ee104c97a840b23160b0c4f28a431482125451889d109c20c14080880d0eb605ba161c2bd1c6e30342c28aa4855315941a841e5824207ac13381e523b208943de836b29b107ae09082671b5e0ba42a8805903d60aa41e585bf05850f2e725848b09890ba64d78dae858701641d18e311c6e4864245822526da0f2a154c3bb1c5e38c436284eb18d5099e08f8cf08243) (q (ReplayFast.packedGroup 6 0x80c2be857b00560fa416c91f107be11243668319044a09ec24e84ff0a921e649ea8dcf0d7a38822a4c48b1c5a4f5480444ff89fe38dc2ee93d507463a9a13dcfdd1fd2586c2d841a5807a183c09d855108fa008c2e0807b05a61524a68939300de0eec0479469240a1ebc2d195df034a080c13d95a90b623fa22a4c07b00aa06cca068ca702f20afc2a487af0545185622094f68c1f008c302c3bb019a01d423946038912122c6c88e39224e42a2095cee11efa57c4856812b215d17fe1dd85a32c5a0d42239c473016d179606a8fdc8b632c8c0f78b650dbe2c7a2cbc63d2951156608f8fe88a930fa40d782032b5215ec16a849d041111f61dd94ad04550aae4a582df1239059e30292810dfd008e01e8023077615449e78549052601bc3a9917300aa562c09d82ab04ee03cc07c847d0a5e02441aa834107ea008400f934b2552180434595a902ce2914a6a8b5a82cf3dc4765909502ce27fa155c02300de15442a4829b0ab2023c90282ab07ba10740d286cd2c3e161a155c02300de156404792050aa21524145803d05260154072958b02fe03f401489bd0d9a4df4b0f865901ce180c03f8b3715d22d3437082aa8acb4194850848b21191566011806f0aa20eec2a4828b007a45cc02a8091281a0d041f48203268a0fd426282090e2a09eead4827b09391526011806f007a154402a854904b209b4079847d012202fc2ac806f07764f3c32383410e8d156601088ae8a9300f41dd8551279e008c05f85490f5e1564a6885e52bc1156602a94dd036650340bc82390546156490f4549807a01541dd8551279e008c05f806f2b1615240f6808f0472481499085ff137a534407e860f082e080c25886d28a9300f402a83bb0aa24f3c01180bf02760b4c03794dd012206cca06802f02f20fa410482390c8e4c841a08747057e242c2a48b050aca0b7c594456595c6289c1218abe8a93152417182e115c115262a482e515f5152656d8a2104862af224ec49d15e62c0a24ec49d05ca0b8c57c449d95ba0b8456f42099fba3f841cf87d70bba37da011c477007a12741dd8551279e008c13b826d01e64b74104452f8b0e16241bc801e84130eec2a893cf007a562c0668095016e061c00f92f5082e162420c860106ca1a2c0ffd5a9166d008e01e849d0776154402a84f10046255c0ff940c804700f402a849d02760b4c01180f5041113c61468179038a06ca104c03d077615449e780cd012a01d405b8035099e16bc3828209031e14ba104c4cf0b5e089403a82bf25ea08241b28623276e2dc42788fe88a5f1c142978a6f14f60b7c542452f91023fa2011c03d00aa04ec07e940d004615441dd82d3007a562c0bf80cd016e061c11285210b661c1485c852f1fba13fc19089dd13f62b844698b168a5f03545748afd05be2c32290c5af099d13fe7b590070d3238aa278cf7d1b36409c725803f0419127614a849c89cf320c11c85b889c30b0c7ee44b79c4a1c6c80042c385863f82258c7070d7e4a0224ec2890402309a0ffc957282607fa23ec191033600d41bc858a88ef53140664305860a42543eb908c872b0a8c1b284f4838b217c0e28200860b38949ea9000838b43140e242c38e0e3fa42448c0c855b188c86142979ffa3ffc3418487155109fe71590751e42465c80342679c421a8471142578182061a104c0cf022107feaef818683d71b1438241d19b86390471d86a71c0d069631180ce83132d8c5af86e31639061e1b2834a82fb05f46bb9023203a3c241cf8bc682fb39147068e3f04be33e2090d0131e5a38dc8cb9092814f029c2448485203a35dc71f40a7814e38e46bb9014823f29b455482e51505029e2458f371c8a465c811403d830e1be40908397012615441dd92d1007a100c21c811f0b7e13ac6359173014e0c1208fc121007a05740c3811f024200f431581ff0aa20e540498403072e4b447ee817d1a5635cc1618d0502ce0a048cd89e282fb061c08f8121007a15441ca809308060e5c96882c3050205f43158f8b1cf63eac01f80b1844e02c20becfdd0c5607fc1b284b71322399a01ec121007a024c1cb92d102fa099c03a81d082fb16fc1dd855109d645cc049839725a2110c222817d014f0a5c14a8a66807b047c0c38d6f030e048401e8157014e3ea47dc8ef1058639ec02c81a4814f061c161899103d63a6201ec187007a047c31581ff0242024c1cb92d103123cf47ee8281058a029a0d2c4ff1f1506260c3803d0242024c1cb92d108863eac1618e7b075a016408f862b290500f613f81870586047c315803c816301641d693cb0e6602c201ec03d13223a6201ec03d03d64f2c390875f0f6e06940c4906e834b00f493c81a51e3907ae89d8ebe830f04840a9812102a2061a0e1c6a50b1d061e0c3855d08de04841cb8093023e011c2a881eb1f3a306c69b8f83038616fc05d8e7904123e7c1df840909be0cec79d843f2316089c16296290d36139c34b8fa4841301641d18ba526ad070e023818703d63e7408f81211a6e3e0c0ff95e503860ab47d241eb8aba11bc0908397041210240f5847703a107ae09082090aba11bc0c3811f058607ac69e8d3519fa0e5c2048d27093a1b046a141eb8586061c08f81eb2bc6334c73f41eb830e3ee41618121041257942ae846f093a095c0e18e8903d63e5a12bce7503d63e02104c11f04ae) (ReplayFast.packedGroup 6 0x29c13f8c0d052e35dc13340a7814e30340be40d9803e033404a83bb007a562c2a893cf00aa1014265815f253210340e894c5033e05fc06c8a6522c6131433e961f0bee12e408f40d9803e033404a83bb007a562c2a893cf00aa1014265815f253210340e894c500ea02dc0cf855d1fba03648b184c50cfa587c2fb824d041212e432986a10d7a0a9430b86a681b3132c94c85511f5a52ec0fe801b25ea185415e82c280ab033403a8095003e00f402a80f3080101562a883bb007a033409d8473033e01542c88075012a007c06c8a650469036601e8055077615449e784cb2b1615fc206846b074e036412b80fc846b3f742a883bb007a033409d8473033e01542c894c5279e007c11a801d01fa06b406d81c5057a514430a82c2846b00f400f85510776033409d8473033e01542c88075279e562c1f482570c2a08220cfc03d2b16007c26583bb0aa24f3c2ae84a30f12160c0e8815f0b0206a40d38197033e033404a8075016e53142058567006a08d406c80d70bde19c415f87032c09006e00d94c6849b3fa4ad786bd2c562d7a0e8c097049904d603783bb0b460dec1a841338af615e430481ae805f26f4902402395f62b841718b28803f008c1dd803d0aa2007c33d815f012e1374017857b0af210248f883a7026a24140d781d9026602fc16695a9034904ce1dd80cd237a089409981a503a212dc13391270d7507466c886030c56092489387771b9238fc9d78e0c834b29e453682df150504cead781a4805f1374011815f012e007c01e855103a2014403780bf0a3a04cc0f9934b17b606d401782d08a3b00f4028802302be025c1dd855917b6184414592a70a391566011803d02be025c2a881af089a16141688409026a56a437c8b01163a0b7c57841d1877615449e784dd0046057c00f803d019a46f403a94c5046a1fec0e8885f1bd604cc28e801b29e504ce04b85510b0a04cc19741d1807a008c20283bb0aa24f3c04b958b03a2189430892a71f59074601e8023080a0eec2a893cf2b1606bc22685851f5a04e420486192ba2061c1a093b72b5207447f144dd8046057c04b801f007a562c2a885c124261a5c34592290ab2014403780bf09ba023c9219205253226f416844ddab160eec2a887852532180426284dc8ab31704909815f007a562c06694c50cfa2dec202c55d08de258c5dd8c0123323252166cfdd1fc20a0c7488fcd2abe37da0e8c62b096e07445fc809e834b535c09bc3d11fb9007e01183bb007a06940378597059a17040af801f03e6023ca3485a50b4604dca2384050cb2156234dcadf13f22c5446989da823f1b8c08f95af13a629b44f588d31539047e08f869b13d22a0450a8a8a8dc729c44eb8a9f11a627ba34dc2e514e6279c50a8a6a880b025c0288191080a00d409883188ab356a42ac401f8046057c2e0806f007a007c3cd86590ca206bc14585e70afa0b54371840909fd007e01183ff02be17041dd8597007a1c6c00f949b254e04e48b194472b5216c434d862a803f025c2a8857d003e04ce09991f08e37025c03d958b0aa206bc316857d253247c238acf7720263cb43a590928df33f747f08df52a523f2a371cfdd1fd2586c1e887d30e52027c6fa45658916122471c8ed32abe405209bc09700f60eec03785970afa0cbc968813701ba0c64a6842cd834a01bc01e805100460eec2a885870b120de41ba91c9059a02fc0af82d10dc61e6c0cd80910a423034ad4847b068229342b246e382be03741dd806f0b2e113404794d1240a152641b89bc85a30eec457813922c613142dc82d1047114868498e371e5a466480942cd807a0694028806f0aa2161c8e483750776165c011815f0e0e1c0c3cd86c722c61afc8a594bb059911ce8b187a705a50b36a68844c834b03340d28075077611ca0d2c03d019a52b403a80950046562c1dd85510b0e16241ba81a504b21e6c00f819b059a057c05b80dd0262038411292f504de180433c86150b5e29343158c0d060b56bc30184b6859b1e6c38341a58b1215442c38375019a01d404a8023007a562c1dd81a502be02dc5c5830503b20cbcaa4813101c20b342908b70859b08940af94ad099e16bc07d86790c020b3431683e90492448c2a44305877601d43a985510b0e0dd4011815f007a113409c914b22c6179c2d980fb0ca20c1235ed5af16c11a9ead78b1d0f622d8a350c6a115e90b36166900720ea466479046a193e62bbc57b8a1515e118ae79c90271c964664856462393b227dc4698b0687172bac57689f115ce2854572430596e2061c1a093b72b520c1479c89df01d62b9a0d2c5510b0e0dd401e80cd00ea008c1dd87a302be02dc383867d2a92113409c412b88de258c6078c011fba1d2c64a4023804617040d283bb025615e48b08021074d04ae01185c1034a20ac01e827700f60154ac583bb01e603e409d860500de02fc2cb8623071600d40b8819102564bb46769446825756a431585b102561a6e5048b6d154118ae2d1862b0d1b2aa455386e915051a165168a31148e21e4524462b805a04aa311c021003d183e36d8b1089ff56a424e41a589fe069414d860f027601bc01183bb011e51a490285a50b460c6414082d908fe17dc20e45598b62156230dc917004e266a2a4c09f1c8a1f5c71f44ff834a00f402a860f0276154405f80230b8206bc0d9940d194e)))) (q (q (ReplayFast.packedGroup 6 0x15742c68693003e00a41c4916b106e053413f808f08de495c1a7410f842a1544aa880d9048e47c2001c24d007a006c10a80552b76005cad484cb023e194c0bf855d0ae6000c0d0819305fe26e42d8810f1286266c4cf865d0c35043e9688677003d000e2b9803d0036085402a95bb002e56a4265811f0ca60314ac5805102fa128c03788d725a204d421185b104ae0a6c0018271021d000ead482ff0582053413f83d10fa61d340908003025a3dda12bc2152b764b442118051018a562c265817d04ae09c47968e3721264ec48094257842a06b417f802b05b619dc968424d8036015401e82152b7608d20c3c1f304d60afa02ac017030e00f4028806f23920dd41dd859700a9061e01e84cb030e006c32b85750afe1c1c11ad5a9042a2a920c3c03d003615fc10a826b05fe0a2c2ba81870e0619cca1f4187807a005c00d811f84d607cc89582be80ef15449e785890d4a286a00bc017007a006c10a958b0aa201dc08f858b0b1e01ec3528693028a11f430041458776104c21f847a823f006c0a8803d003601dc00b8551030e051423e803d01b220dc08f4145807a0a442b380cc81b310fc5994077872e005c1ba807701b2033208fc3bb08f610641ca40fd905644d40d740d981fa496a03bc03d003601dc1cb8187002e47741ba82152b160eec2c486a50d26047c3004077807a006c1cb8187002e47741ba83bb00ab587c365824c802f01540a2803d003608542a880770b16163c03d8693002e08d203bc03d0036085402a95bb028a01dc2518151029a036211ac55123e2070e20581ab812603320a2c03d00360854ac58551012e0514968847d088a111c0c3929928a2070a0c3c21504ba0a2414a8405040249d203bc03d0036085402a95bb0aa2061c2c5858f00f61a94349816703564b4400bc4490be20f841b29205002e4e0c03b905704d62f5c1a741ab803200ac89881b117ae4da20c3c03d0036085402a95bb0776154411a8693006e15cc2c893cf030e514496883e1143a06aa11ac055007a006c10a95bb26d6033c96884cb035603f455b81d19056194c17f828b0cee0b6a0d5c1510199061e118916a819f00640158347129d015600d80cf0d3e0e5c02a847726d1059e41591a5035d015600d80cf0776154401e839700aa10142bf821502ce04ac17d81ae82cf033c2bf803d003608541359383077615442bc86450d3e562c2d995a9166e42e40c340cf819e0e5c302412b97ae217c10090c5038e16f2090c7290e9a026c71f8dd91eba3722067c03d003608542c4812b03560664135825909460eec2a893cf00aa0e5c1bc8121019e1afc363945125ba00d406f83e30ef904cead48c0c824304841aa86fe824320ac37f81208257006c01e8215027e0bfc06789c90e05033e00d803d072e0154067412196e20362067c2150b12128cad4912b181a036202ac14d0037006c062801b072e024c968803d0aa2157402a813d029604ac23e8121087e033a090c36500aa04842b985c1007a006c10b839701264b4409e8281029604cc3cd8a652b5e2a3a099c055024215cc2e0803d0036085c1cb809325a204f4140814b09961574098827d03420a2c64f95a90b621a1485081e91b0d04c65328fe92b5e1a32090c03d0aa2006c10b839701264b4409e8055029611f42ae812b0176014c1dd858d074e51441f288af0c8e048420083451529048601e801b042e0e5c04992d1027a0a042f28365004d03f62d491d880ab006c1cb809325a200f410b83bb0aa21e1c2c583a70b8204cc928916117ae44d49c187fb0bfe205409e836500fe17940d287150dc251d2013ca7f14d20b7c53b401f877601bc2cb8051248600d412d92d08037009c02a806f007a014400f84cb2b16006c13e828f01fa15d40be8021021f100431492d081fb00f4037805109961e6c12c83bb0b2e128cac5855102be025c0be84010afe07f409880fd0c2a56a4606812081fb03840fe86bf02cd006e0138055007a014400f84cb2b16006c2ba817d02bd033e26f94508037015405f802700de00f4028801f0996562c2a8815f012e05f492183750b06006c0478373240a1524067401b812e006c16840cf877601bc2cb8051012248140c9810f29a1009e0138055007a007c0378051033203cc0108034804f015401e8051003e132cac5817f0aa215740e880cf0b8215d42b9817d2b7203f4532916305020b648f8865b22622314466802711d103f67f4894f026a09ea067c1d1003e0eec09d80cf01fa15fc8bc88df074d03f61dd801f0aa211cc5328fdd1fd244acb0d8c0c819f015405f803d03a24e2c1dd806f0b2e014400f855d046a1a2c0679451052611bc921963104722302067c06f00a2132c06d80fd07be033c206834b0056023c0d64235827601540e883bb00de165c01e8051003e4dac910870323921fac35f8a6528a2036c07e83e9041107461dd805500de165c01e8051003e15440cb85830b0215dc324847303a244ac11a861517fe132cac583bb0aa2039c1c4824d823e514211ac4ff09c1074601e84cb24421c0c38386bf0cae0a24a2880db01fa00d41f48209033f0aac173417d877601bc2cb80972486074202ac60500a9047e209847a81b305f413f4055833e0eec2a893cf007a007c26584a32b16033404a807500aa10140af9299081a03643cd84010e0e04c40fe861509c2) (ReplayFast.packedGroup 6 0x453c05b41358ca60a348d2803d0aa200bc3c380cd078603f441582150006028c096857d081618dc02384fb253216f4112815f281a0fa4104849d0c060c141908e0f102e357a096c03d0aa21e1c06683c30c6e000c2c385b3190616e41ba84fb12ae08dc31d844d0272057a051c215014615f4205867705aa04865eb94130ea5028e1e185510b1216cc641821509f617d4262402f807a00bc10b80030145029e03f80a703de51d2053cb3d16761b6c59c402f800600bc2bb80a386be01a203ad037209a35b47fc825f20a901a6ad48a8e80372ee46268c7118ee006c63d402f800615440668095078614ac51f80a50b0600ba026d0311ace411c827825f1fe500be0018551263228fc4dc8047005e0d7c251804d18fe007a026c4a3029a029c815402f800600f426584a3008e00bc2bb804d0ca60a2c0a8813d05a600a47ee8fd71fc23f2412f8d46809b00bc2bb8575007a132c31b80030986128c02380cd08164a640e882810052007a017c03d0aa200bc1cb82170b1900be001850f0aa200bc2c182ef019900be41580030946011c2a89319147e26e401482ff003d00a64158a64803f3f746f98fd71fc23f2400dc04527fd000e01e855d0006006c2e883bb09d631ac33385bf0aa245cc9e784c72b16007c28f86c5036e14d4967861928262cbc300401f8b7e0eec2a884eb22e631ac9e784c7255a562c9b48a112a4212c40fa81b7082e335200dc55d0ba2000c2df8551007a131c1dd84eb18d645cc9e7943926fe562c00d851f0d8a1b2c0db8535259e504c1a884130c9a075c066401b800616fc2a8803d098e161c1bc9339077613ac6359173279e50e49bf958b00361afc06684eb077601d40eb8351137a0cbc29a864f0c960a8c20b860080370eec27591730da617dc2f383cb077613ac8b9807503ae0d4453389bd051e0cbc86d4003808e1574001856d0036007c201809500521aa4017846f009a258c60796310d323f72017c3bb003e006c0378597000600a434886a3007a562c300841320f100a62ae85d100060e4c01e801f080600ac014801b0ada562c2a881552a560b4c30a843708c654ac1dd806f0b2e014492b907d29a204d406081b2803f00f400d8051000615b42ae801f05260a542378069248632646078be92c6208e4175401f8036000c00f803d005e00ac0518051024215cc2bd81b503620ae40a78bda8243000c00f803d014600bc34e8231024215b404a916b025904868b58fe8803f000c00f85c1007a0a1499581a70aa20eec051856d005e11cc049819f0df1007e01780a300060e4c2a8801f0b0e04840a28fe9012a000c2b6812c828b00f4118801b0776254c2d1808f28d104d623183b702d90486017803d0036007c0158051021f00840d9401f807a132c01780a3000615b41dd85510ca2007c0d3857708e6265c0cf8fe8803f00f426586510036000c1c9936b0776007c0d0808f28d2168c4a98fe911d2233417288c4803f043c00f8fe911d2233417088c8803f254c2d4801e821f20f400f402f807a006c1dd806f0b2e02fc00183930aa2562c68691f1087610e4a288587050a04d42c78ed9014615b4087832f011e00ba087c43b00de165c21c94510f0e043c0a2817d04ee04b42d8811f024105f622e862c828b3fa4ad785b0821f10ec037859708725144140878700a220ac65381b3003a043c7f4812d9da23ddc007909a821f20ac0878121023e1272090ce1f1d720f64831411f891238bc764955f2015043e7ee8fe12b5e04dc1cf87d3115a1ca404f8df081470554001401f919a226c12188c08037000c00d811f0805006e051801b007a0a4c14d8121042e007c2f58144803f007c08740a38036048400183930aa204b403d858708be028a096c03d0036048410b8003025a217c0518439028b10741b294170199028e01e82170726028a096c03d003604840018551042e007c1c983bb021e1a8c2c38365025a4b74066960d069904b62f5828f04de1074a09834a821f00f410b80030726562c0874121807a000c2a8801f0726562c1dd858b0b1e01ec686811f812a06aa00fc29d003d043e76c80a38816033200dc03d0996000c1c9958b00360a741498ed90145006e01e84cb0946000cac5855d003e043c00d8ed8821f000c1c980a38386561a00fc3bb0aa20a84a5682391c8d006e0518788802f0854a58839703f5000e01e801700a2006c10a8003296206041dd806f0b2e562c0a6801f07fe03f40c3810f023e0eec36681210c02104caad41218aa21a4c1678614823f014410a94b10bbe0eec03785970546106492b834b011e4a9a087c27300ab1a94316401f807a006c00181812b52007a016d09b21263ddc835821d1da1007e00b803d0036085400f808f151d007e01e8003003608540d78551003e0bec2c7401f807a000c00d81812b52085400f85791549007e1ba803d002e000c00d84f700a20ffc0c095a9042a06bc4158273254e0eec0378597018a52c4ac585510aba162401685a3003d00b6ad4882b156e2a8417886850cf218041f3806f01220d0485085050a122d7200fc68d005a18aa001c03d002e132c02a801b042a56ec08f8653000600f410a958b099601441dd806f0b2e043c0d081ed003e01ec2b9814501b20bfca2888371176242420c85ee803f00f402883bb00de165c10a80c5021e064cadd84a30aa2)) (q (ReplayFast.packedGroup 6 0x100c001804704b220ac09a952327ca096c012815e84b71b3418c4135844a453c09a8a391c2e3fcc34c8f5884b307f401180a502c6091c2be840b087e102401e8215081e15443c380950806000c02394132a46453c2d4943d2a0218040af940d0c3a029c51c9058848f00f40018047035e415c4159523229e16a451c8ab720b1029601e855102c61e1c01181fd012a100c00183bf008e161c2c48375042a082405281d917ae217c0cd81c5033a13c415e882909f617ec2fa82d5295616bca91805718fe08766a3929b1be502960238003007a02542018589042a08249db882b0149082682c8fd9208e1a0c5a740a5808e000c01e85510f0e162410a858706ea504c85f8225026a029492d4163807a008c0fe80950806000c02384a3041215d42b38b8d189a31c40b18c89007e122ca50420983fa154401e84c3012a008c26580e70b062a520fec03d0aa207f43c380cc83fb07f42ba803d00460efc2a880cd01260cec11580d883fb00f40fe8217019907f69b58397019906666f98fd71f92466477c418fa82611340d980af02f2191a08fc1f3031e53440368117070a057a017c6d72369008e001835b008e000c01e802f042e008c2e0821502421c0c052d16318fd00be0cc803d004617042c493ed06f2154498c93cf000614ac05286bf28a2047c05f81a7005e1c1a0d3d38b0411064e02881f303261a54a684199807a047c02880230b82154498c93cf0b12000c9f680a50d7e14ac1cb837909464cac02380bf029a1ac40cc826b00da00d40fe8137826e35dc7f58fef1fe23bf436b8bc6826f38547078e131b5608746e6411f8006008c2e0835f152900be3cd82bb01b601b42004023805e031401180bf005d008e02380032086008c0238003023e40aa098c82b06b644d4971410f8056043a034ce151b56003c6e6402380d20e4c2a88047007a000c09880230b0e085412c8321026e069c2d1835b207a2c3c58485031615069e1ad807f0c1e2c3a09bc069007a20ac10a849d0ca2179c0a082d8804708540d38577025a04dcad7832100462ca44dc86dd165504de096912b16e226e40118136826301a41c98003007a011c2a8858f0946130c265813108163b6410fcbb91aee3132098c047000601a40f7821f02620554ad7832115121b9c543421f8aa2011c0018069072600f42c781ef0996130c9b58131043d08be5f38bb9189a557c638421f929e16c431c8ed9070504c62a883932256163a034c02f018a00bc05f813100d2087c01741379fba37cc74683fb026d087e0238003007a085409681ab04b2091c10f89b9045e30342d1832116362c642818b1e845f20ac24e421f808e000c01e8215025a091c0d582590b620c8431f822f03b2087c3bd91bf10461f64379868307a240b2117c82b00a206cc24f822f1636141458c42599f923f746f986d71fa504c601780bf026109365558a830dbe2aa2098c03d0006011c09889b9025a09344158259048e1a3212cc14d04af04fc3c0424d94ca565c7e48fdd1be6557c74642478aca56bc707902f1fd61fb481642319c1e40bc1928ea88263011c001812d00d204c4ad485b0826303f401e4069807a000c023813100d208540d385770946007c09689b900470c840114209a2aa0822034c00306b601a2104c55106e215d432341fb80060d6a0f7d03703a338747fc955f1d6d070e51f85b5078608e2098c003008e44ac098857716e204b2098c047000644ac55b812c81ef385c8238ff3232e3c42052c55106e215d451f402f808e000c01e802f06be054c1c985510262161c0a280cd01ee02541e1840b0c72168c05284392a020a645eb875307fa2d0430f9412828b40c470b904f2a523fca07bc02f00060d7c0a98131008e04b40538551007a08fc1c9800302a60334230840b050210e41e18095008e20ac0b69413016e089407b8e1d1ada449c82c40f78c6e0e4c2c3823f06be08948a781352a0212741fe80f70dba1b945884131807a000c0178047019a132c26184a30726102c76c8bb9171a4b0c626402f80060d8c01740a3a062122c8234073a062385c823904f1fe65854788402f807a028c2a8802f0f0e000c0238145026208540968073033606ac51c85a3276d06ae70b9047209e3fcc3f68fd880e700f42a88787019a0f0c04a8003035601cc05a941317ae0294369857d0bea569a0d5c03d042a26e406683c3033e16a405b419f98fe1382098c145137218e401e8551005e1e1c06683c3014616242d4819f026206ac5eb82b9198506ae82b80b6833f565c13580b719862f5c82b417d9be64f547e44167857204aa0a2c03d0aa200bc3c380a30006011c053812c82433f746f98fe12a523f22051c00306c600f42a8802f0f0e033441580a3028a048464f4145807a05142a88787019a0f0c001840b0afa059c2f385e9110e1b4a0b3c03d028a15443c380cd081615f441589b92b2e0f0c00180470ca60a3414586d30bea13ec2db822518fe04d20a2c82b02ce06bc2f38bd70da5028e01e8551005e1e1c0018047014604b681b8e1d20aa0e7c2ee40a38aa200f40178787019a0f0c0b680fd1056085400180a3008e04b430e814501ed05b615e812a828b03340bf9413016e08941c58135093a1b9431141359fb237cc8938d46825b00f42a8802f0f0e03341e180fd1056085400180a3025a4694a0981352a02) (q (ReplayFast.packedGroup 6 0x45ac10a85510c22063a051c551230e453414586451216139a03fc01f077e006c2ae804700060094011803d0aa20d7c066809500fe028c057857b0af2141c19d843f016a217c5eb80d9019e15ec2f4918915222a5c2818a9281b30a441508200819f1804a8084f3229e37ac9c19522816b0d7c51c9057229e548a057c03d0aba011c00180250046006c00f807f077e15449e793b71052217c5eb81cb231a37ac2fd85e90bea1abc10a934b27060efca9185af2955028e8188d6720b2385c05180a7a5de0f4203fc82b230e453430c8645035e1abc2c2840e803f01fc0a9803d00fe15740238003004a008c00f867b015e029c062807e814f085c05340afa06e4154141904c80ff15740238003004a008c00f914d0036033c057812d016a15ec05f914d06be2f5c9b4807e815f033c2ae80470006009401186a9003e02bc2bd80d8816b0e4c2a8858b007a15740238003004a008c354812105f202d419086390b4e168c46695011a19033e2ae804700060094011801f003600f406782150af616140ce812d0356036405f863481b304b409080cd0642023c58640cf815e02fc2ae804700060094011812d003e029e8a680a6815f011c001801f019a02bc09681210642023c53f40af829a011c001825680cf498c2a881b5093e191a00fc047007a000c2ae8025004619ec00d801f0af606bc415806700a658749539057012654e405740b586422a1c3708a8a815f03140a9835f168240c48278283208d019e01e8067003615740238003004a008c00f857b035e20ac09680bf014f0d7c03aca8f152e1bb453f4067807a000c2ae8047004a008c00f857b003603341ad8051036205ec2ef81af10562d0481e401f803600f42a8801f009b0e5caea401f8036011c001801f009a02fc1af93b70289013600f801b000600f402380cd006e08540968121009a0c845928b270a1228ca026d031209e3fcc70b86d72ac100de028855124c6162c953905706f2177c0578646803f15740238003004a2134011401b8aba011c0018025004600f42a884c3099615cc2bf801b077e039c04a801f021619a200fc03d0aba011c0018025004600dc2c085510ae615fc26184cb0036039c01581ad1056025407b916b03dd006e001801b021600f40d0855d008e0094011804d0ae6160425180c500ea007c348821f00ce029c0478026814f26e418985b4804f009c090407f80fe02d40c44075808e000c2ae8025004615cc2bf80cf009a031425186a9027e053409b40678ae615449b48067070228fa033c19328a1006e001835b0035007e2b985810946007c2d5812c80371544001855d008e009401185810ae6029c00d80750532019c82c85ab1fb101d600d8551007a000c2ae8047004a008c01b8573014e013403a90591fb20c8458640758b76019c14693b880371544001855d008e00940118573014e01342bf80cf0d52031400d829900ce40c482c8ff31d62028ca258e168037011c001855d004a008c2b9804d018a00f42a88037014e061c35484a300364ee2026c0030aba011c01280230ae615fc067804d17ae042c9b491850b6901362a880030aba011c01280230ae6029c2bf80cf009a01d2067c5510786102c3218a3e80eb0d7c2b984a300ea26e4333936922f20a640a08067209e3ac47ec89f51eb101d61af80cd02a601fc03a8b37016b1b94586404d8aa2000c2ae8047004a008c2b980a706be128c3548151009a019c14c936912e628fa053d1870a1e0a341459369038501ae2458489208900962378c6c8047008c01285c12441009601280bf004a01ac047855100460efc01e80b5019e163c115806b042a011c001878703de10240128131023e100c0af80d90d9a029a06cc1f300da0e12067c03d008e000c2a880b50f0e033c2be80fd153229fc54b86e903dd01ae0fd855100460efc01e80b5004a08ac02380030f0e04c406c81ef00d6047e4b6893d0dd225a2035c5510b1e085420480510f0e0efc201833b087e057c04892e300d609b41fa806c81b300f401280b5019e01442be90570121033e01280bf008e000c01e8551016a1e1c2c3858900460efc01293cf06f20e4c10a80cf0d9a0d6c028811f02624edc10440cf8aa2161c1ba83bf0006320c2d984e709f60a6c28a85fb240502d6001835b016a02fc01240b5804a031405a85770aea00f4001804703de033c01e84cb0986008c1df8003008e154419d84df087e08bc06c40f78aa2024c1cb80e6816b00f401183bf0aa24f3c0018a3f0d965144295802501ee031405a40f783e65344036841501be044205ac0470006009401e8023077e15449e780d9016a160c19d81ef2256265a05ac3bf0aa24f3c29584a326d6069c1c9882b014a0a34136806701ed029602893b8804b000c1b180a5004a2f5c01e855102c61e1c01181fd026a08542be819b016a103c20482d703b202542018003008e16a4a918057043a127481c904301eb122c81540b5808e000c01e802303fa0254201855102c61e1c0528025026a08542be8409081e057c205843f03b20efc095816d052202d4a918057014e35b494d8e1c816b066c04a914f016a5404197860101ea18b209ac02317ae0efc2a8949b25e604d40b382b90b52330a09ad49b007a4e0ca9185a924b5009601180a503fa058c123857d081200f410a840f05b2102c2a88787012a) (ReplayFast.packedGroup 6 0x2d1a045c67508e501fe0ea833c80f744ac07e4075898e1352039c63d018101b65e9801680d30ee428f40678f1602e2026c0392c5d00de37e8c8080630e4c5ea402f80f615a2013c2a7142d008e31985f8803f530c590401d807a005c263802700a207dc00e801f021e100a00fc047000600f400b9439003a15442638141047e1e3c01780450046053c7b18230803b005c01e85bf004e07dc2a8801d003e0efc36284e703d60efc01e8017098e16fc9a484c10aba011c00180250c9600c43459109292d00c600b85bf2441007e0238003007a005c0139439098e00740c085bf03ee4d24260855d004a154400f8535006e1afc8b185ad006219ec34b80670c02013404b95fd2532038419d83e70b0a30441ff404d805e40e402286ef205500c601e8017004e131c00e81f70b7e007c0188534806f005c2df801f0e0a0072011c6d7205e0eb4754401f802e16fc01e84c7004e07dc00e8181269213042ae8047000600942a8864f0c96007c28c80370d8e1afc37a86010b0e4c0c1b88379004616da01bc0170c96193c0238003007a50e426381810b7e07dc9a484c10aba00942a88c6b0b6a0dc41be838124c6161c34482f50cf6180403380230536108403980db25523eb41f493d500d205f2011c051047201b414f81cd0842036c039401f803a005c325864f0b7e00f4263802703ee06049a484c10aba011c0018025009a0a6c3638421006e1a2c300801f2532038403983e701f24b8a00fc047000600f400b9439098e00740c0802f008e000c00b85bf007a50e401381f7098e00740c0855d004a4d24327804d0d8e00dc33d806700a2007c1be9321044a4e5c393809100ae008c03a902a803f011c00180170b7e00f4a1c802703ee131c00e855d004a4d24327804d0d8e00dc33d80670982192c345801f0c0101ce3cd83ff089a0f9a00fc0030536108400b803d03ee007a033cfeb1fde37f47f88641013d01360fb80a4806f005c2df8703003900be0348df2803f124c89b83e6803b011c001803d002e50e426385bf004e07dc9a4805109821574012801f006e00bc026917b00ce0ab433386af22c213240d98585003a10240af4067a2f60efc00180170b7e1544273829b24060fd2026c047000600f400b9439004e07dc26385bf003e14ec01b9043005e0efc2a8858706ea013436686cb00ce028c8a54067811a019c0398dab1c2637cc3608dcc80e74f541f4815f281a03cc29740679fd63a5c6fe83a30bb9013601e8017098e15442df858706ea0efc41b84e6805f05fcad4802f03123034333925122c250340cc83210d3500be81b8e1d005e3fe201bc017007a009c2df832b05f61cf200fc017007a131c2df802703ee01442a88037003e242c2c38371259e06cc0bc86470a324b8a011cdf31d1a3f847a1804501fd007e01e8017004e131c2df801f0c3207dc9678655051a0a2c97182390a3216d200fc03d0006005c26385bf0aa2161c1b88c832642139c4428023051600f400b84c70aa216fc2c38375008e000c0139439006e07dc02892cf0eaa554cad4844d003a127409c801e806f131c2df821500360caa013c03d002e50e4066402385160a6c1df83750a2a107c32a401f9be63f747468fc91fc20114398401ba59e43cc0fa81ae802f005c2e0803703d6011c001855d004a008c00b869d0aa200f42e0801f009a19ec00d8037004e014403392130e0a1b1ca68835b12ca20a454a849f231a16b42c281170cc900de033855d008e000c0128023002e1a5c897402780ce15740238003004a005c2e0802300fe07ac001835f00ce15445eb855d008e009400b85c100e60f0c0e282b900461a7c01e801f009a1a2c262807f0d3a19ec01385850816006c1af8829231a2dac09d9039006e40aa03fcbd710be1bd415e8957218a071c2da406780fe005c2e0806703d501fe2ae804700060094011803d002e170400f8551009a019c34e867b00360d6c9db40738aa200f400b85c1003e01340664067803e15740238003004a008c00b869f0b8200f42a886370dea019c028807307861e8c64185b3093e13ec0d9863b0f3501ce01e801f00ce01442ae80470006009401180170dea170434b807280eb43549fe90a51cc901ce1aa865703660a34145849f097d019e2ae80470006009401180170dea18dc2a8803d0b82007c026869f0d3a19ec06683c30f46320c2d9932109f618ec03380fb02bd019e112807300ce383c7f5902d23323c2a033c0371ac6449c709403785063fc470a91991e1d007e001835b008e000c2ae80250046005c2e085811529006e818904f1fe6385c8238425008a148a00bc037017600dc062803d006e014c00d801f0126100c2ae8047000600940118397077e141c48284090aa208ac00b9141042e052c2f28715034a03d481c4037803e15740238003004a008c01b840306b623442bd8964806f01fc05f800306b615740238003004a008c01e801b003e01fc02880370af615e4033914d03de15ec03a4067877e15440d781b10c4a08ac015817b0a0e115a01bc07f003e0efc2ae804700060094011803d0aa200dc0f68067042a191c8c685e90bea1aba033c01b007a000c03f803703da0144033801f007a06442a8858b06f24d2c1df800300a2022c01a80a3821a11ea01bc03d0aba011c00180250046006c00f83bf00fe028c028803703de))))) (q (q (q (ReplayFast.packedGroup 6 0x513c3e880c521aa497c6a240b5872e0864052c7cf1569010e01486d90aba11bc00b8003008603140528e871a1e07840ae81e51d29029600180c5073e122405a83cf0faa1c8c0ae93cd014a353a05ac39f0912350402c83c8808700a436c855d08de005c0018043011f000c7674043873e3ef4021808f1fce0296113812e811f0e7c24483cf0fa61edc3f4832702ae03141748d231b1e0fe49128607092e128c1294043873e406ca2787d121aa0314acc8d5a8053010c71786d90aba11bc00b80290086000c84c808f24f63a02047c3a10db2000c116808f26be527c39791bf0d66092cad786eb0d5208f456c408fa3263e42046c7b9272d010e36c855d08de005c0018489073e010c22980030db2157423780170086378c1cf8489079e01fe2f187d280870e7c244807f011e122471a8043184101fe6f68f9528963a1a014c6d90aba11bc00b8003005201fc04683a1014a02d46d98ed30916527a05ad1931c7202be10893be814b379c8c98e80811b3f0c72190ab0a9e3b7203fc08d00521b642ae846f002e01fc051c39f0912114a048c01508221784a478796811b1b642ae846f002e00a403f8327011a00d473f408d8db215742378017005201fc1cf8489045a0f3c3ec8825011901fe1cf848900063ef403f808fa93e36e203fc0031c6a012c2b040298db215742378017000600a4a2683cf0fa61ca403f8e0526be3e4203fc02900061b642ae846f002e01fca2683cf0fb220940018a9b011b152c8f7407f9c163a9480d854f1f2901ee001906880ef152c119923500d751b42ce403d891646ca01ac54b0c0d006e02c823327f9005e00d81530296054400b8fe9027a1c5200bc01b02a2005c1cb800302a645ec10b918300d618dc30c803d257d006e00d8034807b131c895401b807a053c00d4075a0d2464c7fd401b807a006c0018017230601ae0c4806b0dda1b945b9406b83122cac3708b268037005c35480cd0f36006c0fb914c803718dc0668051002e000c03584c7003606cc2b8802b02f601d4949406b8d46194201ec003002e460c035814d007a186435790f30ca24b3c0fa84c704065032035c003002e460c01e80cd00a2005c001861900d6131c0fb801b042a584c2c2879b0d5e06cc335802b067601d65e283c480d7213400b4047a0e6121c83d403dab520622014c48b0912405200bc0172672085c0018047007a00a2023c003002e131c03583930b0e57ec99c82170656033400e804706422ca459586dd163901ae00b9339042e0cac001803d00d600a60148e1d1d6e417c8c98ff880d7011c3e5823d064201ac01282291585009681a8025200901ae190823d002a01ac1e78ac316521f4c54d86830e524e5c70940479fba00547e48df31fb6464c746403d802e4ce410b80cd003b0d5c037805103ee024200bc01702a6007401ac003005a00d4768955f1c6d00d68148e0d289a31e2014c0151c563b1432f9006803b005c001801d16e2265c31c86cf0bee179c2fa83fd078a0e4c0018b710f9e57ec2c3819703521b5436785f702820a6c4cb80cd00de00d40a780e2803b0074895813101990076001801d01990096714865f1d85005e0128017000600f41cb80c5042e1f3c2c6813d0aaa0b641af8029033d00f603a8025002e000c02386d52bf61b3c14c828b0bce19c427e8653019a000c1e2803d132e0cec2c18077149a023c414407780ee06ac1ce84b6808f03340128047019a0094895813080ef3f7400a812080eb0094066807b026600f2023cb71007b000c096839d005b42247628e2b2326401a012c025042e56a4552402980523fa4ad7824c804b0334ad48003003a3034290813b00590076895801d226a20ac028806f0366135c328865906a217ac37d401d86e20dfa00bc1550469000e0238003002e00f426385bf09821574012801d00e201d436280950aa220fcb0f843480eb005c01e80030aba011c012801d287201d42a885bf00e201dc26083c3012a4f3c03f80bf011a028c2c2840901ce18641ae8b47017202940db40a3811a007403880750aa2005c2df8077007a0f0c001855d008e00949e7807f2872028c05c81b701ba029606b815e8147000c01e8017003a15442df8071017e131c2c3837506ba2d1c29b92cf2826548c2d7925a811b007405f8017000616fc1ae8a9480ef0f0c11b82b080eb00f400b807506ea131c26080030aba011c01285bf042a00741e18077065601c42a893cf017e0d7400d8b470a6607d404686cd0b5e330a046c3c32642120c11b8415192101c600e80bf000615740238025014a028c34b80170b7e154400e83c3279e00f4260868b0c02131c0c087a300fe02bc48580710b0a102c1f2808c80e3242c1e184c1016a06dc03880b706ba42ec29940b592160f0c82b9521016d02be05180030aba011c01280a50d2e005c2df8551003a0f0c9e7803d09821a2c30087a303f24c84057858508160f941f080b5011b023405cc095036e01c419740b58c9e32440388110815f005c05185bf0e0a005c2df801d0786028c0fc85191529029600e80bf002e16fc0518707002e16fc00e855101461e8c01e933909820f0c001855d008e009404a93cf03ae131c327864b06ba0a8c03887030d7e180406f832f0a6e16bc05b40a3803a02fc00e80170b7e15441e180030aba011c01293cf00fe0d740ff408d86ba) (ReplayFast.packedGroup 6 0x3b3c84f87011f7903e605f80f9000d000611683af0a96178c0e08735000103e675c807100e9029611490fe800f03f48078007017604b407e91af1d35001e0038155021603f4052822101f21dfc53d410b8282001a07cc22122c603e40854169a37e209486a80a082cf580c74d4163987a3a6a03bca9b00ed052674d8f01028b01048fe412d9ff603f600381532b8204b407e80a5073e031409ccfd31c6504b60038153025904de0448d06826b39f4099d2fd1d9d04b609680fd014a02241cf8fd31b5d04c600a8daa825f035c853412da35e03f2095c0ab1c6104a672494db1b8d0486022963481fb03f4833411783ee2f1207ec0891d72001c0a980fd0149044650588130016538206fd3bb1c3d001e003900f000e037c84740018002440207dc0fb1e51037e05280df0112001c766839f079a1f4c3e887b724f23ca487580fb82763dca06fd067000f03ec80480a501be03ec003944f0fa6469c08880bb146a0544745411181be588c05240fb81f6022410580de81f7037c0528425064e0e7ca87944e81bf3fec06f906081eb022475c40df81123ae40528327075a10942a28227247a002c27c404b864e012c92f40bd85ba1a1c5568ab324021c4a003c0bd000e029406f80f501ef00546fe40f5802a3fbc094944e81bf02f405280070112037c19380151c26121408b40df873e011400a8111236502f600380a5017a022407d80bd014a022406f40bd81ee001c0528dff1fd60e9405f8c3d1d31001e0908e2d0242001c04480f5014a121405e4121800e048407a80a5073e214c022939723661cbc3938485237e209486a808902563b1c8488cad19620282095d37f187a3b52090d5c1000f03d405280071c06513c3e98425090a0e7c4c9930e800f029407a8007201103d6052812101e903de052812101be03dc677412181123fea08fc015207d045e00a85452c06181c7564111890a40e2003c39f090a1094a2791b30fa6001c987410f802a3842086d4fb0cf600da085c221154903de6d6805901ed03f606e8e1e81f736b4707806501ef03dc71040f993da11b455a40f789f236b2071c0e31c4103d606f8e1e81e7016427c40e3987a3aea070cc8b191e3ae4050906881bf3ae406ec3ad1879036e3618704814b425c0529063235e3b2206cc001060d035ea3081d9045a17cc251853709b2547c41088270e521cec8dc40c18fb203043e840cf896a0c02066c22d2a3d030605991bf104a23ca05ac72f104a46fc3938c5f1d3e23cc81040a58112402a050c53f045a0ebc2f9946122024364886930b291e166c0df937900c20c449304081a22246fc2a28047044e54cc8c74077847a2972025c73b0ba5011e2a29145044e538c8e240438452178c9034029807e4c2200bc0170052010c0238fff028201dc7b2800320f601140258fe100ff028439791112a49012e354804b017e35ca025c00320f608a489395a120ee0cac7d54047808605040218029002e000c023807f1fc2012c05d8dd31752549203fc0bb2ada3814721807f017e33d203fc03f2b424c246f384a3056d011e0148017000601fc7f08321002a011c9cb872f237e092c11285c923b2414a03fc1550085011ea268c792041010e0149063002e00a402180bb1c5d010e00b80030052010c81080bb1c0a01fc02340778176388a025c0bb1c85011ea2693512029010e022809d0e5e1ca48df88250fa642641d0854b04520654a2040298052050402140298052011c35c86d90006012c7ee8321045201da025c047008600a41c9804b064e0eac35c86d9000608a4040806b014a10c410a8f3c8087010c0238029002e02ec7108dff084a0c9c040c3ab0309010e021802880973fec023c0170db2000c0239183105e02fc8ec938f06ba2d345a786e91619011e01484890d722d8a021c54b0452178c5fa402980f6000c00b8489073e00a405d91b51c6900a605d8e0b079e1f4c39491e7017e356a00bc02900861b6464c80171f56000c83d80471c460314ad08d72808f00a4021800320f63af48c98ffe808700a402180470d7208a436c800300963f741908077958620bc595404b8db2000c05a4047808600a436c8003194a401400b8fb100063b0c1d680471fba0c840628d7900b2078412240478096000c76183ad064e055c0628f1f010235e2021c02900861ae41d58047012201da05cc04b04c6034405bc62701e102be9af91230d650246114806b8a9601aca4640778db201dc5f480171cf501de03b91931bc101de00b91931775011e02183ab0d7200a436c855d12c63a6400b80771f15010e01486d9000632948028ec31c52005c0228fb126be1c9c86a8043008e3f74113820d2385011e0018227259205247b44043800640149af872721aa41cc023842527623c7c11392c902763da2014c02902a6010c36c855d08de005c001909901223b4c0578e808123000c36c855d08de005c0148043213203149ad87d30fa21db486a925f291a34fa021c02902a6010c35c80290db2157423780170006024405a839f09120f3c3e987d90eda46fc05b832129e902dea468e7481231ae41cf84890db208b400a80b5016e0f3c3ec87d1237e20943f890d50fde2b542ce930b24be4404319849b06da05ac0b4806308ea02e48db84e5101a203c3f38090817302e4a4880c51a7902e60628d34816f08b41cf812f1f9a)) (q (ReplayFast.packedGroup 6 0x4861908042821b03140868001021d046611683a3002a031408c8df326661aca08cc01524763e6a086c015018a055470d8fdb1fee04261908227011903ee00f8037007a05547ee8321018a02fc00180fb1b5a010c76140fb803e00dc01e81551fba0c8406280bf030e08b408480fb1fd5042688695130e7103ee0468e0e807b007c07d8037017e000c00a80c5007a3a5c6d58ead1d6a011424583a1236500f601b8003003e03ec00a80c51c220e8c00080151fee412c022803c81f702fc75c8037018a000c08480fb1bfe38847078e291b7e44349d78734821300dc0628003027604247108e0f1c52373c886842b0661042601b80fb818a02fc000818681b3440c7cc40d7816640149638fb081674004818881b210101d638b8ebe806f031401b900f006e01d471980890165033e7dd8701213900de01b8e01006e13340c08074806f00dc0448daf235e01d205ecde51c7a2f0c067409f802a1c2a01bc08901b201d400f80d7013e00dc1ab937f003a4e5c3978481026a055405e409f80ea214c044809e81b30364700807501f6036603a8089003e042409080d91d1d04268d78dae81eb0e8c09540d9a72e1cbc24094c081af011460c40ab8cfe48ac293872d06da543203ac0c520ce01d407a8ffa80eb387c03a801f008e19fc0aa906080eb387c00f8fdd0d02011a00fc0c5003d00ce00a8fec803f007c01980359c6e000c05f8ed10002429a019c03500ea007c00180bf006602ac70087ad1c6a4d6c3e987b701ae4f6464380d91b41035e1f483f72add02ae05f813b1c021eb471a935b0fa6053c1938dd1083638b2019c01f00ea000c05f80ab00664f74808822d2b3902ae05f80a1808a557caa28ece80671724767401f80ea02ac00f8075017e00cc00a81d11c6e028478481451d4d00ce01a80750066007c06b8e01017e38b421b810f0772525c6d783a3021e01bc1dc8597177a37045df94db1c6218bc9bf84191c6a07c406795731789035e03a80350066035c07dc4cd074602fc0b140d7817e214c9cb872f0902035c21b80f90772525c0c083b900de02fc5f68ecb06ae18bc9bf834d08323b3c277810c81f300548f98fd281af01dc07c835726fe3b1c05ec0d7212100ce03a80330157403c71980bf016500ce03a80bf006638dc00a81d12026028600a807d10a602aca888357025e3b42019c01f00ea02fc01980a11c0236bc0848dc0814300d403a80bf014202fc0a440a1806e0ee49cb872f0e4e46fc41290d501560d5c317937f28d2106420984ef09d202f41278b7717da028466340bda42655fa055c853013f06047654037802a06047554033806a112c00f83ff00ea0e6405f80ab00de0ee42cb80331c02027c05e8b990886482c51e93a506ae525c23f866f083251a40f884ef09d20a8c01b86010c9e189415f40bd8772027c2219229241611fc3d6853d0d6e0f3409487d30fb2469c3db8825193649e486c8e52813f112c0af4033889602fc04f8149064e4e5c39787270e5a1ca424091190fa600cc7958fe707e21652055c01506ce1774708409fa452057a00fc14d003e38dc00f8075017e027c39487d327ba3b4203bc8532119007e01a801f01ca119403e8221154a04644ea401f80ea005401a804f017e112c1cc801f00ee3f940b58fd5022e09541e687d30e52469c04f8df11bf623c46fc4077803e112c1cc8075009e00d405f80bd085601dc08b816b0156403c06dce330167557c76640ab8d0e02ac06d8da91c162ebc05940dba39a14fc80840ab8d0e0c9c06d87ad01564d3472440db808a214ca24909e80ef00d403a844b0732007c05e8015017e05ac81f868706ce01dc2158327032102f609d804f01ca02fc05e811702d6302c07d868701b6372cb0c8f5081b702ac7b8407798923a5c0598ff6803f04ec03a801f1fca37d492c8f44803f088c225839900ea005401a804f01ca02fc00f818f00de0ee42cb816b032a0d5c3178bc528d2212420c85110a3601dc650834f0d92036c6b4407784461a1c03b8ab1155a2acc25a860b2bd629ba0b5c44b02d5063e215844b073200540b58192803f088c09d804f017e063c1dc801f06ae2f149bf946903b214440cb8dd709c63d049198e6e832f088c03b8aad096a3cfa00fc01f1ee5065611184d1003e2ab488e900e832740fc343836711c206469a69040817b00547aa401f8896007c05e418f9cca37347ad8181874630f203ac0c51c3e060405f8eb9000601d20c4c0012009061e00180248303387c83580bf1d72060403a408181021cbc04f408181023f720c2c0810e5d060601a818126fe488433d906720ca3fec256874e830302fc0c08ec124ee40ca0c0c66d0e2e40aa0bec22723f5038e838902d1d760ea4071417ba10e40dc71587171d8905ae4238389040d00d6062803481f3005481c407181a2525201ac0f9000e01c401a8e011c5e053c71a83271b8205540a08df51ba203441b7403581f2380407c8e2f01f2001c0b58071064e38b401a8e3482d7387c07cc0bf01f104b67958ecf25763dd207cc0f9000e04b4038816b1d3605e6000901082d7001ca9485ed213504b60038071025a05aa0b6c01520763b2484c8117178a08b4a3c8fb682d73b240009098825b03e4003812d02d60e7c7808bc7201105ae0388e9b20124044116843302763d2a096d52901f1042e0008ec681fb) (q (ReplayFast.packedGroup 6 0xdc01e83570f5a0c9c11380430b96018ca468a5f00d65004159870f22421364a2084670eea51a412583b90dca3912031c0c51c69010e06284ed1c6500f60a0803d1b4a0ad46f6403d8f5a1da419387011c922f3c5e58dd5058e05546fc403780064dfc05040359bc236b40b984ed1c4e000c71483af246a297c3b784d90ec243c471283570b9651a41dc803c805b00b4022801700fa00dc038850100ea438c2e58035013a1cbc39488250fa6018c7438e890742010c51b82fc80c7011404e872721aa1cbc8df83a3044e464ca3e94530496523c6188fc700c6018418e8766806b00dc9af872f22225234767935f0e5e4444a46801700e201d42e58037008e03140aa8109006901d60388037005a011400f8047002e175c04e872f090244440aa808d00ea12f47438e7529f6010c170938080eb01148c996351f8901c601b8077005900de0168045003e000c9bf80371f72214c8fe8e84806f4dfc001884b00e100b605f801f008e031400b803701ae01d42e5802d00f649ec7618227015e02460aa8fdc80eb01d403dce7b23263ec203ac17300ea464ca4691651d7d01d6761908103c601d201bc0450672000c9bf80371f5e54ec6664037909641fc01b91d0803f031400f80b3003e02fc03d80151d2e0e8c61e8001201e000c7fb407b9d323fac29c8f8a803f02fc00f403d9bc2388c71480911c55007e01e801f008e031400b807b013e000c2e58155018a033a04fc0151b56377c2768e1880f700f40628dad1bc2383c03284ed0752389c00180a51c5100f605f804702aa03e400f80c5002e3f7403d8025007a08a406b85cb015e00b203dc0030b8a05ec022809d0e5e12048df86b3298200de1138ec0803f031400f80bf00f6027c6ff401f818a02fc00f809f1b5a37847078e2509da0ea45318036803f02e400f40b381ee37fa03dc06f002a1bda037ce990166400201bce27000638a200fc04500de000c00f807b298600dc0f18764801b1b641ab80c5029e55d404e872f104a00341dc946909b20334808400d8e4e4354397882509020e8c808800d29f6436498584710169033e09880c5002a386c08c8e1c817300540228710811b011404e872f09021b6404681331d990236022809d0e563e8439390d321aa1cbc8df848100fa308405c9583045a48cc98591011fca32f4660808d291e07640ed800900c20c6c094828701b61c64131938701d902e6022844b198a428c7f38cc9296a15042a18141029e3dd409680db01721fd42474071819e3a0c6bb4047818a011a027ce8d1d6a39940388e56808f02fc0278e01009e3a6c023804f02f1011e0278e9b009e000c0238181201d013e0278e2d01b2013c07140d981b201140238015009e000c9bf8ead2c6a412206cc04f01b2038e085909081b3013c001908d10a6423a027c04f008e036407180030f5a222c6e040e381b2013c0238daf0746222c8d78dc481b73ca46038c031e56037c04e40d9808e013caaf91991cb5013e0a6804e814337a405083a301f636da050d5712611013e0278003008e02846d787ad017b0f341598e348143011c0278003014101de022954501f9013e0278047002e005403b80d920724dfc1ab81170252088c28b852d211e51a4557839b077202f4022939723661cbc30680db140d02f605e8db081b712d43068c2301be39fa06cc077009e011c00b80db26fe0d5c094851728d20ee40718df501b238ca071c045055205b206cc68701b20a0c71740db808e00547ea811f021e036634380d880ef011c06d908f00ee46bc6d840db808e036c07a8fe481b7038c06d40fba6e2369207acfe310a637d2071c68701b203d46d740d9808a477c2ee4047818a011a03dce7b1f722b247d74047817e038c6ff8e9901b2038c74c8dff1ffa01ec801867f008d038e05f80e281231ae404840e39c3e038c07d807b0256000c11e939722460432095c0030452089c761410d84960c847ee8215029a0ffc3ee8a5681f7038c00193970e5e444407d810d01c504a60278bc4821b000c8c9906881f739eca468ec281c7005c03d86d901c2175c9bf80e320ce01ec022867f024903862ed80030bb101ee03d8ffa81bf1cbc0b4872681b3000c0c440b3976e3e2a03dc01700f602cc06c80888167387c00b807b0166035c06cc5cb20d5035e9cb872721aa1cbc41291bf01c2419a059c5c520d501ee05f8e1f00f641a48c98eb880f7000c06f906680eb4e5c39791bf28f901be0378e7b1f6203647dc406f80de3b0c75482791d7d01be05995cf01ad00f67cc8e7b10363ec201bc0752061007e7d792c720fd005e01e806f006e000c00f8017017e0ee42cb807b01f6031411e810d20223a6c0008e00821b05540868ecf1b5e0484747410d877210dc0aa83930aba11bc36c8109045a23fc56885070676273420992c102821a8c16c8ac315b2128456041099c6a04247f340fb818a007c03d8037017e000c07d823d021a36bc716822d09162b42086c01f006e000c05f807b01f604340008e9d0bc61f4c9df410d80f600dc001801f017e043411e80fb232608a40218a5d06420854747410d81f6043471693bf0fa61db4234410d874202fc0008ec70916527c73e40fb817e3b3c71a955f202101ee06280bf00f6387c0008eb880f701ec01b403d806e000c00f803d01f603140aa80bf002a04346d58eb51d1a) (ReplayFast.packedGroup 6 0x52c10b81511536054c09e803d289a003c0238ea51e0e3d449e09020808f011c3e890d524be11e2007ce9d202a3f340078f4c808f513c74f8fe100223d3a01ec01b078e000c54d823d0772141c16c8049007a3f440238f50807b006c01e40499f9a3d34023c2c514a500f674d8fcb00223d2a01dc0bb006b006c80783c70006006c80883a1003631e4700402d8036403c00d83c700064044ad08f8c805300ec40e4025889e051a00dc01b235e00a40168024805300b40148d848037006c01a802da7e6006c1e38089002a3aac00d8029008e0f1c0448ecf077601ac014801b078e0224023804900a23b3c1dd803d000e13ac764839f079a1f4c3ec91a7237e1fc4768815d0912035434083210ac6092c378853d005900f61e380891b5e0f1c044803f007a3d8a028c04900360f1c044801502a63aac014801b078e0224023801500a201ac1e3801b011236bc014801b078e022402380491d9e10dc01f8f6323be4f5433d83e902aa118c8e780d519463b42024c01b078e02247638063009101ae01f8ecb06ca439425681e900ae53fc285406380360f1c044814b02a204f472d80d50e9639a2024c04700360f1c044803f1b5e3b1c8f38f630e52477c9ea87d308a20f42023c01b09a500a601491af008d00a600d83c7011200a468340478036360c014c02900360f1c04495b305ee054c09e803f0742321cad980471d8e0c9c18783f11c9d011e9ad87d30eda469cad98327008e39ac0ab95251d21011e18794fd02ae3982014c01b005233c48c9801b006b0f1c09b4029ab660f1c04480631b5d006e00d803502a600a46be8047006a055c0148048808f00d405d8029008e35f4024c3a1079a1f4c3db92791a35011e1d08029064e04ec0238b93172e34246a582c71a5d011e1d083cd0fa634b41d08327083500d601a801b8052006a01ac03502aa00a42e4803519d24d6c3e9876d0282549467340358b9200a41938cf326b61f4c1d087b724f2339409d84da805300a40a9804680530f1c0018029006a38d2023c06b005201bc02483c70006052c7678b9f008d012601a804880df0f1c001909080d700a401a80bb00930f1c0244029807e157419383a126b600a464387d30fb246fc412876d291a184c2a5806b07b61f1a035c76d04524a4496f82490a0a01c2030cdc107e238b201ac03500c6013600a83c70006410201ac035007e47f403183c7011d00d603194ad009a157423783c70006018401a8fd2809b01ac03190e3078e000c848919919920134767406b80c601ac1e38003029a01ba038c0710a8e1f1c2ce859b0cc6125493540718c6218cc2cf406b878e4764001806b0276018c037406b844a01aa037d09123323caa035c3c70006018c8f38727173a42947ba4063807e5512030c4af23d610dc1c983c1012a0cec2a9850700064764209831725821b4478a823b07ee074c30e8073099e172c29a4051877e0ee475a4049800638d2023d2791e55010ea678dc0807b0e7c7644037a98237d2016c22529d100961e380031b05006e1e380031b09004621583a10a96006c39a874d0f8e004465540078b8a001a00fc0df2455005e05f8017001b00340628e00802f005c023800d003e055454d8141004a3a2c73190a524610096ace93dc803f005c0068003201e007674d83a302c5005e062800d1bfe3a640c4800d1d32011c0aa800d0006403c06280811bfd003605f801f001a011c012802d02aa00740628131018a00dc3d68017002a37cc70d803d1c3a0c84622800b0a1900f60628015176a1b642e58e1901824d6a01bc0c50262000c0629359235e3862016c04702aa011c00b80e1004a007c19380c5005a1eb42ea83930d3a050401b8db91b4e368c2a595250ede444489c87950846118c0a783e927b2368201bc0c5017900b6062807d000600b41348db50a8a23b4024814f1b4100b606283a3235e04e2012c68f003f02fc022800d00a2007c012802d006e045c00a95451d6900de012801f008e005c07085d5008a57e4aa28f63006b0e7c84c4025808e05540168003003e00540228017013a1cbc240802526fe17147598e8d29823ada012c01f008e000c0168017004a0382016d55f003d00960228f63073e00943d98eda804b214c765401f808a011c00f80251d8608a40a08e67041a0242012c01f001a01440238025022e005c2ea812b012205040229193041a3da2012c01f018a464c012401f8006007c9bf802d1d82214c75f402d808e000c0aa8fdd20ce06149cb401f9d72197c815400d818a007c016800d1bba02fc0628baf176637fc19c8da90746089c01a8e0726fe0d5c705854b291a297c035870f039e1ef43b7912109b206fc188806103b2077c3b0877528d21e343c8812904960ee43d4880b1b7a38149bc80a303162d0a01acda9044e05cc0f1832d0ed6403c0018e0a801b02fc016801f006a00dc0068e7724f63a92006c02d002e007c0238035006e2a6c006803d0b9600047ca9029015e05547e8403d80023e548e89024801b005c00f802d008e00d401b85d5201e00342eb403780064dfc807854503023a848a48e76806b00b400f8f8b00de4dfc93d9004805b007c02380c5017e00b46f18017018a02fc01a8037007a0d5c3d680431b72152c11494b7291a297c6db876d09b2172c41094691b7647bc1dc8db28087005c05f80c5006a)))) (q (q (ReplayFast.packedGroup 6 0x9e0038003004e032c68d4027800e000c01b80cb004e46646be8003272e1c9c065803302aa34b4029c0e31a9100de003803700a601a48cc8d7c80d3001c065800280a7000c1c883b50aa202fc06593970e4e434c69692bb1afd00de0038027800603240018015819633c2003c007201e001c07a801523ce1cbc8df8027201a07a4a3e402780de02a438b80cf1fd90056003818300dd001e013800701ea00fc02c909d002a38cc0f486612bd100560648014804f001c7948015000e032401380372332423a01bc5c7076a029c1a9865f207d009e0038e32802b01dc003c0f5000e00540138037007e02a42e380c91b8202743938053019e3c32029c3bf01b100de5668f26804f01ac00ac0f5002a00dc429803f00b20274397872b0ec61c8c07c817f2a12027439390d50e5e444465b8cbb044e4c1c0568141004e3dc201bc01501ea00dc56680c91c6100de00a80f5159a014200ac015233200dc00a800701ea02a40678717207210dc1c78599187a19ec8f6403781ea005404c807d2b8100b625984a50059005600383bf01ea01f400a85c7019212ac5df803707fe38b403080711c2213ac081835300d25734066834900f20ddc05c8e37082616cc33f86cb16ae037c355862101ad00de06483bf086e1ecc07b8e37274e204c0aa8036802b03d401f832700b2006c0a9801d001e2694199804d0f6a1eec3df80530e7e1c949e581d9027a0234068874b0e1203c4047817104c20052038d2790f6a1f04a04840707520c9c2a2960a800f001c0388f24805b116c22c807b0852109c3e64007800e4664038802d2115001e0388007019238ba038c0dd01ea00b400380f3061900460708528800f01c401680f500b22b3403a8059000e13e402c8087010201cc1d68327016a467486f850d002210bc2168321063a12cc252879e805b025407a802d159a1c5c06e80fb2129009e04e872f237e06ec0b0816501a21cac7d0872721a644441138c3d06d204940bb948f04960b2c01380b70e1903ee1c795cd207503e601f94c32bca3ee40c68336812b00b406e8070805b00b404a80c91b81025607a802d012a0324566807d1c6203de1da80a90b8e38441a98b74812b00b40648e2f063e025207ac0931aa6024c07b80f50cbe358207bc0f5017a03dc6a98d83272e1cbc24080a925f6033c6c040f7819602f207ac0bd0196032467840bd802e0122052c0c9000501b603686c5017a1a5c00183b5013e154437a8657014a320cae540eda59e0992071c227214901d627c8074816b151411380b481c30ea419487930a7a047206fc4c12a4d036e01f82f281b34e9c1c3811c81af0d4c27a84eb0b8e4b4c877853281ab0e3c1c640cf8b8e57341bb80c0819b473cae640c58b8e0ed42758353069216cc9e4927281830ed427584a9020502fe04b843d067502f604f870281731b34b0f40b5875a10c4b12931e81670ebc1198c39228d02be94c8a4e814f0e3c1eb4069853601a2052c3d30005028e56980028143241c00140338066102204fc5c3000500be2bc802e8127032c00b40338722000a006c00d0066032400e40339c5a00360a980330036053c0068daf19e2024c6e0822d1c5e4f0404ac1411ba1024e1d783b324be08b439c8825012638441a993671c66421435b948a8127497c39b87c50e6a1db41d7939b080e05549d28df52a4a3742007c00f0fb90246007848c811f003c7ee408d801e3d82043c00f192d02060078c9280f7003c2484077801e419a03ac00f20dd01ce007907480e3003c831406f801e3fea035c00f1e31018e007906880bb003c645405b801e323a02bc00f1ccd01460079064809f003c815404d801e3e9a024c00f1add011e0078e58807b003c761403b801e3ae2006c0cb001900ce01980c9006638c46d780cb1c0233c401ac1e9007e2072019c00f20c200b60a9801a804b0c548fa401d801e418200dc00f1c3d005610981ac801f003c1e38016801f006c0078d528023089c08890e8801f006c00a8011003a003c6fe8ff303d23d9c927912725360e7c74b822500ae548c7f8400f8036003c016803923ce1cbc39591110e46009401981e9102e3d9c92780a7224e445404382af23be2f8c5ef83030016016c02e878d0dd61ea412083228067006c016802500223a8401c91fc804b00b48e0801b004900b600e801b005a4fcc6d4402d803a004400d8e0703d20ef4019802d006a38141cf94d9044a46f201ac011078e476426785af095d00b600e801b005a382a019c01d0022006c70381e9006638141cf963f29b100ce00e801b1c0600b470580111c0e07a400783c723b2133c11285a5049215143bb91a724824514706867b244100b6008800f078e4764267822509b2550a00ec01d235e003a012d00d002300440a9801b201200741d180590176006c00781672b32009486f401d8176006c74d4011803600cc00d8e01001e006c00e801b1c02006c00891bb1ecd0046008800f003647648f3872f237e089412587290fa63d9c1e891ed0dd6404427592392025004600d954d1c01003e00a8011001e3582008c00f023e00b40a9800f009a00540079039005a0f1c001801b002a003c05d8151029604f40278fc900223d1a016c00f003600541e38dfd000655347fb400f801e006c6a9402983d200a2007c03b003600b401a900f0126006c1e38003072e) (ReplayFast.packedGroup 6 0x1740038f2b009e053c848404f80a6013c02890a316d250bc84f405180c201440038f2b02763dd401c809b0e561c8c39390d30e5e1204394842b19920164662846500b6129c041836b03ce034c08d9241029a1d247f387fd00f6287a027ccc51992013c820405580aa4b0430086930b0d015613a805480c30004065805280bb009c808405b8072016400387210e6a570a028c00100a100461d7854b00210146028802721320eb411380c6809f00e404d872b0e461c9c86a80070752491c0de8f56805b025c057402980824a0a00fc5410a864d3a003c007009e01640208b66800f014c0278059008200a4013800716ce4242003c0070166001c013855d00b63314664805d003e00b409f8fe680bb157405583f1003d001e027922b0e4e4354030806300b6110c1d9847f009e48ac39390d5012e00a400395ed0706508c04b8443076611fc1c1805c80c7013c915872721aa018c013915080c7013c915872721aa2c4a030c391004e508a02dc0610052013c02c8041004e007c19393970a261cbc393872b0e5a46fc86a90d31f42446492f90a300b633248488f7508ca0fc406891a108aa02ac077870902ca058403d8115037635aa00fc027201e007c8084061809e0164915872721aa0184013910100b50186915872721aa00a4003804f0766028402ed36724be424480883b1213d00a6014804f00b201040a0802716ce3dd2014c0410136013c39390d500ba50bc014405d809e4354091925f071e001c828804f024e016c1d9843702ea4d9c19d90a7214614f42ab81551fcd00a692f8027213d001e0038029004e403c059901080b742648688f74800f00a40278007285e013a003c00700b601741a990a30e2e410202ec007213d016e1d7822d00b500a62ae804f00b200a40139011253a4ef425393d51aee1c9c0f481dd07e61f0484f929506a64dec820405ba3ee198439a402980520d4c8c992771fd900a6027919300524032027c0bd0196013c6a94053804e018a00fcc5718a6007a028c0271b0900b6915872d22320fc42af91970d0e00b2027d193000e018c0658d84809b48242fe400583d20134002876a809b08a40f482490ed61de400591ac806f00ec007c00f0176006a007c00f0aba0076044806e802700e41d58425256e027400990f6801f01dc037804500c6003c0aa808f0452083401b400f80c601bc00b8049008a003c02890f92382013a007c06f24f6013400e808d0276003a00ec06f008a0274397911121ea05c4263801d252e023c10a95b1001f003c9ea403782820232013c00700de032470080a900b6033c80680cb285e354a003c05b000e0174030813b004e0194038804500a600dc03580691ee1014e0388045000e016c02e8061004e0194065813b1b0234b404d92c71aee1c9c69d84a3014608540294071800e016c02e80610192009c03280cb01ca33c40218e3100b200fc0f493cb0e421c7c3b690d50a6209442518de3014608546fa817d2b3101ae0f493cb0cc21c82013c05b00ba018406580c9015238cc6c180cf004e4272032c3912b990186001807680bb016c0328007019602a403080cf02760174022809d0e4e1cbc24092fb00d3038c0a68fe280cb018400b855d01325702030c05b0152018406480cb19e22b340678e3080c3001c0a5801a80bb34b45668f7080b7018402d805d1fda032c3568d5280bb0184022805d000e01947aa8227041a05347ea40658cbe018602d80c91c020184719809f0aa238441da8593015249a439a87370f6e1c8c3e280651c5a4dec26c86470372032c678803f1322467caed4065829e001a030c05b019201746e880611c5a10ac70880650752437a030c05b000e0324708805d1ba24c8c162815b1be9017609d800680470774011405b800e0394037805b00ba013c1d480610036005c9cb83ef00910186003813b011a013c03283a9000601dc0ac88cb0039009e0f480da80230c9c9174007800e000c04f83b507220044013806900663c047a580612bda01ac804922b0856129c39381e901c240341a98fec80d705547e591e701c61c9a034c02700223c0480583ad00c21f7c91540618022001c0528e00804f004400380030196354a008c00700060ed404f8551004e00440308037023a3c345b4942f1e4d0186008806a806f1c9c8f34011800e00dc0138059064e000c1da809f0aa2004404c93970e4e1cac08e87232332129c6bb93d503b2128ca78817100c240e40f48b692119018605180030aa203540aa8019004245f2008c007006e00cc013800307220ed404f80c92bda37440348e2d00c210ac0d180111c620d4c7084069800e00cc001809f019237442a8952b01aa0554169879c806f009c01f8059000e000c1c883b50aa200dc0388f2501fe3b9c04b833b00d23c340628f2703d202c2038c03700d7001c0528dc0806f009c003803700d601c48cc908a80e343448cc855100060ed41c88f6d012e0cec0349039018a50bc846406b804e00dc01f8059000e000c1c883b5013e154405f93970e5e1c9c39587a521aa04743918155094e35dc9ea8083094603ac2c3867b00d603ec0f4909480d743449588f4504860bb2034c003076a027c2a8881e806f009c0038003076a154401b80a500060ed404f8551015238bc7168061084a004470881a3018238c201bc391017e032471790d11ba1)) (q (ReplayFast.packedGroup 6 0x18400c805080170034028800b0056005c00f80290006001c02d801b006a0e3c022853f23ce1c9c19383ab0f26108c00e401f801600ac00b800300c200bc01a85010b260e3c06595cd000e479c96193d50e4e12cc1f687c1028200dc0348043003600041d292a32862499c0ee801e805f00a400391e70e5644e488f804a801700a4003806100fa018c87180450aba0c9c005805f251a479c94792a318864f54961872f0e4e07740f3811301d20fb41f991110f821c2424c84bb0ffe450c9748633252a1e3438e82c92701002e03e80630052001c01a806123ce1cbc39591110e4601a45b4804b03d21d6400581550282016410780008053032c01a401d8a7e01fa009c00700fa018c02d8013003900969468050803b000c00d4011813e003e1c8869d0101000e017800f004a004400180608023003c008802900660002001c039001e000c008807d00c6024c014801d014201240f4850100da0d84963809f09560e449ea93971aee0fa4393872b0076019425192ed21a61c8cac5875900aa002465580588073004400e80290066024c012800f00061194024807d00c615749cb93d50e4e1cac000804b21a61f04391913908562da4034805f251a3d5c923803f03ce034c0274029801e024c024800f00b60094007801100fa018c022801d00060014030813b00fa018c025800116d20274215804d00d10096001800f003301f48cc80628023003c00c8063002e004400780510276003c012802900c2000c00783f101560052014c00f2452016a012c0450006003ca24813f00b1004600780010082003c028800f003a00440648063004a479c39591390e461c9c3e090d30072000c215911f009600a4034805f066a4c6c19992471eae0fac06981e7020900a6007801d0192018c00180cf00b651240a680588023003c00b80030856003c2328041008e034400c806323ce1d44681872b06163e8402883f1276200a405580110eba01ea023c00f00c1010600e80cb000d000e00e800f000600f60648062800700740658003000f003c02440038006003c00b8007005f003c0284007a3ce1cac89c872f09020074017800f28660fa4083867b29f6016c01787b3000d000e017800f02aa05040a7803d00ae000c0478041008d00f60178007086e053c34e83f70766173c383889f08f500be007800c800f003c006800f000e00ae031801981920072003c02b003a0f5400380190132055411088de8057006404c802b02aa0882015c01d000e235c1d9838f07ae119443280910fe61d5ca45878b22e223244608309110600460808074800f00741c783b3086e0cec003801107ae1684a454011803a0ecc1c784370676001c26f88370a7a00ac00c809902aa088416a80cb07aa00bc8e28a8514f612845524007803a0e3c00c83b3086e001c19d853d019600bc01e80110ab500f6015801d0bd255f4083814f0d6900be02280391aa500461c783b30022522a015c00f0032005a012c00f002d006600e8155005e050400780250032100c02e8071011a01aa00cc155001e016400e800f005e0504012803d013e00643a2807680330074007802f0282009401e83210142027c015801902aa007404c916b119a01e429280ed043500f602e806b06420b14493402f80ce522a012c01d0766003c2c9823d005e0094039402f87660e3c21b8083067605548ed800f1fd208a401e8a5d14b200bc2e68a6100f21b9c3758ac4807b15c401e805280e70504007808700e601da043c141001e164c11e8083010e02361628437003a0ecc8ed808d14f229d43758a7b005e29f2046c141003a0e3c1d98507086e001c19d800f047a055404c821b0ad615bc2b895ed007a529c1a183dd029e522c3b986d121660a6c1458c6f03921d545b48a4d158e2b02043c00f0001020e0aa800f01060164114832111e9020e04b80771fd201ce020814f00e501feaa591c4801f030c007403f807e529419f8f57233e0ccc19a81bf2bb10106020807e81034e5c2cc872b070e44e42a68586807b0e3c21b85988007000c01e407d819200d203ccca7109a041a00ec035001f003c001801c800300047344077800239ca03ac00102dd01ce0008e5e80e3000474a406b800239c202bc00100ad01a60008eaa80cb000473e4063800236ba023c001008d01860008e5a80bb0004772405b80023b3a01ec001007901660008e8e80a70004745405180023a6a025c0011d9501260008d06808700045f7403b80022fb201bc00117d5003e0078035800200ea013c001000600da00dc0011d91005e0008ecc802b0004768400d80023b1a003c9cd0675000600b80c9000e0004054800d004e38d2008c4410cde0cea003c0070192005a003c01700360ecc0008e010022009c71a8e330a7e0054678804b000e108c35b847e803700047178011004e38d47198e01084a00540258cf0802b032c00b4011804e004400b8391000238bc00a8e310b9a006c1a995ec8037000405480151c62380400d823d0a9600047088329002e173411683af15960d64678925f0e6a1edc998927900850056000801b1c02000400b80350029004600b8001019633c4700801b24be1cec008401b800238d200bc0170002006a00bc01700a20164024405180a6054404791010e6a1db4a92813d0119013e41891590235001e02c96008003000401380611b0a) (q (ReplayFast.packedGroup 4 0xc0134001800601bc04480008007030c000c0350196001c01a8017000617340058501000201f403183910aba00142c9855100a200ec01280650012131c26087210f863d5c9ea92c303b207741f48613252a5034a18827700420e94073801a801301f43308062800b001c009805b00a200d400b80030b9a000403e8063001a003c00a802500ca131c15b812100b1000e01a80cb0096000403e8063251e001a000c00100d2005c01a8b690095000602880170032027c2a8803500fa018c0008029000e0044018801529120162000c00500b6014403e806300024b1c0324001801a00d400180690036032c003801f003a005cac5803b00fa018c0228035076a027c2a893cf0722028c10a81e9272e0164393872b0fda434c3918015010a1a5c004802d1956000200fc07d040a018a00ec017013e154403e8063006a0e442c384a32585006602d80058126001400340178126001c00c801700a201f40318327001a002c8f38727003a016c001853f003654b40a18000803b01440038017003201f403191e70e5644e488f804b006a003400583b50b8e056c0a180590442022c00082c514f5006601a803d005201440228003003600dc00b8035000e004c8f387270e561f0489c911f0096033c0348333074a0cd4951943118260fac011400b8016) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35462 : (runProg 6 (evenMask 217) (s35462,get4 s35462 0) p35462).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3915 := (m.poolC true [21] [4, 32] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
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
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5927 := (m.poolC false [43] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [58] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [58] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 46] [58] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 43] [58] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 45] [58] 0 0 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6635 := (m.poolC false [43, 46] [58] 0 0 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 51] [58] 0 0 (by decide))
  have Z6641 := (m.poolC false [43, 53] [24] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 53] [58] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [24] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [58] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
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
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h8 h21 h22 h24 h36 h38 h44 h56 h72 h78 h80 h85 h98 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u78 (R u72 Z805 72) 78) 80)
  have u76 := (R u80 (R u78 (R u72 Z814 72) 78) 80)
  have u96 := (R u80 (R u78 (R u72 Z817 72) 78) 80)
  have u112 := (R u80 (R u78 (R u72 Z818 72) 78) 80)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s35462 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3776,(R Z7744 u98 98),(R u1 Z3 1)⟩,⟨(R Z1040 u88 88),(R Z5313 u22 22),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R Z2167 u98 98) u108 108),Z6202,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u121 Z2945 121),(R (R (R Z6994 u44 44) u98 98) u108 108),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z162 u8 8),(R Z4190 u79 79),Z7813,(R Z162 u8 8)⟩,⟨(R u27 Z1365 27),(R (R Z5455 u22 22) u96 96),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R (R Z2433 u79 79) u112 112),Z6593,(R (R Z2433 u79 79) u112 112),(R (R Z2433 u79 79) u112 112)⟩,⟨Z3173,Z7090,Z3173,Z3173⟩⟩,⟨⟨(R u27 Z518 27),(R Z4408 u56 56),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1554 27),(R (R Z5689 u56 56) u112 112),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2647,(R Z6738 u98 98),Z2647,Z2647⟩,⟨(R (R Z3313 u96 96) u112 112),(R (R (R Z7250 u44 44) u98 98) u108 108),(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨Z887,Z4616,Z887,Z887⟩,⟨(R u101 Z1897 101),Z5966,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2797,(R (R Z6865 u44 44) u108 108),Z2797,Z2797⟩,⟨Z3563,(R Z7512 u98 98),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3820,(R Z7761 u98 98),(R u65 Z24 65)⟩,⟨(R (R Z1145 u85 85) u88 88),Z5340,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R Z2221 u108 108),(R (R Z6375 u44 44) u108 108),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2977 121),Z7010,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R (R (R Z272 u5 5) u14 14) u22 22) u38 38),Z4260,(R (R Z7829 u44 44) u108 108),(R (R (R (R Z272 u5 5) u14 14) u22 22) u38 38)⟩,⟨(R u91 Z1391 91),(R (R Z5488 u22 22) u112 112),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2537,Z6618,Z2537,Z2537⟩,⟨Z3200,(R Z7133 u98 98),Z3200,Z3200⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4460,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u24 Z1621 24),(R (R Z5736 u96 96) u112 112),(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2685,Z6761,Z2685,Z2685⟩,⟨Z3352,Z7271,Z3352,Z3352⟩⟩,⟨⟨Z924,(R Z4672 u112 112),Z924,Z924⟩,⟨(R u37 Z1961 37),Z6022,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2834,Z6884,Z2834,Z2834⟩,⟨Z3598,Z7536,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3862,(R (R Z7780 u44 44) u108 108),(R u1 Z40 1)⟩,⟨(R Z1199 u88 88),(R Z5397 u112 112),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u101 Z2316 101),Z6510,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z3073 u44 44),Z7027,(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨(R u72 Z386 72),(R Z4314 u22 22),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1447,(R Z5528 u56 56),Z1447,Z1447⟩,⟨Z2571,(R (R Z6643 u44 44) u108 108),Z2571,Z2571⟩,⟨Z3240,Z7149,Z3240,Z3240⟩⟩,⟨⟨(R u80 (R u78 Z701 78) 80),(R Z4520 u96 96),(R u80 (R u78 Z701 78) 80),(R u80 (R u78 Z701 78) 80)⟩,⟨Z1799,(R (R Z5775 u36 36) u56 56),Z1799,Z1799⟩,⟨(R u37 Z2706 37),Z6804,(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3432,Z7317,Z3432,Z3432⟩⟩,⟨⟨(R u27 Z947 27),(R Z4718 u56 56),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u101 Z1999 101),(R (R Z6075 u44 44) u108 108),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2887,(R (R Z6910 u44 44) u108 108),Z2887,Z2887⟩,⟨Z3642,Z7552,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4058 u76 76),(R (R Z7797 u44 44) u108 108),(R u1 Z99 1)⟩,⟨Z1307,(R Z5429 u22 22),Z1307,Z1307⟩,⟨(R u78 Z2374 78),(R Z6552 u98 98),(R u78 Z2374 78),(R u78 Z2374 78)⟩,⟨(R u57 Z3112 57),Z7057,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4355 u22 22) u56 56),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1504,(R (R Z5604 u56 56) u96 96),Z1504,Z1504⟩,⟨Z2615,Z6706,Z2615,Z2615⟩,⟨Z3270,Z7169,Z3270,Z3270⟩⟩,⟨⟨Z735,(R Z4568 u36 36),Z735,Z735⟩,⟨(R (R Z1868 u98 98) u108 108),(R (R Z5848 u56 56) u112 112),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R Z6849 u44 44) u108 108),(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩,⟨Z3491,(R (R Z7370 u44 44) u108 108),Z3491,Z3491⟩⟩,⟨⟨(R u24 Z1001 24),(R (R Z5020 u36 36) u76 76),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u121 Z2102 121),(R Z6130 u98 98),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2928 57),Z6951,(R u57 Z2928 57),(R u57 Z2928 57)⟩,⟨Z3716,(R (R Z7713 u44 44) u108 108),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3786,(R (R (R Z7748 u44 44) u98 98) u108 108),(R u1 Z9 1)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R Z5320 u22 22) u112 112),(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨Z2181,Z6218,Z2181,Z2181⟩,⟨(R u57 Z2949 57),(R Z6998 u98 98),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z4216 u36 36) u79 79),Z7817,(R (R Z167 u8 8) u36 36)⟩,⟨(R u91 Z1378 91),(R (R Z5462 u22 22) u96 96),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2443,Z6600,Z2443,Z2443⟩,⟨Z3180,Z7094,Z3180,Z3180⟩⟩,⟨⟨(R u27 Z528 27),Z4418,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u27 Z1564 27),(R (R Z5711 u36 36) u96 96),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2662,Z6742,Z2662,Z2662⟩,⟨Z3317,(R Z7256 u98 98),Z3317,Z3317⟩⟩,⟨⟨(R Z906 u22 22),Z4644,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u101 Z1902 101),(R Z5992 u98 98),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2801,Z6869,Z2801,Z2801⟩,⟨Z3569,(R Z7522 u98 98),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3830,(R Z7768 u98 98),(R u65 Z28 65)⟩,⟨(R u24 (R u21 Z1152 21) 24),(R Z5352 u96 96),(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨(R u37 Z2284 37),Z6383,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2981 121),Z7014,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z300,(R Z4272 u96 96),Z7833,Z300⟩,⟨(R u27 Z1397 27),(R (R Z5492 u22 22) u112 112),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2551,Z6626,Z2551,Z2551⟩,⟨Z3204,Z7137,Z3204,Z3204⟩⟩,⟨⟨(R (R Z640 u5 5) u14 14),(R Z4472 u96 96),(R (R Z640 u5 5) u14 14),(R (R Z640 u5 5) u14 14)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z5748 u56 56) u96 96),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2689,Z6768,Z2689,Z2689⟩,⟨Z3373,(R (R Z7275 u44 44) u108 108),Z3373,Z3373⟩⟩,⟨⟨Z928,Z4684,Z928,Z928⟩,⟨(R u37 Z1971 37),Z6038,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2841,(R Z6891 u98 98),Z2841,Z2841⟩,⟨Z3614,Z7540,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3868,Z7784,(R u1 Z44 1)⟩,⟨(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),(R Z5401 u112 112),(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56)⟩,⟨Z2325,(R Z6533 u98 98),Z2325,Z2325⟩,⟨(R Z3077 u44 44),Z7032,(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R Z4322 u22 22),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u21 Z1462 21),(R Z5546 u36 36),(R u21 Z1462 21),(R u21 Z1462 21)⟩,⟨Z2582,(R (R Z6647 u44 44) u108 108),Z2582,Z2582⟩,⟨Z3247,(R (R Z7153 u44 44) u108 108),Z3247,Z3247⟩⟩,⟨⟨(R u78 Z707 78),(R Z4536 u96 96),(R u78 Z707 78),(R u78 Z707 78)⟩,⟨Z1812,(R Z5780 u36 36),Z1812,Z1812⟩,⟨(R u37 Z2714 37),(R (R Z6832 u44 44) u108 108),(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3439,(R Z7354 u98 98),Z3439,Z3439⟩⟩,⟨⟨(R u91 Z970 91),Z4726,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z6083,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨Z2893,Z6916,Z2893,Z2893⟩,⟨Z3663,(R Z7688 u98 98),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4066 u76 76),(R (R Z7801 u44 44) u108 108),(R u65 Z115 65)⟩,⟨Z1331,(R (R Z5433 u22 22) u36 36),Z1331,Z1331⟩,⟨Z2388,(R Z6564 u98 98),Z2388,Z2388⟩,⟨(R u121 Z3136 121),(R (R Z7061 u44 44) u108 108),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z463,(R Z4362 u22 22),Z463,Z463⟩,⟨(R (R Z1524 u14 14) u22 22),(R (R Z5613 u36 36) u56 56),(R (R Z1524 u14 14) u22 22),(R (R Z1524 u14 14) u22 22)⟩,⟨Z2623,Z6720,Z2623,Z2623⟩,⟨Z3277,Z7185,Z3277,Z3277⟩⟩,⟨⟨Z742,(R Z4578 u36 36),Z742,Z742⟩,⟨(R u37 Z1879 37),(R Z5852 u112 112),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2781,Z6853,Z2781,Z2781⟩,⟨Z3512,Z7375,Z3512,Z3512⟩⟩,⟨⟨(R u24 Z1008 24),(R (R (R Z5211 u22 22) u79 79) u96 96),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z2117,Z6138,Z2117,Z2117⟩,⟨(R u121 Z2932 121),Z6955,(R u121 Z2932 121),(R u121 Z2932 121)⟩,⟨Z3743,(R (R Z7717 u44 44) u108 108),Z3743,Z3743⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3799,(R (R (R Z7752 u44 44) u98 98) u108 108),(R u1 Z16 1)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z5328,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R Z2194 u44 44),(R (R Z6265 u44 44) u108 108),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 Z2953 57),(R (R Z7002 u44 44) u108 108),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z191 u76 76),(R (R Z4228 u79 79) u112 112),(R (R Z7821 u44 44) u108 108),(R Z191 u76 76)⟩,⟨(R u91 Z1382 91),(R (R Z5467 u22 22) u36 36),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R (R Z2460 u16 16) u44 44),(R (R Z6604 u44 44) u108 108),(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,⟨Z3192,Z7122,Z3192,Z3192⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R Z4428 u96 96),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u27 Z1572 27),(R (R Z5715 u36 36) u96 96),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2677,Z6747,Z2677,Z2677⟩,⟨Z3322,Z7261,Z3322,Z3322⟩⟩,⟨⟨Z911,(R (R Z4658 u56 56) u112 112),Z911,Z911⟩,⟨(R u101 Z1934 101),(R (R Z6002 u44 44) u108 108),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2805,Z6873,Z2805,Z2805⟩,⟨Z3575,(R Z7526 u98 98),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3839,Z7772,(R u65 Z32 65)⟩,⟨(R u21 Z1162 21),(R (R Z5366 u96 96) u112 112),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u37 Z2291 37),Z6395,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7018 u44 44) u108 108),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R Z4288 u112 112),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u27 Z1401 27),(R (R Z5503 u22 22) u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2557,(R (R Z6631 u44 44) u108 108),Z2557,Z2557⟩,⟨Z3208,Z7141,Z3208,Z3208⟩⟩,⟨⟨(R u78 Z650 78),(R Z4498 u56 56),(R u78 Z650 78),(R u78 Z650 78)⟩,⟨Z1732,(R (R Z5757 u36 36) u56 56),Z1732,Z1732⟩,⟨Z2693,Z6774,Z2693,Z2693⟩,⟨Z3380,Z7280,Z3380,Z3380⟩⟩,⟨⟨Z932,(R Z4696 u56 56),Z932,Z932⟩,⟨(R u101 Z1985 101),(R Z6062 u98 98),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2852,Z6895,Z2852,Z2852⟩,⟨Z3619,Z7544,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3880,Z7788,(R u65 Z64 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5412 u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2341,(R Z6540 u98 98),Z2341,Z2341⟩,⟨(R Z3099 u108 108),Z7039,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4330 u22 22) u36 36),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1489,(R (R Z5568 u56 56) u112 112),Z1489,Z1489⟩,⟨(R Z2590 u98 98),Z6658,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3259,(R (R Z7157 u44 44) u108 108),Z3259,Z3259⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R Z4544 u96 96),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨Z1817,(R (R Z5785 u36 36) u56 56),Z1817,Z1817⟩,⟨(R u101 Z2729 101),(R Z6840 u98 98),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3446,(R Z7360 u98 98),Z3446,Z3446⟩⟩,⟨⟨(R u91 Z979 91),(R (R Z4945 u76 76) u112 112),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z6088,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2902,(R (R Z6925 u44 44) u108 108),Z2902,Z2902⟩,⟨Z3689,(R Z7695 u98 98),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4084 u36 36) u76 76),Z7805,(R u65 Z125 65)⟩,⟨Z1350,(R Z5441 u22 22),Z1350,Z1350⟩,⟨Z2398,Z6572,Z2398,Z2398⟩,⟨(R u121 Z3143 121),Z7066,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z484 u14 14),Z4370,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u78 Z1532 78),(R (R Z5634 u56 56) u112 112),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2632,(R (R Z6724 u44 44) u108 108),Z2632,Z2632⟩,⟨(R Z3288 u56 56),Z7207,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨Z830,(R Z4586 u36 36),Z830,Z830⟩,⟨(R u101 Z1889 101),(R Z5869 u56 56),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2788,Z6857,Z2788,Z2788⟩,⟨Z3524,(R (R Z7379 u44 44) u108 108),Z3524,Z3524⟩⟩,⟨⟨Z1025,(R (R Z5237 u36 36) u79 79),Z1025,Z1025⟩,⟨Z2135,Z6154,Z2135,Z2135⟩,⟨(R u121 Z2937 121),(R Z6982 u98 98),(R u121 Z2937 121),(R u121 Z2937 121)⟩,⟨Z3756,(R Z7736 u98 98),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3814,(R Z7756 u98 98),(R u65 Z20 65)⟩,⟨Z1141,Z5335,Z1141,Z1141⟩,⟨Z2214,Z6366,Z2214,Z2214⟩,⟨(R u121 Z2973 121),Z7006,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z247,(R Z4252 u79 79),(R (R Z7825 u44 44) u108 108),Z247⟩,⟨(R u91 Z1387 91),(R (R Z5471 u22 22) u36 36),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u57 Z2497 57),Z6610,(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3196,(R Z7129 u98 98),Z3196,Z3196⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R Z4444 u112 112),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R (R Z1603 u79 79) u96 96),(R (R Z5732 u96 96) u112 112),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2681,Z6756,Z2681,Z2681⟩,⟨Z3337,(R (R Z7265 u44 44) u108 108),Z3337,Z3337⟩⟩,⟨⟨Z918,(R Z4664 u112 112),Z918,Z918⟩,⟨(R Z1957 u98 98),Z6010,(R Z1957 u98 98),(R Z1957 u98 98)⟩,⟨(R Z2828 u56 56),Z6877,(R Z2828 u56 56),(R Z2828 u56 56)⟩,⟨Z3589,Z7531,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3858,(R (R Z7776 u44 44) u108 108),(R u1 Z36 1)⟩,⟨(R (R Z1195 u85 85) u88 88),(R Z5377 u36 36),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u101 Z2307 101),(R (R Z6505 u44 44) u108 108),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7022,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u72 Z380 72),Z4304,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u91 Z1422 91),(R Z5507 u22 22),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2562,(R (R Z6638 u44 44) u108 108),Z2562,Z2562⟩,⟨Z3219,(R (R Z7145 u44 44) u108 108),Z3219,Z3219⟩⟩,⟨⟨(R Z670 u79 79),Z4508,(R Z670 u79 79),(R Z670 u79 79)⟩,⟨Z1765,(R (R Z5771 u36 36) u112 112),Z1765,Z1765⟩,⟨Z2697,Z6798,Z2697,Z2697⟩,⟨Z3388,Z7289,Z3388,Z3388⟩⟩,⟨⟨Z936,(R Z4710 u56 56),Z936,Z936⟩,⟨(R u101 Z1995 101),Z6068,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2856,Z6899,Z2856,Z2856⟩,⟨Z3635,(R (R Z7548 u44 44) u108 108),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3886,Z7793,(R u1 Z89 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z5424 u22 22) u112 112),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R Z2354 u14 14) u38 38),(R (R (R Z6544 u44 44) u98 98) u108 108),(R (R Z2354 u14 14) u38 38),(R (R Z2354 u14 14) u38 38)⟩,⟨(R Z3103 u108 108),Z7045,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4344 u22 22) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1498 u85 85),(R Z5582 u56 56),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2594,Z6694,Z2594,Z2594⟩,⟨Z3264,Z7162,Z3264,Z3264⟩⟩,⟨⟨(R u78 Z715 78),(R Z4552 u96 96),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1863,Z5829,Z1863,Z1863⟩,⟨(R u101 Z2740 101),(R Z6844 u98 98),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3463,Z7366,Z3463,Z3463⟩⟩,⟨⟨Z989,(R (R (R Z5002 u36 36) u76 76) u96 96),Z989,Z989⟩,⟨(R u57 Z2067 57),Z6102,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R Z2910 u88 88),Z6931,(R Z2910 u88 88),(R Z2910 u88 88)⟩,⟨Z3694,Z7701,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4106 u56 56) u76 76),Z7809,(R u65 Z130 65)⟩,⟨Z1354,(R (R Z5447 u22 22) u112 112),Z1354,Z1354⟩,⟨(R Z2429 u112 112),Z6582,(R Z2429 u112 112),(R Z2429 u112 112)⟩,⟨Z3155,Z7086,Z3155,Z3155⟩⟩,⟨⟨(R u78 Z504 78),(R Z4382 u36 36),(R u78 Z504 78),(R u78 Z504 78)⟩,⟨Z1544,(R (R Z5656 u96 96) u112 112),Z1544,Z1544⟩,⟨Z2642,Z6730,Z2642,Z2642⟩,⟨Z3295,Z7239,Z3295,Z3295⟩⟩,⟨⟨(R u65 Z859 65),(R Z4596 u112 112),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 Z1893 101),Z5954,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2793,Z6861,Z2793,Z2793⟩,⟨Z3547,Z7384,Z3547,Z3547⟩⟩,⟨⟨Z1035,(R (R (R Z5261 u79 79) u96 96) u112 112),Z1035,Z1035⟩,⟨(R Z2140 u44 44),Z6166,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2941 121),Z6988,(R u121 Z2941 121),(R u121 Z2941 121)⟩,⟨Z3762,(R Z7740 u98 98),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3780,(R Z7745 u98 98),(R u1 Z5 1)⟩,⟨(R Z1041 u88 88),(R Z5314 u22 22),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z2168 u98 98),(R (R Z6205 u44 44) u108 108),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨Z2946,(R Z6995 u98 98),Z2946,Z2946⟩⟩,⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z4194 u22 22) u79 79),Z7814,(R (R Z163 u8 8) u36 36)⟩,⟨(R u27 Z1371 27),(R (R (R Z5457 u22 22) u96 96) u112 112),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R Z2434 u79 79),Z6594,(R Z2434 u79 79),(R Z2434 u79 79)⟩,⟨Z3174,Z7091,Z3174,Z3174⟩⟩,⟨⟨(R u27 Z520 27),Z4412,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R u27 Z1558 27),(R Z5691 u112 112),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2649,Z6739,Z2649,Z2649⟩,⟨(R (R Z3314 u96 96) u112 112),(R Z7251 u98 98),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨Z898,(R Z4624 u112 112),Z898,Z898⟩,⟨(R u101 Z1898 101),Z5974,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2798,(R (R Z6866 u44 44) u108 108),Z2798,Z2798⟩,⟨Z3564,Z7513,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3823,(R Z7762 u98 98),(R u65 Z25 65)⟩,⟨(R Z1147 u88 88),(R Z5341 u96 96),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2276,Z6377,Z2276,Z2276⟩,⟨(R u121 Z2978 121),Z7011,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u78 (R u72 Z284 72) 78),Z4264,(R (R Z7830 u44 44) u108 108),(R u78 (R u72 Z284 72) 78)⟩,⟨(R u91 Z1393 91),(R (R Z5489 u22 22) u112 112),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2541,Z6619,Z2541,Z2541⟩,⟨Z3201,(R Z7134 u98 98),Z3201,Z3201⟩⟩,⟨⟨Z618,Z4464,Z618,Z618⟩,⟨(R Z1629 u16 16),(R (R Z5737 u96 96) u112 112),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2686,Z6762,Z2686,Z2686⟩,⟨Z3353,(R (R Z7272 u44 44) u108 108),Z3353,Z3353⟩⟩,⟨⟨Z925,Z4676,Z925,Z925⟩,⟨(R u37 Z1962 37),Z6026,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2837,Z6885,Z2837,Z2837⟩,⟨Z3602,Z7537,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3863,(R (R Z7781 u44 44) u108 108),(R u1 Z41 1)⟩,⟨(R u24 Z1206 24),(R Z5398 u112 112),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u101 Z2317 101),Z6512,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3074,Z7029,Z3074,Z3074⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R Z4316 u22 22),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨Z1451,(R (R Z5538 u56 56) u96 96),Z1451,Z1451⟩,⟨Z2574,(R (R Z6644 u44 44) u108 108),Z2574,Z2574⟩,⟨Z3241,Z7150,Z3241,Z3241⟩⟩,⟨⟨(R u78 Z704 78),(R (R Z4526 u96 96) u112 112),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1800,(R Z5776 u36 36),Z1800,Z1800⟩,⟨(R u37 Z2708 37),Z6805,(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3433,Z7344,Z3433,Z3433⟩⟩,⟨⟨(R u27 Z954 27),(R Z4720 u56 56),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z2000 101),Z6077,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2888,Z6913,Z2888,Z2888⟩,⟨Z3644,Z7559,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4060 u76 76),(R (R Z7798 u44 44) u108 108),(R u1 Z100 1)⟩,⟨Z1324,(R Z5430 u22 22),Z1324,Z1324⟩,⟨(R Z2376 u112 112),(R Z6554 u98 98),(R Z2376 u112 112),(R Z2376 u112 112)⟩,⟨(R u57 Z3117 57),(R Z7058 u98 98),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z455,(R (R Z4356 u22 22) u56 56),Z455,Z455⟩,⟨Z1507,(R Z5606 u96 96),Z1507,Z1507⟩,⟨Z2616,Z6710,Z2616,Z2616⟩,⟨Z3271,Z7171,Z3271,Z3271⟩⟩,⟨⟨Z737,(R Z4572 u36 36),Z737,Z737⟩,⟨(R Z1869 u108 108),(R (R Z5849 u56 56) u112 112),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),Z6850,(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩,⟨Z3495,Z7371,Z3495,Z3495⟩⟩,⟨⟨(R u24 Z1002 24),(R Z5196 u79 79),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u121 Z2106 121),(R Z6131 u98 98),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2929 57),(R (R Z6952 u44 44) u108 108),(R u57 Z2929 57),(R u57 Z2929 57)⟩,⟨Z3718,(R (R Z7714 u44 44) u108 108),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3789,(R (R (R Z7749 u44 44) u98 98) u108 108),(R u1 Z10 1)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),(R Z5321 u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨Z2185,Z6226,Z2185,Z2185⟩,⟨(R u57 Z2950 57),(R Z6999 u98 98),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u72 Z173 72),(R Z4220 u79 79),(R (R Z7818 u44 44) u108 108),(R u72 Z173 72)⟩,⟨(R u91 Z1379 91),(R (R Z5463 u22 22) u96 96),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2449,(R (R Z6601 u44 44) u108 108),Z2449,Z2449⟩,⟨Z3186,(R Z7118 u98 98),Z3186,Z3186⟩⟩,⟨⟨(R u27 Z531 27),Z4420,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1565 27),(R (R Z5712 u36 36) u96 96),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R (R Z2670 u36 36) u56 56),Z6744,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,⟨Z3318,Z7257,Z3318,Z3318⟩⟩,⟨⟨(R Z908 u22 22),Z4648,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u101 Z1903 101),Z5994,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2802,Z6870,Z2802,Z2802⟩,⟨Z3570,(R Z7523 u98 98),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3833,(R (R Z7769 u44 44) u108 108),(R u65 Z29 65)⟩,⟨(R u24 Z1156 24),(R Z5353 u36 36),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R u37 Z2285 37),Z6386,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2982 121),Z7015,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z320,(R Z4276 u36 36),Z7835,Z320⟩,⟨(R u27 Z1398 27),(R (R Z5493 u22 22) u112 112),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2552,Z6627,Z2552,Z2552⟩,⟨Z3205,(R (R Z7138 u44 44) u108 108),Z3205,Z3205⟩⟩,⟨⟨(R (R Z642 u5 5) u14 14),(R Z4476 u36 36),(R (R Z642 u5 5) u14 14),(R (R Z642 u5 5) u14 14)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z5749 u56 56) u96 96),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2690,Z6771,Z2690,Z2690⟩,⟨Z3375,(R (R Z7276 u44 44) u108 108),Z3375,Z3375⟩⟩,⟨⟨Z929,Z4688,Z929,Z929⟩,⟨(R u37 Z1972 37),Z6046,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2847,Z6892,Z2847,Z2847⟩,⟨Z3615,Z7541,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3874,Z7785,(R u1 Z45 1)⟩,⟨(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),(R Z5402 u112 112),(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56)⟩,⟨Z2329,(R Z6534 u98 98),Z2329,Z2329⟩,⟨Z3089,Z7033,Z3089,Z3089⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R Z4324 u22 22),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u21 Z1467 21),(R (R Z5547 u36 36) u56 56),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2585,(R (R Z6649 u44 44) u108 108),Z2585,Z2585⟩,⟨Z3251,(R (R Z7154 u44 44) u108 108),Z3251,Z3251⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R (R Z4538 u56 56) u96 96),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1813,(R Z5782 u36 36),Z1813,Z1813⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6833,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3441,(R (R (R Z7355 u44 44) u98 98) u108 108),Z3441,Z3441⟩⟩,⟨⟨(R u91 Z971 91),Z4728,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6085,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2896,(R Z6922 u98 98),Z2896,Z2896⟩,⟨Z3666,(R (R (R Z7690 u44 44) u98 98) u108 108),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4068 u76 76),(R (R Z7802 u44 44) u108 108),(R u65 Z116 65)⟩,⟨Z1344,(R Z5434 u22 22),Z1344,Z1344⟩,⟨Z2389,Z6569,Z2389,Z2389⟩,⟨(R u121 Z3137 121),Z7062,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z475,(R Z4364 u22 22),Z475,Z475⟩,⟨(R (R Z1525 u14 14) u22 22),(R Z5615 u36 36),(R (R Z1525 u14 14) u22 22),(R (R Z1525 u14 14) u22 22)⟩,⟨Z2626,(R Z6721 u98 98),Z2626,Z2626⟩,⟨Z3280,Z7204,Z3280,Z3280⟩⟩,⟨⟨Z744,(R Z4580 u36 36),Z744,Z744⟩,⟨(R u37 Z1880 37),(R Z5853 u56 56),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2783,Z6854,Z2783,Z2783⟩,⟨Z3517,Z7376,Z3517,Z3517⟩⟩,⟨⟨Z1013,(R (R (R Z5215 u22 22) u79 79) u112 112),Z1013,Z1013⟩,⟨Z2122,(R (R Z6141 u44 44) u108 108),Z2122,Z2122⟩,⟨(R u121 Z2933 121),Z6956,(R u121 Z2933 121),(R u121 Z2933 121)⟩,⟨Z3746,(R Z7733 u98 98),Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3810,(R (R (R Z7753 u44 44) u98 98) u108 108),(R u1 Z17 1)⟩,⟨Z1138,(R Z5329 u96 96),Z1138,Z1138⟩,⟨Z2207,(R (R Z6267 u44 44) u108 108),Z2207,Z2207⟩,⟨(R u57 Z2954 57),Z7003,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z4238 u56 56) u79 79),(R (R Z7822 u44 44) u108 108),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z1383 91),(R (R Z5468 u22 22) u36 36),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R (R Z2461 u16 16) u44 44),Z6605,(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩,⟨Z3193,Z7124,Z3193,Z3193⟩⟩,⟨⟨Z567,(R Z4432 u36 36),Z567,Z567⟩,⟨(R u91 Z1590 91),(R (R Z5716 u36 36) u96 96),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2678,Z6748,Z2678,Z2678⟩,⟨Z3325,Z7262,Z3325,Z3325⟩⟩,⟨⟨Z913,(R (R Z4659 u56 56) u112 112),Z913,Z913⟩,⟨(R u101 Z1939 101),Z6005,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2806,Z6874,Z2806,Z2806⟩,⟨Z3577,(R Z7528 u98 98),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3840,Z7773,(R u65 Z33 65)⟩,⟨(R u21 Z1164 21),(R (R Z5369 u56 56) u96 96),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u37 Z2294 37),(R Z6494 u98 98),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7019 u44 44) u108 108),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4292,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u27 Z1402 27),(R (R Z5504 u22 22) u56 56),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2558,(R (R Z6633 u44 44) u108 108),Z2558,Z2558⟩,⟨Z3209,Z7142,Z3209,Z3209⟩⟩,⟨⟨(R u78 Z651 78),(R Z4500 u56 56),(R u78 Z651 78),(R u78 Z651 78)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5760 u36 36),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2694,Z6775,Z2694,Z2694⟩,⟨Z3382,Z7281,Z3382,Z3382⟩⟩,⟨⟨Z933,Z4700,Z933,Z933⟩,⟨(R u101 Z1986 101),(R Z6063 u98 98),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2853,Z6896,Z2853,Z2853⟩,⟨Z3620,Z7545,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3881,Z7789,(R u65 Z67 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5419 u22 22),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2350 u38 38),(R (R (R Z6541 u44 44) u98 98) u108 108),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3100,Z7042,Z3100,Z3100⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z4332 u22 22) u36 36),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R Z1494 u85 85),(R Z5569 u112 112),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R Z2591 u98 98),Z6666,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3260,Z7158,Z3260,Z3260⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R Z4546 u96 96),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨Z1850,(R Z5787 u36 36),Z1850,Z1850⟩,⟨(R u101 Z2732 101),(R (R (R Z6841 u44 44) u98 98) u108 108),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3447,Z7362,Z3447,Z3447⟩⟩,⟨⟨(R u91 Z980 91),(R (R (R Z4959 u22 22) u76 76) u112 112),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u72 Z2044 72),Z6090,(R u72 Z2044 72),(R u72 Z2044 72)⟩,⟨(R Z2907 u88 88),Z6927,(R Z2907 u88 88),(R Z2907 u88 88)⟩,⟨Z3690,(R Z7696 u98 98),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4094 u76 76) u112 112),Z7806,(R u65 Z126 65)⟩,⟨Z1351,(R Z5442 u22 22),Z1351,Z1351⟩,⟨Z2401,(R (R Z6574 u44 44) u108 108),Z2401,Z2401⟩,⟨(R u121 Z3144 121),Z7067,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u78 Z491 78),Z4374,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1533,(R Z5636 u112 112),Z1533,Z1533⟩,⟨Z2633,Z6725,Z2633,Z2633⟩,⟨(R Z3290 u56 56),(R (R Z7208 u44 44) u108 108),(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4587 u36 36),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u101 Z1890 101),(R Z5870 u56 56),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2790,Z6858,Z2790,Z2790⟩,⟨Z3525,(R (R Z7380 u44 44) u108 108),Z3525,Z3525⟩⟩,⟨⟨Z1029,(R (R Z5243 u56 56) u79 79),Z1029,Z1029⟩,⟨Z2137,Z6158,Z2137,Z2137⟩,⟨(R u121 Z2938 121),Z6983,(R u121 Z2938 121),(R u121 Z2938 121)⟩,⟨Z3758,(R Z7737 u98 98),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3816,(R Z7757 u98 98),(R u65 Z21 65)⟩,⟨(R (R Z1142 u85 85) u88 88),Z5337,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R Z2217 u108 108),Z6368,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2974 121),Z7007,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38),(R Z4254 u22 22),(R (R Z7826 u44 44) u108 108),(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38)⟩,⟨(R u91 Z1388 91),(R (R Z5472 u22 22) u36 36),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u57 Z2499 57),Z6612,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3197,(R (R (R Z7130 u44 44) u98 98) u108 108),Z3197,Z3197⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4448,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u24 Z1608 24),(R (R Z5733 u96 96) u112 112),(R u24 Z1608 24),(R u24 Z1608 24)⟩,⟨Z2682,(R (R Z6757 u44 44) u108 108),Z2682,Z2682⟩,⟨Z3339,Z7267,Z3339,Z3339⟩⟩,⟨⟨Z920,(R Z4666 u112 112),Z920,Z920⟩,⟨Z1958,Z6014,Z1958,Z1958⟩,⟨(R Z2829 u56 56),Z6880,(R Z2829 u56 56),(R Z2829 u56 56)⟩,⟨Z3591,(R (R Z7532 u44 44) u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3859,(R (R Z7777 u44 44) u108 108),(R u1 Z37 1)⟩,⟨(R (R Z1196 u85 85) u88 88),(R (R Z5378 u36 36) u56 56),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u101 Z2310 101),(R (R Z6506 u44 44) u108 108),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7023,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4306,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u91 Z1424 91),(R Z5508 u22 22),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2563,(R (R Z6639 u44 44) u108 108),Z2563,Z2563⟩,⟨Z3233,Z7146,Z3233,Z3233⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),Z4512,(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨(R Z1787 u36 36),(R (R Z5772 u36 36) u112 112),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2699,(R (R Z6799 u44 44) u108 108),Z2699,Z2699⟩,⟨Z3390,Z7311,Z3390,Z3390⟩⟩,⟨⟨(R u27 Z938 27),(R Z4712 u56 56),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u101 Z1996 101),Z6070,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2857,Z6900,Z2857,Z2857⟩,⟨Z3637,(R (R Z7549 u44 44) u108 108),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3890,Z7794,(R u1 Z90 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5426 u22 22),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R Z2355 u14 14) u38 38),(R Z6546 u98 98),(R (R Z2355 u14 14) u38 38),(R (R Z2355 u14 14) u38 38)⟩,⟨Z3105,(R (R Z7046 u44 44) u108 108),Z3105,Z3105⟩⟩,⟨⟨(R u65 Z441 65),(R Z4348 u22 22),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1499 u85 85),(R Z5587 u96 96),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2600,Z6698,Z2600,Z2600⟩,⟨Z3265,Z7164,Z3265,Z3265⟩⟩,⟨⟨(R u78 Z716 78),(R Z4556 u36 36),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R (R Z1865 u98 98) u108 108),(R (R Z5839 u56 56) u112 112),(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨(R Z2748 u85 85),(R Z6846 u98 98),(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3465,Z7367,Z3465,Z3465⟩⟩,⟨⟨(R u24 Z990 24),(R (R (R Z5005 u76 76) u96 96) u112 112),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u57 Z2070 57),Z6114,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R Z2911 u88 88),Z6948,(R Z2911 u88 88),(R Z2911 u88 88)⟩,⟨Z3696,Z7703,Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4108 u56 56) u76 76),Z7810,Z139⟩,⟨Z1355,(R (R Z5450 u22 22) u56 56),Z1355,Z1355⟩,⟨(R (R Z2430 u79 79) u112 112),Z6584,(R (R Z2430 u79 79) u112 112),(R (R Z2430 u79 79) u112 112)⟩,⟨Z3158,Z7087,Z3158,Z3158⟩⟩,⟨⟨Z505,Z4388,Z505,Z505⟩,⟨(R u78 Z1545 78),(R (R Z5659 u56 56) u96 96),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2644,Z6731,Z2644,Z2644⟩,⟨Z3301,(R (R Z7241 u44 44) u108 108),Z3301,Z3301⟩⟩,⟨⟨(R u65 Z866 65),Z4600,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 Z1894 101),Z5958,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2794,Z6862,Z2794,Z2794⟩,⟨Z3548,Z7386,Z3548,Z3548⟩⟩,⟨⟨(R Z1036 u88 88),(R (R (R Z5264 u56 56) u79 79) u96 96),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z2143 u44 44),(R Z6194 u98 98),(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u121 Z2942 121),Z6990,(R u121 Z2942 121),(R u121 Z2942 121)⟩,⟨Z3763,(R (R (R Z7741 u44 44) u98 98) u108 108),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3783,(R Z7746 u98 98),(R u1 Z6 1)⟩,⟨(R u21 Z1053 21),(R Z5315 u22 22),(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R (R Z2169 u98 98) u108 108),(R (R Z6206 u44 44) u108 108),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u57 Z2947 57),(R Z6996 u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z164 u8 8) u36 36),(R Z4198 u79 79),Z7815,(R (R Z164 u8 8) u36 36)⟩,⟨(R u27 Z1372 27),(R (R (R Z5460 u22 22) u56 56) u96 96),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2437,Z6595,Z2437,Z2437⟩,⟨Z3176,Z7092,Z3176,Z3176⟩⟩,⟨⟨(R u27 Z522 27),Z4414,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1559 27),(R Z5703 u56 56),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2651,Z6740,Z2651,Z2651⟩,⟨(R (R Z3315 u96 96) u112 112),(R Z7253 u98 98),(R (R Z3315 u96 96) u112 112),(R (R Z3315 u96 96) u112 112)⟩⟩,⟨⟨Z899,Z4628,Z899,Z899⟩,⟨(R u101 Z1899 101),Z5986,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2799,(R (R Z6867 u44 44) u108 108),Z2799,Z2799⟩,⟨Z3566,(R (R Z7515 u44 44) u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3824,(R Z7764 u98 98),(R u65 Z26 65)⟩,⟨Z1148,(R Z5348 u56 56),Z1148,Z1148⟩,⟨(R u37 Z2278 37),Z6378,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2979 121),Z7012,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u72 Z285 72),Z4268,(R (R Z7831 u44 44) u108 108),(R u72 Z285 72)⟩,⟨Z1394,(R (R (R Z5490 u22 22) u56 56) u112 112),Z1394,Z1394⟩,⟨Z2547,Z6622,Z2547,Z2547⟩,⟨Z3202,(R Z7135 u98 98),Z3202,Z3202⟩⟩,⟨⟨Z630,Z4468,Z630,Z630⟩,⟨Z1659,(R (R Z5739 u56 56) u96 96),Z1659,Z1659⟩,⟨Z2687,Z6763,Z2687,Z2687⟩,⟨Z3359,(R (R Z7273 u44 44) u108 108),Z3359,Z3359⟩⟩,⟨⟨Z926,(R Z4678 u56 56),Z926,Z926⟩,⟨(R u37 Z1969 37),Z6030,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2839,Z6887,Z2839,Z2839⟩,⟨Z3603,Z7538,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3864,Z7782,(R u1 Z42 1)⟩,⟨(R u24 (R (R Z1222 u8 8) u22 22) 24),(R (R Z5399 u56 56) u112 112),(R u24 (R (R Z1222 u8 8) u22 22) 24),(R u24 (R (R Z1222 u8 8) u22 22) 24)⟩,⟨(R u101 Z2320 101),Z6518,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3075 u44 44),Z7030,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z4318 u22 22),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u21 Z1455 21),(R Z5539 u96 96),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2578,(R (R Z6645 u44 44) u108 108),Z2578,Z2578⟩,⟨Z3245,Z7151,Z3245,Z3245⟩⟩,⟨⟨(R u78 Z705 78),(R (R Z4528 u96 96) u112 112),(R u78 Z705 78),(R u78 Z705 78)⟩,⟨Z1801,(R Z5778 u36 36),Z1801,Z1801⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z6829 u98 98),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3436,(R (R Z7346 u44 44) u108 108),Z3436,Z3436⟩⟩,⟨⟨(R u91 Z964 91),Z4722,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z2009,Z6078,Z2009,Z2009⟩,⟨Z2890,Z6914,Z2890,Z2890⟩,⟨Z3645,Z7564,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4062 u22 22) u76 76),(R (R Z7799 u44 44) u108 108),(R u1 Z101 1)⟩,⟨Z1329,(R Z5431 u22 22),Z1329,Z1329⟩,⟨Z2382,(R Z6556 u98 98),Z2382,Z2382⟩,⟨(R u57 Z3118 57),Z7059,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z459,(R Z4358 u22 22),Z459,Z459⟩,⟨Z1513,(R Z5608 u36 36),Z1513,Z1513⟩,⟨Z2618,Z6714,Z2618,Z2618⟩,⟨Z3274,Z7172,Z3274,Z3274⟩⟩,⟨⟨Z738,(R (R Z4574 u36 36) u56 56),Z738,Z738⟩,⟨(R (R Z1870 u98 98) u108 108),(R Z5850 u112 112),(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6851,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3496,Z7372,Z3496,Z3496⟩⟩,⟨⟨Z1005,(R (R Z5201 u79 79) u112 112),Z1005,Z1005⟩,⟨(R u121 Z2109 121),Z6134,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2930 121),Z6953,(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨Z3721,(R (R Z7715 u44 44) u108 108),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3791,(R (R (R Z7750 u44 44) u98 98) u108 108),(R u1 Z11 1)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R Z5323 u22 22) u56 56),(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨Z2188,Z6250,Z2188,Z2188⟩,⟨(R u57 Z2951 57),(R Z7000 u98 98),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u72 Z174 72),(R Z4224 u79 79),(R (R Z7819 u44 44) u108 108),(R u72 Z174 72)⟩,⟨(R u91 Z1380 91),(R (R Z5464 u22 22) u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z6602 u44 44) u108 108),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3187,Z7119,Z3187,Z3187⟩⟩,⟨⟨(R u91 Z554 91),Z4422,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1566 27),(R (R (R Z5713 u36 36) u56 56) u96 96),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2674,Z6745,Z2674,Z2674⟩,⟨Z3319,(R (R Z7258 u44 44) u108 108),Z3319,Z3319⟩⟩,⟨⟨(R Z909 u22 22),(R Z4652 u112 112),(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R u101 Z1904 101),Z5996,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2803,Z6871,Z2803,Z2803⟩,⟨Z3572,(R (R (R Z7524 u44 44) u98 98) u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3835,Z7770,(R u65 Z30 65)⟩,⟨(R u24 Z1158 24),(R Z5356 u112 112),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u37 Z2287 37),Z6390,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z2998,(R (R Z7016 u44 44) u108 108),Z2998,Z2998⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4280,Z7839,(R (R Z321 u5 5) u8 8)⟩,⟨(R u27 Z1399 27),(R (R Z5495 u22 22) u56 56),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2553,(R (R Z6629 u44 44) u108 108),Z2553,Z2553⟩,⟨Z3206,Z7139,Z3206,Z3206⟩⟩,⟨⟨(R (R Z643 u5 5) u14 14),(R Z4486 u112 112),(R (R Z643 u5 5) u14 14),(R (R Z643 u5 5) u14 14)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5750 u96 96),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2691,(R (R Z6772 u44 44) u108 108),Z2691,Z2691⟩,⟨Z3376,(R (R Z7277 u44 44) u108 108),Z3376,Z3376⟩⟩,⟨⟨Z930,Z4692,Z930,Z930⟩,⟨(R u37 Z1973 37),Z6058,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2849,Z6893,Z2849,Z2849⟩,⟨Z3616,Z7542,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3875,Z7786,(R u65 Z62 65)⟩,⟨(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),(R Z5404 u56 56),(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56)⟩,⟨Z2330,(R Z6536 u98 98),Z2330,Z2330⟩,⟨Z3093,Z7036,Z3093,Z3093⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R (R Z4326 u22 22) u96 96),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1470,(R Z5548 u36 36),Z1470,Z1470⟩,⟨(R Z2588 u98 98),(R (R Z6650 u44 44) u108 108),(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3257,(R (R Z7155 u44 44) u108 108),Z3257,Z3257⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R (R Z4540 u56 56) u96 96),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨Z1814,(R (R Z5783 u36 36) u56 56),Z1814,Z1814⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6835,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨Z3443,(R Z7356 u98 98),Z3443,Z3443⟩⟩,⟨⟨(R u91 Z973 91),Z4730,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z6086,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2897,Z6923,Z2897,Z2897⟩,⟨Z3668,(R Z7691 u98 98),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4076 u76 76),Z7803,(R u65 Z117 65)⟩,⟨Z1347,(R (R Z5436 u22 22) u112 112),Z1347,Z1347⟩,⟨Z2392,Z6570,Z2392,Z2392⟩,⟨(R u121 Z3138 121),Z7064,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z480 u14 14),(R Z4366 u22 22),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R (R Z1526 u14 14) u22 22),(R Z5616 u36 36),(R (R Z1526 u14 14) u22 22),(R (R Z1526 u14 14) u22 22)⟩,⟨Z2627,Z6722,Z2627,Z2627⟩,⟨Z3283,(R Z7205 u98 98),Z3283,Z3283⟩⟩,⟨⟨(R Z747 u16 16),(R Z4582 u36 36),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u37 Z1885 37),(R Z5857 u56 56),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2784,Z6855,Z2784,Z2784⟩,⟨Z3519,(R (R Z7377 u44 44) u108 108),Z3519,Z3519⟩⟩,⟨⟨Z1018,(R (R (R Z5218 u22 22) u56 56) u79 79),Z1018,Z1018⟩,⟨Z2126,(R (R Z6142 u44 44) u108 108),Z2126,Z2126⟩,⟨(R u121 Z2934 121),Z6957,(R u121 Z2934 121),(R u121 Z2934 121)⟩,⟨Z3749,(R (R (R Z7734 u44 44) u98 98) u108 108),Z3749,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3811,(R Z7754 u98 98),(R (R u1 Z18 1) u5 5)⟩,⟨Z1139,(R Z5333 u112 112),Z1139,Z1139⟩,⟨Z2209,(R Z6361 u98 98),Z2209,Z2209⟩,⟨(R u57 Z2955 57),Z7004,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z4240 u56 56) u79 79),(R (R Z7823 u44 44) u108 108),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z1384 91),(R (R (R Z5469 u22 22) u36 36) u56 56),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u57 Z2490 57),Z6606,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3194,Z7126,Z3194,Z3194⟩⟩,⟨⟨Z579,Z4436,Z579,Z579⟩,⟨(R u91 Z1592 91),(R (R Z5718 u96 96) u112 112),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2679,Z6750,Z2679,Z2679⟩,⟨Z3326,Z7263,Z3326,Z3326⟩⟩,⟨⟨Z914,(R (R Z4660 u56 56) u112 112),Z914,Z914⟩,⟨(R u101 Z1940 101),Z6006,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2824,Z6875,Z2824,Z2824⟩,⟨Z3578,(R Z7529 u98 98),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3841,Z7774,(R u65 Z34 65)⟩,⟨Z1193,(R Z5371 u96 96),Z1193,Z1193⟩,⟨(R u37 Z2296 37),(R Z6496 u98 98),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7020 u44 44) u108 108),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u72 Z332 72),Z4296,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u27 Z1403 27),(R (R Z5505 u22 22) u56 56),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2560,(R (R Z6635 u44 44) u108 108),Z2560,Z2560⟩,⟨Z3210,Z7143,Z3210,Z3210⟩⟩,⟨⟨(R u78 Z654 78),Z4504,(R u78 Z654 78),(R u78 Z654 78)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5767 u36 36),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2695,Z6795,Z2695,Z2695⟩,⟨Z3384,Z7283,Z3384,Z3384⟩⟩,⟨⟨Z934,Z4704,Z934,Z934⟩,⟨(R u101 Z1987 101),Z6065,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2854,Z6897,Z2854,Z2854⟩,⟨Z3632,(R (R Z7546 u44 44) u108 108),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3883,Z7790,(R u65 Z69 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z5421 u22 22) u36 36),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R (R Z2351 u14 14) u38 38),(R (R (R Z6542 u44 44) u98 98) u108 108),(R (R Z2351 u14 14) u38 38),(R (R Z2351 u14 14) u38 38)⟩,⟨(R Z3101 u108 108),(R Z7043 u98 98),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4336 u22 22),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1495 u85 85),Z5572,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2592 u98 98),Z6682,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3262,Z7159,Z3262,Z3262⟩⟩,⟨⟨(R u80 (R u78 Z713 78) 80),(R Z4548 u96 96),(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨Z1851,(R Z5788 u36 36),Z1851,Z1851⟩,⟨(R u101 Z2734 101),(R Z6842 u98 98),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3449,(R (R Z7363 u44 44) u108 108),Z3449,Z3449⟩⟩,⟨⟨(R u91 Z982 91),(R (R (R Z4962 u22 22) u56 56) u76 76),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u72 Z2056 72),Z6094,(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨(R Z2908 u88 88),Z6928,(R Z2908 u88 88),(R Z2908 u88 88)⟩,⟨Z3691,(R (R Z7698 u44 44) u108 108),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4096 u76 76) u112 112),Z7807,(R u65 Z127 65)⟩,⟨Z1352,(R (R Z5443 u22 22) u96 96),Z1352,Z1352⟩,⟨Z2403,(R (R Z6575 u44 44) u108 108),Z2403,Z2403⟩,⟨(R u121 Z3149 121),Z7084,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u78 Z492 78),(R Z4378 u96 96),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1535,(R Z5648 u56 56),Z1535,Z1535⟩,⟨Z2639,Z6726,Z2639,Z2639⟩,⟨Z3291,Z7209,Z3291,Z3291⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z4588 u36 36),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u101 Z1891 101),(R Z5871 u56 56),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2791,Z6859,Z2791,Z2791⟩,⟨Z3545,(R (R Z7381 u44 44) u108 108),Z3545,Z3545⟩⟩,⟨⟨Z1030,(R (R Z5248 u36 36) u79 79),Z1030,Z1030⟩,⟨(R Z2138 u44 44),Z6162,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2939 121),(R (R Z6985 u44 44) u108 108),(R u121 Z2939 121),(R u121 Z2939 121)⟩,⟨Z3759,(R Z7738 u98 98),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3817,(R Z7758 u98 98),(R u65 Z22 65)⟩,⟨(R (R Z1143 u85 85) u88 88),Z5338,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R Z2219 u108 108),Z6370,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2975 121),Z7008,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R Z4256 u22 22),(R (R Z7827 u44 44) u108 108),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u91 Z1389 91),(R (R Z5474 u22 22) u112 112),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u121 Z2516 121),Z6614,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3198,(R Z7131 u98 98),Z3198,Z3198⟩⟩,⟨⟨(R Z589 u44 44),(R Z4454 u56 56),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u24 Z1615 24),(R (R (R Z5734 u56 56) u96 96) u112 112),(R u24 Z1615 24),(R u24 Z1615 24)⟩,⟨Z2683,Z6759,Z2683,Z2683⟩,⟨Z3341,Z7268,Z3341,Z3341⟩⟩,⟨⟨Z921,(R Z4668 u112 112),Z921,Z921⟩,⟨(R u37 Z1959 37),Z6016,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2830 u56 56),Z6882,(R Z2830 u56 56),(R Z2830 u56 56)⟩,⟨Z3593,Z7533,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3860,(R (R Z7778 u44 44) u108 108),(R u1 Z38 1)⟩,⟨(R (R Z1197 u85 85) u88 88),(R Z5379 u36 36),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u101 Z2311 101),(R (R Z6507 u44 44) u108 108),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7025,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u72 Z383 72),Z4308,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u91 Z1429 91),Z5509,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2565,(R (R Z6641 u44 44) u108 108),Z2565,Z2565⟩,⟨Z3234,Z7147,Z3234,Z3234⟩⟩,⟨⟨(R u80 (R u78 Z699 78) 80),(R (R Z4514 u36 36) u96 96),(R u80 (R u78 Z699 78) 80),(R u80 (R u78 Z699 78) 80)⟩,⟨(R Z1788 u36 36),(R (R Z5773 u36 36) u112 112),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2700,Z6800,Z2700,Z2700⟩,⟨Z3415,Z7312,Z3415,Z3415⟩⟩,⟨⟨(R u27 Z941 27),(R Z4714 u56 56),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1997 101),(R (R Z6073 u44 44) u108 108),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2858,(R Z6907 u98 98),Z2858,Z2858⟩,⟨Z3639,(R (R Z7550 u44 44) u108 108),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3891,Z7795,(R u1 Z91 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z5427 u22 22) u56 56),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u78 Z2362 78),(R Z6548 u98 98),(R u78 Z2362 78),(R u78 Z2362 78)⟩,⟨(R u57 Z3106 57),Z7047,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4352 u22 22),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1500,(R Z5591 u112 112),Z1500,Z1500⟩,⟨Z2606,Z6702,Z2606,Z2606⟩,⟨Z3267,Z7165,Z3267,Z3267⟩⟩,⟨⟨(R u78 Z717 78),(R Z4560 u36 36),(R u78 Z717 78),(R u78 Z717 78)⟩,⟨(R (R Z1866 u98 98) u108 108),(R Z5844 u112 112),(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨Z2753,(R Z6847 u98 98),Z2753,Z2753⟩,⟨Z3467,Z7368,Z3467,Z3467⟩⟩,⟨⟨(R u24 Z995 24),(R (R (R Z5008 u56 56) u76 76) u96 96),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u121 Z2093 121),Z6126,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2917 57),(R Z6949 u98 98),(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨Z3708,(R (R Z7705 u44 44) u108 108),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z141,(R Z4112 u76 76),Z7811,Z141⟩,⟨Z1356,(R Z5452 u22 22),Z1356,Z1356⟩,⟨(R (R Z2431 u79 79) u112 112),Z6586,(R (R Z2431 u79 79) u112 112),(R (R Z2431 u79 79) u112 112)⟩,⟨Z3167,(R (R Z7088 u44 44) u108 108),Z3167,Z3167⟩⟩,⟨⟨(R Z509 u76 76),(R Z4396 u112 112),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u78 Z1546 78),(R (R Z5668 u36 36) u56 56),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2645,Z6734,Z2645,Z2645⟩,⟨(R Z3311 u112 112),(R Z7248 u98 98),(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩,⟨⟨(R u65 Z872 65),(R Z4608 u56 56),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u101 Z1895 101),Z5962,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2795,(R (R Z6863 u44 44) u108 108),Z2795,Z2795⟩,⟨Z3550,Z7394,Z3550,Z3550⟩⟩,⟨⟨(R Z1037 u88 88),(R (R Z5276 u36 36) u79 79),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z6196 u98 98),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2943 121),(R Z6992 u98 98),(R u121 Z2943 121),(R u121 Z2943 121)⟩,⟨Z3764,(R Z7742 u98 98),Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3784,(R Z7747 u98 98),(R u1 Z7 1)⟩,⟨(R u21 Z1060 21),(R (R Z5316 u22 22) u96 96),(R u21 Z1060 21),(R u21 Z1060 21)⟩,⟨Z2170,(R (R Z6207 u44 44) u108 108),Z2170,Z2170⟩,⟨(R u57 Z2948 57),(R Z6997 u98 98),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z166 u8 8) u36 36),(R Z4206 u79 79),Z7816,(R (R Z166 u8 8) u36 36)⟩,⟨(R u27 Z1377 27),(R (R Z5461 u22 22) u96 96),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2438,Z6598,Z2438,Z2438⟩,⟨Z3178,Z7093,Z3178,Z3178⟩⟩,⟨⟨(R u27 Z524 27),Z4416,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u27 Z1560 27),(R (R Z5708 u36 36) u96 96),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2656,(R (R Z6741 u44 44) u108 108),Z2656,Z2656⟩,⟨(R (R Z3316 u96 96) u112 112),(R Z7255 u98 98),(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨(R Z904 u22 22),(R Z4636 u56 56),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u101 Z1901 101),(R Z5990 u98 98),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2800,(R (R Z6868 u44 44) u108 108),Z2800,Z2800⟩,⟨Z3568,Z7516,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3825,(R Z7765 u98 98),(R u65 Z27 65)⟩,⟨(R u24 (R u21 Z1151 21) 24),Z5350,(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨(R u37 Z2281 37),Z6382,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2980 121),Z7013,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u78 (R u72 Z287 72) 78),(R Z4270 u96 96),(R (R Z7832 u44 44) u108 108),(R u78 (R u72 Z287 72) 78)⟩,⟨(R u27 Z1395 27),(R (R Z5491 u22 22) u112 112),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2548,Z6625,Z2548,Z2548⟩,⟨Z3203,(R Z7136 u98 98),Z3203,Z3203⟩⟩,⟨⟨Z634,(R Z4470 u96 96),Z634,Z634⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z5747 u56 56) u96 96),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2688,Z6765,Z2688,Z2688⟩,⟨Z3372,(R (R Z7274 u44 44) u108 108),Z3372,Z3372⟩⟩,⟨⟨Z927,(R Z4680 u56 56),Z927,Z927⟩,⟨(R u37 Z1970 37),Z6034,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2840,Z6890,Z2840,Z2840⟩,⟨Z3613,(R (R Z7539 u44 44) u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3866,Z7783,(R u1 Z43 1)⟩,⟨(R (R u24 (R Z1223 u22 22) 24) u56 56),(R Z5400 u112 112),(R (R u24 (R Z1223 u22 22) 24) u56 56),(R (R u24 (R Z1223 u22 22) 24) u56 56)⟩,⟨(R u101 Z2322 101),Z6526,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R Z3076 u44 44),Z7031,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R u72 Z392 72),(R Z4320 u22 22),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u21 Z1461 21),(R Z5545 u36 36),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2580,(R (R Z6646 u44 44) u108 108),Z2580,Z2580⟩,⟨Z3246,(R (R Z7152 u44 44) u108 108),Z3246,Z3246⟩⟩,⟨⟨(R u78 Z706 78),(R Z4532 u96 96),(R u78 Z706 78),(R u78 Z706 78)⟩,⟨Z1808,(R (R Z5779 u36 36) u56 56),Z1808,Z1808⟩,⟨(R u37 Z2712 37),Z6830,(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3437,(R Z7353 u98 98),Z3437,Z3437⟩⟩,⟨⟨(R u91 Z967 91),Z4724,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z2011,Z6082,Z2011,Z2011⟩,⟨Z2891,Z6915,Z2891,Z2891⟩,⟨Z3661,Z7566,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4064 u22 22) u76 76),(R (R Z7800 u44 44) u108 108),(R u1 Z103 1)⟩,⟨Z1330,(R (R Z5432 u22 22) u96 96),Z1330,Z1330⟩,⟨Z2386,(R Z6562 u98 98),Z2386,Z2386⟩,⟨(R u121 Z3132 121),Z7060,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z462,(R Z4360 u22 22),Z462,Z462⟩,⟨(R (R Z1521 u14 14) u22 22),(R (R Z5610 u36 36) u112 112),(R (R Z1521 u14 14) u22 22),(R (R Z1521 u14 14) u22 22)⟩,⟨Z2621,Z6715,Z2621,Z2621⟩,⟨Z3276,(R (R Z7181 u44 44) u108 108),Z3276,Z3276⟩⟩,⟨⟨Z739,(R (R Z4576 u36 36) u56 56),Z739,Z739⟩,⟨(R u37 Z1878 37),(R Z5851 u112 112),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),Z6852,(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩,⟨Z3508,Z7374,Z3508,Z3508⟩⟩,⟨⟨(R u24 Z1006 24),(R (R Z5209 u22 22) u79 79),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z2112,Z6136,Z2112,Z2112⟩,⟨(R u121 Z2931 121),Z6954,(R u121 Z2931 121),(R u121 Z2931 121)⟩,⟨Z3722,(R (R Z7716 u44 44) u108 108),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3792,(R (R (R Z7751 u44 44) u98 98) u108 108),(R u1 Z15 1)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),Z5327,(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R Z2193 u44 44),Z6262,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2952 57),Z7001,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u72 Z186 72),(R (R Z4226 u79 79) u112 112),(R (R Z7820 u44 44) u108 108),(R u72 Z186 72)⟩,⟨(R u91 Z1381 91),(R (R (R Z5466 u22 22) u36 36) u112 112),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2458 u16 16) u44 44),(R (R Z6603 u44 44) u108 108),(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,⟨Z3188,(R (R Z7121 u44 44) u108 108),Z3188,Z3188⟩⟩,⟨⟨(R u91 Z558 91),Z4424,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1570 27),(R (R Z5714 u36 36) u96 96),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2675,Z6746,Z2675,Z2675⟩,⟨Z3321,Z7260,Z3321,Z3321⟩⟩,⟨⟨Z910,(R Z4656 u112 112),Z910,Z910⟩,⟨(R u101 Z1933 101),Z5998,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2804,Z6872,Z2804,Z2804⟩,⟨Z3574,(R Z7525 u98 98),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3837,Z7771,(R u65 Z31 65)⟩,⟨(R u21 Z1160 21),Z5361,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u37 Z2290 37),Z6394,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7017 u44 44) u108 108),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R Z4286 u112 112),Z7845,(R (R Z322 u5 5) u8 8)⟩,⟨(R u27 Z1400 27),(R Z5500 u22 22),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2554,(R (R Z6630 u44 44) u108 108),Z2554,Z2554⟩,⟨Z3207,Z7140,Z3207,Z3207⟩⟩,⟨⟨(R Z644 u5 5),(R Z4488 u112 112),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5752 u96 96),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2692,Z6773,Z2692,Z2692⟩,⟨Z3378,Z7279,Z3378,Z3378⟩⟩,⟨⟨Z931,(R Z4694 u56 56),Z931,Z931⟩,⟨(R u37 Z1974 37),(R Z6061 u98 98),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2850,(R (R Z6894 u44 44) u108 108),Z2850,Z2850⟩,⟨Z3618,Z7543,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3879,Z7787,(R u65 Z63 65)⟩,⟨Z1254,(R Z5408 u56 56),Z1254,Z1254⟩,⟨Z2332,(R Z6538 u98 98),Z2332,Z2332⟩,⟨Z3096,Z7037,Z3096,Z3096⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4328 u22 22) u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1477,(R Z5550 u36 36),Z1477,Z1477⟩,⟨Z2589,(R (R Z6651 u44 44) u108 108),Z2589,Z2589⟩,⟨Z3258,(R (R Z7156 u44 44) u108 108),Z3258,Z3258⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R Z4542 u96 96),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨Z1815,(R (R Z5784 u36 36) u56 56),Z1815,Z1815⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6837,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨Z3445,(R Z7357 u98 98),Z3445,Z3445⟩⟩,⟨⟨(R u91 Z977 91),Z4732,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6087,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2899,Z6924,Z2899,Z2899⟩,⟨Z3670,(R Z7693 u98 98),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4080 u76 76) u96 96),Z7804,(R u65 Z118 65)⟩,⟨Z1348,(R (R Z5439 u22 22) u56 56),Z1348,Z1348⟩,⟨Z2394,Z6571,Z2394,Z2394⟩,⟨(R u121 Z3142 121),Z7065,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z481 u14 14),(R Z4368 u22 22),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1531,(R Z5621 u56 56),Z1531,Z1531⟩,⟨Z2630,Z6723,Z2630,Z2630⟩,⟨(R Z3286 u56 56),Z7206,(R Z3286 u56 56),(R Z3286 u56 56)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4584 u36 36),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z5863 u56 56),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2786,(R (R Z6856 u44 44) u108 108),Z2786,Z2786⟩,⟨Z3521,(R (R Z7378 u44 44) u108 108),Z3521,Z3521⟩⟩,⟨⟨Z1019,(R (R Z5220 u22 22) u79 79),Z1019,Z1019⟩,⟨Z2134,(R (R Z6143 u44 44) u108 108),Z2134,Z2134⟩,⟨(R u121 Z2935 121),Z6958,(R u121 Z2935 121),(R u121 Z2935 121)⟩,⟨Z3750,(R Z7735 u98 98),Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3813,(R Z7755 u98 98),(R u65 Z19 65)⟩,⟨Z1140,Z5334,Z1140,Z1140⟩,⟨Z2211,(R Z6362 u98 98),Z2211,Z2211⟩,⟨(R u57 Z2956 57),Z7005,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4250 u79 79),(R (R Z7824 u44 44) u108 108),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1385 91),(R (R Z5470 u22 22) u36 36),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u57 Z2493 57),Z6607,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3195,(R Z7128 u98 98),Z3195,Z3195⟩⟩,⟨⟨(R Z586 u16 16),(R Z4442 u112 112),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u91 Z1597 91),(R (R Z5721 u56 56) u96 96),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2680,Z6753,Z2680,Z2680⟩,⟨Z3327,Z7264,Z3327,Z3327⟩⟩,⟨⟨Z916,(R Z4662 u112 112),Z916,Z916⟩,⟨(R u101 Z1941 101),Z6007,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R Z2827 u56 56),Z6876,(R Z2827 u56 56),(R Z2827 u56 56)⟩,⟨Z3579,(R Z7530 u98 98),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z35,Z3854,Z7775,Z35⟩,⟨Z1194,(R Z5376 u36 36),Z1194,Z1194⟩,⟨(R u101 Z2304 101),Z6498,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7021 u44 44) u108 108),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z352 u79 79),(R Z4300 u56 56),(R Z352 u79 79),(R Z352 u79 79)⟩,⟨(R u27 Z1404 27),(R Z5506 u22 22),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2561,(R (R Z6637 u44 44) u108 108),Z2561,Z2561⟩,⟨Z3211,Z7144,Z3211,Z3211⟩⟩,⟨⟨Z663,Z4506,Z663,Z663⟩,⟨(R Z1737 u38 38),(R (R (R Z5770 u36 36) u56 56) u112 112),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2696,Z6797,Z2696,Z2696⟩,⟨Z3385,Z7286,Z3385,Z3385⟩⟩,⟨⟨Z935,Z4708,Z935,Z935⟩,⟨(R u101 Z1988 101),Z6066,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2855,Z6898,Z2855,Z2855⟩,⟨Z3633,(R (R Z7547 u44 44) u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z88,Z3884,Z7791,Z88⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5422 u22 22),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R (R Z2353 u14 14) u38 38),(R (R (R Z6543 u44 44) u98 98) u108 108),(R (R Z2353 u14 14) u38 38),(R (R Z2353 u14 14) u38 38)⟩,⟨(R Z3102 u108 108),Z7044,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4342 u22 22) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1496,Z5578,Z1496,Z1496⟩,⟨(R Z2593 u98 98),Z6690,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3263,Z7160,Z3263,Z3263⟩⟩,⟨⟨(R u78 Z714 78),(R Z4550 u96 96),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1854,(R Z5812 u56 56),Z1854,Z1854⟩,⟨(R u101 Z2738 101),(R Z6843 u98 98),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3460,Z7364,Z3460,Z3460⟩⟩,⟨⟨Z985,(R (R Z4964 u22 22) u76 76),Z985,Z985⟩,⟨(R Z2058 u112 112),Z6098,(R Z2058 u112 112),(R Z2058 u112 112)⟩,⟨(R Z2909 u88 88),Z6929,(R Z2909 u88 88),(R Z2909 u88 88)⟩,⟨Z3692,Z7699,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4100 u76 76),Z7808,(R u65 Z129 65)⟩,⟨Z1353,(R (R Z5444 u22 22) u36 36),Z1353,Z1353⟩,⟨Z2420,Z6580,Z2420,Z2420⟩,⟨(R u121 Z3150 121),(R Z7085 u98 98),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z495,(R Z4380 u96 96),Z495,Z495⟩,⟨(R u78 Z1543 78),(R Z5649 u56 56),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2641,Z6728,Z2641,Z2641⟩,⟨Z3292,(R Z7238 u98 98),Z3292,Z3292⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4592,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u101 Z1892 101),(R (R Z5927 u44 44) u108 108),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2792,Z6860,Z2792,Z2792⟩,⟨Z3546,(R (R Z7382 u44 44) u108 108),Z3546,Z3546⟩⟩,⟨⟨Z1031,(R (R (R Z5258 u36 36) u79 79) u96 96),Z1031,Z1031⟩,⟨(R Z2139 u44 44),Z6165,(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨(R u121 Z2940 121),Z6986,(R u121 Z2940 121),(R u121 Z2940 121)⟩,⟨Z3760,(R Z7739 u98 98),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3818,(R Z7759 u98 98),(R u65 Z23 65)⟩,⟨(R (R Z1144 u85 85) u88 88),Z5339,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R Z2220 u108 108),(R (R Z6374 u44 44) u108 108),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2976 121),(R (R Z7009 u44 44) u108 108),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R (R (R (R Z271 u5 5) u8 8) u14 14) u22 22) u38 38),Z4258,(R (R Z7828 u44 44) u108 108),(R (R (R (R (R Z271 u5 5) u8 8) u14 14) u22 22) u38 38)⟩,⟨(R u91 Z1390 91),(R Z5479 u22 22),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u121 Z2529 121),Z6617,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3199,(R Z7132 u98 98),Z3199,Z3199⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z4456 u56 56),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u24 Z1617 24),(R (R Z5735 u96 96) u112 112),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2684,Z6760,Z2684,Z2684⟩,⟨Z3351,Z7270,Z3351,Z3351⟩⟩,⟨⟨Z922,(R Z4670 u112 112),Z922,Z922⟩,⟨(R u37 Z1960 37),Z6018,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2831 u56 56),Z6883,(R Z2831 u56 56),(R Z2831 u56 56)⟩,⟨Z3596,Z7534,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3861,(R (R Z7779 u44 44) u108 108),(R u1 Z39 1)⟩,⟨(R (R Z1198 u85 85) u88 88),(R Z5381 u36 36),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u101 Z2313 101),(R (R Z6508 u44 44) u108 108),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3052,Z7026,Z3052,Z3052⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4312,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R (R Z1446 u76 76) u96 96),Z5519,(R (R Z1446 u76 76) u96 96),(R (R Z1446 u76 76) u96 96)⟩,⟨Z2568,(R (R Z6642 u44 44) u108 108),Z2568,Z2568⟩,⟨Z3239,Z7148,Z3239,Z3239⟩⟩,⟨⟨(R u80 (R u78 Z700 78) 80),(R (R Z4516 u36 36) u96 96),(R u80 (R u78 Z700 78) 80),(R u80 (R u78 Z700 78) 80)⟩,⟨(R Z1789 u36 36),(R Z5774 u36 36),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u37 Z2703 37),Z6801,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3417,(R (R Z7313 u44 44) u108 108),Z3417,Z3417⟩⟩,⟨⟨(R u27 Z945 27),(R Z4716 u56 56),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1998 101),(R (R Z6074 u44 44) u108 108),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2886,Z6909,Z2886,Z2886⟩,⟨Z3641,(R (R Z7551 u44 44) u108 108),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3915 u22 22),Z7796,(R u1 Z92 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5428 u22 22),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u78 Z2365 78),(R Z6549 u98 98),(R u78 Z2365 78),(R u78 Z2365 78)⟩,⟨(R u57 Z3111 57),Z7052,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4354 u22 22) u56 56),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1501,(R (R Z5601 u96 96) u112 112),Z1501,Z1501⟩,⟨Z2613,Z6704,Z2613,Z2613⟩,⟨Z3268,Z7167,Z3268,Z3268⟩⟩,⟨⟨(R u78 Z722 78),(R (R Z4564 u36 36) u112 112),(R u78 Z722 78),(R u78 Z722 78)⟩,⟨(R Z1867 u98 98),(R (R Z5847 u56 56) u112 112),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2758,Z6848,Z2758,Z2758⟩,⟨Z3489,Z7369,Z3489,Z3489⟩⟩,⟨⟨(R u24 Z1000 24),(R (R (R Z5014 u36 36) u76 76) u112 112),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u121 Z2096 121),(R Z6129 u98 98),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2926 57),Z6950,(R u57 Z2926 57),(R u57 Z2926 57)⟩,⟨Z3712,(R (R Z7712 u44 44) u108 108),Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z149,(R Z4116 u76 76),Z7812,Z149⟩,⟨Z1357,(R (R (R Z5454 u22 22) u36 36) u96 96),Z1357,Z1357⟩,⟨(R (R Z2432 u79 79) u112 112),Z6590,(R (R Z2432 u79 79) u112 112),(R (R Z2432 u79 79) u112 112)⟩,⟨Z3172,Z7089,Z3172,Z3172⟩⟩,⟨⟨Z512,(R Z4406 u56 56),Z512,Z512⟩,⟨(R Z1548 u96 96),(R Z5671 u36 36),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2646,Z6737,Z2646,Z2646⟩,⟨(R Z3312 u96 96),(R Z7249 u98 98),(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩,⟨⟨Z883,Z4612,Z883,Z883⟩,⟨(R u101 Z1896 101),Z5963,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2796,(R (R Z6864 u44 44) u108 108),Z2796,Z2796⟩,⟨Z3551,Z7395,Z3551,Z3551⟩⟩,⟨⟨(R Z1038 u88 88),(R (R (R Z5294 u56 56) u79 79) u112 112),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R (R Z2165 u98 98) u108 108),Z6198,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u121 Z2944 121),(R Z6993 u98 98),(R u121 Z2944 121),(R u121 Z2944 121)⟩,⟨Z3775,(R Z7743 u98 98),Z3775,Z3775⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35462 ok35462)
