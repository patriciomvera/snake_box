import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H4_R1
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
private def s28734 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227925) (lf 57349) (lf 57349)) (node (lf 106113677893777) (lf 6346382606463792283672) (lf 106113677893777) (lf 106113677893777)) (node (lf 103916399665325) (lf 1071953477465129008) (lf 103916399665325) (lf 103916399665325)) (lf 8121098343)) (node (node (lf 702640716170477700) (lf 3359055) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 828759099802173576) (lf 9297969746852769595420) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 9445602264933595545776) (lf 13288767508) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 9372026984762097385646)) (node (node (lf 10671546503) (lf 1008889888743620632) (lf 10671546503) (lf 10671546503)) (node (lf 1450033) (lf 9298239971626505338924) (lf 1450033) (lf 1450033)) (node (lf 1108007568553951382) (lf 129757136912476) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 991289)) (node (node (lf 88521223348365) (lf 864776900026302492) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564839) (lf 98415687041036) (lf 1564839) (lf 1564839)) (lf 105784551419033653416149022) (lf 9445881521099734106302))) (node (node (node (lf 1204359) (lf 3277089) (lf 1204359) (lf 1204359)) (node (lf 319523) (lf 6862963498122637312024) (lf 319523) (lf 319523)) (node (lf 9298010295745849426076) (lf 6936669403027247153164) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 13282196226605658701864)) (node (node (lf 87970662154376) (lf 3309929) (lf 87970662154376) (lf 87970662154376)) (node (lf 4094009357) (lf 9298239962830412316700) (lf 4094009357) (lf 4094009357)) (node (lf 1035945575865442438) (lf 13288816666) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 141303419347121)) (node (node (lf 828750302635278484) (lf 1116979578335592478) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 132503030849681) (lf 7084387492795500675124) (lf 132503030849681) (lf 132503030849681)) (lf 8120868889) (lf 16846250171)) (node (node (lf 18144022454295) (lf 837761899331797032) (lf 18144022454295) (lf 18144022454295)) (node (lf 12416622745) (lf 16577151002) (lf 12416622745) (lf 12416622745)) (lf 9371950412022486253726) (lf 70926889590881))) (node (node (node (lf 1155205) (lf 3178801) (lf 1155205) (lf 1155205)) (node (lf 99517413499043) (lf 8855446045267516456984) (lf 99517413499043) (lf 99517413499043)) (node (lf 12819325103) (lf 8117414146134136815628) (lf 12819325103) (lf 12819325103)) (lf 68727060930605)) (node (node (lf 1220629) (lf 3473779) (lf 1220629) (lf 1220629)) (node (lf 103915728511117) (lf 8486285992607378423848) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449862223) (lf 140748226822176) (lf 7449862223) (lf 7449862223)) (lf 2056419)) (node (node (lf 8043618172539877081226) (lf 1008911878976176192) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 483379) (lf 9298239979323086733370) (lf 483379) (lf 483379)) (lf 14832853147) (lf 139105067180253)) (node (node (lf 122606352326807) (lf 1135001673762045996) (lf 122606352326807) (lf 122606352326807)) (node (lf 138001394393243) (lf 1622195) (lf 138001394393243) (lf 138001394393243)) (lf 140752589668572) (lf 141304224751809))) (node (node (node (lf 92919001391241) (lf 3359035) (lf 92919001391241) (lf 92919001391241)) (node (lf 11745435815) (lf 6641602571436743295004) (lf 11745435815) (lf 11745435815)) (node (lf 96718788228421268288241712) (lf 14764703758) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 1135039063399366828)) (node (node (lf 117108257235077) (lf 85771571781660) (lf 117108257235077) (lf 117108257235077)) (node (lf 61026184060943) (lf 9297969755648862617644) (lf 61026184060943) (lf 61026184060943)) (node (lf 6241820755) (lf 122057602613296) (lf 6241820755) (lf 6241820755)) (lf 16712114389)) (node (node (lf 51129505521677) (lf 1135043454868357240) (lf 51129505521677) (lf 51129505521677)) (node (lf 103915996881045) (lf 9150612004428334268512) (lf 103915996881045) (lf 103915996881045)) (lf 12839492374438441811996) (lf 9335178535360133824700)) (node (node (lf 53330676293661) (lf 963875883037933632) (lf 53330676293661) (lf 53330676293661)) (node (lf 68723570860061) (lf 9396355084) (lf 68723570860061) (lf 68723570860061)) (lf 15369789605) (lf 3514795)))) (node (node (node (node (lf 155655) (lf 3490073) (lf 155655) (lf 155655)) (node (lf 123705863905425) (lf 8855139800492854706200) (lf 123705863905425) (lf 123705863905425)) (node (lf 139100906021021) (lf 14765064284) (lf 139100906021021) (lf 139100906021021)) (lf 8121016361)) (node (node (lf 25840603750407) (lf 3178845) (lf 25840603750407) (lf 25840603750407)) (node (lf 1342130966160048162) (lf 8265006121918684200988) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 680003) (lf 130851816718356) (lf 680003) (lf 680003)) (lf 70926084202605)) (node (node (lf 18143619768341) (lf 774704902311346204) (lf 18143619768341) (lf 18143619768341)) (node (lf 35737416622121) (lf 9372080991117006307372) (lf 35737416622121) (lf 35737416622121)) (node (lf 8120885333) (lf 130856782774366) (lf 8120885333) (lf 8120885333)) (lf 136905708437688)) (node (node (lf 121506840682637) (lf 1026906486611935260) (lf 121506840682637) (lf 121506840682637)) (node (lf 2023591) (lf 2023560) (lf 2023591) (lf 2023591)) (lf 123710025162959) (lf 2105473))) (node (node (node (lf 1335443) (lf 3227941) (lf 1335443) (lf 1335443)) (node (lf 15235080355) (lf 9150359763266782461976) (lf 15235080355) (lf 15235080355)) (node (lf 4362592303) (lf 6936696424625011425292) (lf 4362592303) (lf 4362592303)) (lf 8255283307)) (node (node (lf 792721505079361672) (lf 3260781) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 26941055082509) (lf 8264916051025648255006) (lf 26941055082509) (lf 26941055082509)) (node (lf 745539) (lf 130852219371546) (lf 745539) (lf 745539)) (lf 140753663541424)) (node (node (lf 1269787) (lf 783718703467708456) (lf 1269787) (lf 1269787)) (node (lf 106114751766673) (lf 8855301945472603127860) (lf 106114751766673) (lf 106114751766673)) (lf 991257) (lf 68727732019293)) (node (node (lf 18144022421519) (lf 1035920282936459304) (lf 18144022421519) (lf 18144022421519)) (node (lf 16711688377) (lf 806241101328810020) (lf 16711688377) (lf 16711688377)) (lf 53332690051105) (lf 70926889394241))) (node (node (node (lf 1105927) (lf 3309873) (lf 1105927) (lf 1105927)) (node (lf 125905692598437) (lf 6346391615862070296604) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325167) (lf 129751768203276) (lf 17114325167) (lf 17114325167)) (lf 13429788191944845590572)) (node (node (lf 83417800140907063963435012) (lf 3187075) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 130304812884133) (lf 8855446054063609479208) (lf 130304812884133) (lf 130304812884133)) (node (lf 14966972615) (lf 891816091318714404) (lf 14966972615) (lf 14966972615)) (lf 1859763)) (node (node (lf 33537319477275) (lf 1135012668542779456) (lf 33537319477275) (lf 33537319477275)) (node (lf 1466515) (lf 9298167925027583557696) (lf 1466515) (lf 1466515)) (lf 14698569883) (lf 141304224719037)) (node (node (lf 999887088878043286) (lf 1008901983707070510) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 1126003273486450842) (lf 16577691740) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 6913024035) (lf 141303419248833))) (node (node (node (lf 756688309476966532) (lf 3309885) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1384489) (lf 8855211860285916020764) (lf 1384489) (lf 1384489)) (node (lf 106115691323553) (lf 17180917774) (lf 106115691323553) (lf 106115691323553)) (lf 110621361578709332567638062)) (node (node (lf 7822122132367603810436) (lf 95667176431662) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7449600047) (lf 8265006130714777223212) (lf 7449600047) (lf 7449600047)) (node (lf 14832804051) (lf 13289095228) (lf 14832804051) (lf 14832804051)) (lf 16980549813)) (node (node (lf 51131384569877) (lf 711652313672171544) (lf 51131384569877) (lf 51131384569877)) (node (lf 9002857885867424759956) (lf 9298276029010826690656) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 123709890928797) (lf 115457138711704186634747998)) (node (node (lf 10625756967207516225564) (lf 1135012668878323776) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 35738221912093) (lf 846758102933405716) (lf 35738221912093) (lf 35738221912093)) (lf 1099008066820260004) (lf 3195149)))) (node (node (node (node (lf 548883) (lf 3277083) (lf 548883) (lf 548883)) (node (lf 8264866511433774596240) (lf 7822131139562495524888) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 139101174472877) (lf 17180983424) (lf 139101174472877) (lf 139101174472877)) (lf 7584129065)) (node (node (lf 1216014782356905990) (lf 3293533) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1417261) (lf 8855401011470265925660) (lf 1417261) (lf 1417261)) (node (lf 1867908) (lf 8117288053041151606810) (lf 1867908) (lf 1867908)) (lf 70926084202545)) (node (node (lf 10330428900450345598996) (lf 1080949681804935196) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 62126769446953) (lf 8855392014166615818286) (lf 62126769446953) (lf 62126769446953)) (node (lf 991319) (lf 140753461313646) (lf 991319) (lf 991319)) (lf 8523833403)) (node (node (lf 121508719730837) (lf 1134992877669023772) (lf 121508719730837) (lf 121508719730837)) (node (lf 4362543157) (lf 1466382) (lf 4362543157) (lf 4362543157)) (lf 123710025097375) (lf 70927023841345))) (node (node (node (lf 2483134469) (lf 3162411) (lf 2483134469) (lf 2483134469)) (node (lf 88253503491431971867082756) (lf 8264925054926368129048) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228341791) (lf 891802895568371724) (lf 4228341791) (lf 4228341791)) (lf 1007723)) (node (node (lf 1812127763) (lf 3211631) (lf 1812127763) (lf 1812127763)) (node (lf 59926672416781) (lf 9150593953745941037086) (lf 59926672416781) (lf 59926672416781)) (node (lf 1794255) (lf 103364830920736) (lf 1794255) (lf 1794255)) (lf 2056437)) (node (node (lf 10404368998033204142098) (lf 1080958477897957420) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 132504104607913) (lf 9298239976024551850036) (lf 132504104607913) (lf 132504104607913)) (lf 8255152219) (lf 68727329366109)) (node (node (lf 34636696870927) (lf 783720902826508332) (lf 34636696870927) (lf 34636696870927)) (node (lf 9150449853405299277976) (lf 12013928496) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 8657838173) (lf 70926084087873))) (node (node (node (lf 11208302727) (lf 3424565) (lf 11208302727) (lf 11208302727)) (node (lf 6641602578041397330052) (lf 6862945485923151052828) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 35738356162593) (lf 792718200033984526) (lf 35738356162593) (lf 35738356162593)) (lf 139104396091621)) (node (node (lf 83418980840616371656237060) (lf 3441021) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1062952877965025444) (lf 9150611973642008690728) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 102157552558725185994768402) (lf 122056797306916) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 8121131093)) (node (node (lf 51129237069845) (lf 1135023663659057236) (lf 51129237069845) (lf 51129237069845)) (node (lf 33538661720085) (lf 9372026958916594040896) (lf 33538661720085) (lf 33538661720085)) (lf 68725987057755) (lf 139104664527069)) (node (node (lf 1318945) (lf 1116988374764159022) (lf 1318945) (lf 1318945)) (node (lf 35738222026797) (lf 16577708126) (lf 35738222026797) (lf 35738222026797)) (lf 15369789603) (lf 9482770506746634698944))) (node (node (node (lf 1269899) (lf 3522881) (lf 1269899) (lf 1269899)) (node (lf 92919941079177) (lf 7084333436405832597532) (lf 92919941079177) (lf 92919941079177)) (node (lf 106115557105825) (lf 6936696429023057936404) (lf 106115557105825) (lf 106115557105825)) (lf 140203907735783)) (node (node (lf 7822230220957885309060) (lf 116557897359444) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 131403519221927) (lf 9371810775139363586092) (lf 131403519221927) (lf 131403519221927)) (node (lf 14832803989) (lf 130854501072956) (lf 14832803989) (lf 14832803989)) (lf 991351)) (node (node (lf 103914654638235) (lf 1008889889079164952) (lf 103914654638235) (lf 103914654638235)) (node (lf 1515699) (lf 9150621013826612281444) (lf 1515699) (lf 1515699)) (lf 1008927827197329564) (lf 141304358985967)) (node (node (lf 106113677910173) (lf 1117015862554853472) (lf 106113677910173) (lf 106113677910173)) (node (lf 68723570810925) (lf 10335879194) (lf 68723570810925) (lf 68723570810925)) (lf 1108016365720846534) (lf 3326221)))) (node (node (node (node (lf 1138821) (lf 3490079) (lf 1138821) (lf 1138821)) (node (lf 8265006124671490523280) (lf 9150296712871999160344) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 139100905906333) (lf 81373255860236) (lf 139100905906333) (lf 139100905906333)) (lf 991345)) (node (node (lf 88520417976457) (lf 3318163) (lf 88520417976457) (lf 88520417976457)) (node (lf 7315267629) (lf 8486529180390187106332) (lf 7315267629) (lf 7315267629)) (node (lf 126458200178887) (lf 8191147086930162090010) (lf 126458200178887) (lf 126458200178887)) (lf 8657969201)) (node (node (lf 101715631349909) (lf 1144000076588236828) (lf 101715631349909) (lf 101715631349909)) (node (lf 11216124835161333661736) (lf 9150611976940543574062) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 8120967253) (lf 16980598971)) (node (node (lf 8117414157133615939724) (lf 1080950781652107294) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4362543129) (lf 12013699092) (lf 4362543129) (lf 4362543129)) (lf 8265145767599913156766) (lf 70927023743073))) (node (node (node (lf 11074084997) (lf 3309867) (lf 11074084997) (lf 11074084997)) (node (lf 88255274414894044227608580) (lf 8855392002071987912728) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12953575611) (lf 8117360102938608271372) (lf 12953575611) (lf 12953575611)) (lf 16040943843)) (node (node (lf 10403111059) (lf 3482023) (lf 10403111059) (lf 10403111059)) (node (lf 59927477723149) (lf 9150359772062875484200) (lf 59927477723149) (lf 59927477723149)) (node (lf 1794187) (lf 120957017227296) (lf 1794187) (lf 1794187)) (lf 2056439)) (node (node (lf 6862900449933387776138) (lf 837768496066019380) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8855301943827497320592) (lf 9150449853951027707962) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 8255135771) (lf 114852675792889672658288700)) (node (node (lf 86441664369572614550765582) (lf 1008900884195442732) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8254873627) (lf 12617932860) (lf 8254873627) (lf 8254873627)) (lf 141302345490653) (lf 141304359002305))) (node (node (node (lf 891803995751907463) (lf 3408183) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 8412526040113556504708) (lf 8855193845887406506012) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 70922862567457) (lf 11811553294) (lf 70922862567457) (lf 70922862567457)) (lf 1135039063399416036)) (node (node (lf 117108525670547) (lf 3408255) (lf 117108525670547) (lf 117108525670547)) (node (lf 8707709976289488437388) (lf 7084333445201925619756) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698602707) (lf 103365904662576) (lf 14698602707) (lf 14698602707)) (lf 8389566517)) (node (node (lf 18143888187405) (lf 1135030259721961539) (lf 18143888187405) (lf 18143888187405)) (node (lf 93091568025198314593337364) (lf 9150593983432754987092) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 12839492374438441861204) (lf 9445872513900345131228)) (node (node (lf 35736342749209) (lf 1144013271063314484) (lf 35736342749209) (lf 35736342749209)) (node (lf 33539064504349) (lf 15973376110) (lf 33539064504349) (lf 33539064504349)) (lf 7315693667) (lf 3227907))) (node (node (node (lf 147337511141389) (lf 3244363) (lf 147337511141389) (lf 147337511141389)) (node (lf 101716168319113) (lf 6862999529118679597084) (lf 101716168319113) (lf 101716168319113)) (node (lf 141300197695665) (lf 96766955749396) (lf 141300197695665) (lf 141300197695665)) (lf 9372026984762366017742)) (node (node (lf 10268893319) (lf 136349106659448) (lf 10268893319) (lf 10268893319)) (node (lf 130853696299174) (lf 8855446056262632734764) (lf 130853696299174) (lf 130853696299174)) (node (lf 1761367) (lf 15839314028) (lf 1761367) (lf 1761367)) (lf 2023655)) (node (node (lf 121506572230805) (lf 774704907478728732) (lf 121506572230805) (lf 121506572230805)) (node (lf 2023609) (lf 9298276037806919712880) (lf 2023609) (lf 2023609)) (lf 1826911) (lf 141304358756543)) (node (node (lf 123705863954577) (lf 1135039057157390448) (lf 123705863954577) (lf 123705863954577)) (node (lf 95509714830349899919622172) (lf 11006967844) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 7584145509) (lf 3293455))))) (node (node (node (node (node (lf 155653) (lf 3277077) (lf 155653) (lf 155653)) (node (lf 123705863938193) (lf 6420169582758764707864) (lf 123705863938193) (lf 123705863938193)) (node (lf 139100906021045) (lf 12617580604) (lf 139100906021045) (lf 139100906021045)) (lf 925799)) (node (node (lf 774698310208405636) (lf 3162451) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 828759099802157192) (lf 7084387479601361141788) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 9445602264933595480224) (lf 120956211920916) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 9372022478413690945710)) (node (node (lf 14429708439) (lf 1116976279800709144) (lf 14429708439) (lf 14429708439)) (node (lf 26941189365801) (lf 9372026947921477763116) (lf 26941189365801) (lf 26941189365801)) (node (lf 1108003719927611542) (lf 130856648556636) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 140754200477940)) (node (node (lf 103914654638229) (lf 954848892573876252) (lf 103914654638229) (lf 103914654638229)) (node (lf 1564823) (lf 1114163) (lf 1564823) (lf 1564823)) (lf 105785658228184424664121374) (lf 9445881521099733975230))) (node (node (node (lf 1335431) (lf 3326241) (lf 1335431) (lf 1335431)) (node (lf 811043) (lf 7084324427007554584600) (lf 811043) (lf 811043)) (node (lf 9298023808193998979228) (lf 84671790792716) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 1925227)) (node (node (lf 96766755176584) (lf 3178861) (lf 96766755176584) (lf 96766755176584)) (node (lf 7315365933) (lf 9298275991627431346204) (lf 7315365933) (lf 7315365933)) (node (lf 647235) (lf 120956614574106) (lf 647235) (lf 647235)) (lf 140753663541484)) (node (node (lf 828746454143238280) (lf 1134993976845107230) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106114751766697) (lf 8855274923874838855732) (lf 106114751766697) (lf 106114751766697)) (lf 991329) (lf 16846119099)) (node (node (lf 18144022454287) (lf 864783497096069160) (lf 18144022454287) (lf 18144022454287)) (node (lf 16711622837) (lf 12013797408) (lf 16711622837) (lf 16711622837)) (lf 1843297) (lf 70926889590849))) (node (node (node (lf 11074183301) (lf 3211569) (lf 11074183301) (lf 11074183301)) (node (lf 125905692565667) (lf 9150593950447406153752) (lf 125905692565667) (lf 125905692565667)) (node (lf 12819325087) (lf 13288701964) (lf 12819325087) (lf 12819325087)) (lf 13429788193594314408036)) (node (node (lf 29139004497941) (lf 3539315) (lf 29139004497941) (lf 29139004497941)) (node (lf 130304812916909) (lf 8855220874082240544808) (lf 130304812916909) (lf 130304812916909)) (node (lf 6375989263) (lf 891809494248849444) (lf 6375989263) (lf 6375989263)) (lf 2056403)) (node (node (lf 1286173) (lf 1080969473014235200) (lf 1286173) (lf 1286173)) (node (lf 1482931) (lf 9298276008120105762874) (lf 1482931) (lf 1482931)) (lf 14967070931) (lf 139105067180221)) (node (node (lf 122608365609119) (lf 1144008873016803372) (lf 122608365609119) (lf 122608365609119)) (node (lf 855787295844221082) (lf 1622135) (lf 855787295844221082) (lf 855787295844221082)) (lf 123709958095008) (lf 141304224555201))) (node (node (node (lf 6198790635083801870468) (lf 3391803) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 15503532199) (lf 6862963500321660567580) (lf 15503532199) (lf 15503532199)) (node (lf 96718788228421268288176160) (lf 14898937870) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 1957999)) (node (node (lf 117110136316053) (lf 86871083409438) (lf 117110136316053) (lf 117110136316053)) (node (lf 3154436111) (lf 7084387488397454164012) (lf 3154436111) (lf 3154436111)) (node (lf 51132995624981) (lf 129754184122416) (lf 51132995624981) (lf 51132995624981)) (lf 16712114357)) (node (node (lf 51131384602653) (lf 1144050654123114616) (lf 51131384602653) (lf 51131384602653)) (node (lf 134702859460773) (lf 9150666047623862812768) (lf 134702859460773) (lf 134702859460773)) (lf 123709890978005) (lf 9445872510601273245884)) (node (node (lf 53330676293657) (lf 1008911879311720512) (lf 53330676293657) (lf 53330676293657)) (node (lf 35738221977645) (lf 90169080578062) (lf 35738221977645) (lf 35738221977645)) (lf 16443613413) (lf 3547567)))) (node (node (node (node (lf 286727) (lf 3162395) (lf 286727) (lf 286727)) (node (lf 123708011454617) (lf 6641539518842936737816) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115557138605) (lf 14899282014) (lf 106115557138605) (lf 106115557138605)) (lf 843817)) (node (node (lf 43432789794823) (lf 3195229) (lf 43432789794823) (lf 43432789794823)) (node (lf 1342130966965370924) (lf 8855301932278463594524) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 811075) (lf 140747421515796) (lf 811075) (lf 811075)) (lf 62129856946225)) (node (node (lf 1677910037) (lf 810733704162213916) (lf 1677910037) (lf 1677910037)) (node (lf 62125695688745) (lf 8855247898978539700270) (lf 62125695688745) (lf 62125695688745)) (node (lf 5839167513) (lf 140752387571806) (lf 5839167513) (lf 5839167513)) (lf 140754200477880)) (node (node (lf 121508719763613) (lf 1035913685866692636) (lf 121508719763613) (lf 121508719763613)) (node (lf 2023575) (lf 12013633548) (lf 2023575) (lf 2023575)) (lf 140202833862871) (lf 70927023841401))) (node (node (node (lf 729663413244969092) (lf 3260709) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 1017911383462019235) (lf 9297933715856727310360) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 4362592287) (lf 87970325725196) (lf 4362592287) (lf 4362592287)) (lf 893035)) (node (node (lf 1204243) (lf 3309933) (lf 1204243) (lf 1204243)) (node (lf 59926672416805) (lf 8855211861385427648542) (lf 59926672416805) (lf 59926672416805)) (node (lf 876611) (lf 140747824168986) (lf 876611) (lf 876611)) (lf 140753663525040)) (node (node (lf 32437673631771) (lf 1080956278874701864) (lf 32437673631771) (lf 32437673631771)) (node (lf 132504104607917) (lf 9298023803242437673012) (lf 132504104607917) (lf 132504104607917)) (lf 1794139) (lf 70926889492573)) (node (node (lf 34636831121423) (lf 1080956279210246184) (lf 34636831121423) (lf 34636831121423)) (node (lf 12416524441) (lf 12013830180) (lf 12416524441) (lf 12416524441)) (lf 8657838175) (lf 70926621089889))) (node (node (node (lf 1543626759) (lf 3326257) (lf 1543626759) (lf 1543626759)) (node (lf 125906229469349) (lf 7084261378811794538524) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114325151) (lf 130851279847436) (lf 17114325151) (lf 17114325151)) (lf 13429788193594314358828)) (node (node (lf 83418980732527781374738436) (lf 3219847) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 130303739076749) (lf 9298167911833444024360) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040714439) (lf 103365099356196) (lf 16040714439) (lf 16040714439)) (lf 1728691)) (node (node (lf 51129505521691) (lf 1144019867797536832) (lf 51129505521691) (lf 51129505521691)) (node (lf 1482805) (lf 9371954901322555981888) (lf 1482805) (lf 1482805)) (lf 16846119067) (lf 141304224653533)) (node (node (lf 999903581619609754) (lf 1026916382216585262) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1126004372998078618) (lf 14898937907) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 106993846205060452603936802) (lf 9482770506747171700960))) (node (node (node (lf 756688309946753158) (lf 3350935) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 2751782949) (lf 9297933718055750565916) (lf 2751782949) (lf 2751782949)) (node (lf 141300197744817) (lf 6936669407425293664276) (lf 141300197744817) (lf 141300197744817)) (lf 132507192090855)) (node (node (lf 7822230220957885309074) (lf 98965711314996) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 7449468943) (lf 8855301941074556616748) (lf 7449468943) (lf 7449468943)) (node (lf 121510330785941) (lf 120958896275516) (lf 121510330785941) (lf 121510330785941)) (lf 16443547861)) (node (node (lf 51131384569869) (lf 774702708455473176) (lf 51131384569869) (lf 51131384569869)) (node (lf 9002839869819446395028) (lf 9372063005305799114848) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 139103322218653) (lf 115457138711704186634747966)) (node (node (lf 10625756967207516209176) (lf 1080981567977685078) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 68723839311917) (lf 9933226004) (lf 68723839311917) (lf 68723839311917)) (lf 1892455) (lf 3244301)))) (node (node (node (node (lf 548899) (lf 3293467) (lf 548899) (lf 548899)) (node (lf 8265006124671624773784) (lf 7895918115857467949080) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 139101174472861) (lf 9395355660) (lf 139101174472861) (lf 139101174472861)) (lf 991333)) (node (node (lf 1216014783430647814) (lf 3342685) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 3288703013) (lf 8412724189696705167388) (lf 3288703013) (lf 3288703013)) (node (lf 15302557828) (lf 90170288537626) (lf 15302557828) (lf 15302557828)) (lf 8657969261)) (node (node (lf 84122774184073) (lf 1080949679992627228) (lf 84122774184073) (lf 84122774184073)) (node (lf 11215908654132681343016) (lf 8855401021365870575662) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 712729) (lf 17114833147)) (node (node (lf 121508719730829) (lf 1144000076923781148) (lf 121508719730829) (lf 121508719730829)) (node (lf 3825639449) (lf 974862) (lf 3825639449) (lf 3825639449)) (lf 140202833862815) (lf 70927023808625))) (node (node (node (lf 2483200005) (lf 3195179) (lf 2483200005) (lf 2483200005)) (node (lf 88255274414894044227608610) (lf 7084360455804573614104) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8523341883) (lf 90169349013516) (lf 8523341883) (lf 8523341883)) (lf 16040960235)) (node (node (lf 5570256915) (lf 3285391) (lf 5570256915) (lf 5570256915)) (node (lf 33538124849165) (lf 9298167906335885885470) (lf 33538124849165) (lf 33538124849165)) (node (lf 1925327) (lf 8117414157129253093408) (lf 1925327) (lf 1925327)) (lf 2007267)) (node (node (lf 10404369013426501156891) (lf 837765197531136046) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 132503030800529) (lf 9298276004821570879540) (lf 132503030800529) (lf 132503030800529)) (lf 6241869851) (lf 68727329366077)) (node (node (lf 52228882915343) (lf 810742500590780460) (lf 52228882915343) (lf 52228882915343)) (node (lf 1531963) (lf 11812134960) (lf 1531963) (lf 1531963)) (lf 6510321697) (lf 141304359002361))) (node (node (node (lf 13355786375) (lf 3506485) (lf 13355786375) (lf 13355786375)) (node (lf 8412526040113757855906) (lf 8264898035527627112476) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 35738222010401) (lf 10334978062) (lf 35738222010401) (lf 35738222010401)) (lf 132507057823917)) (node (node (lf 86321931657363) (lf 3539325) (lf 86321931657363) (lf 86321931657363)) (node (lf 1062946280693858444) (lf 8855473075661373751336) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14430150867) (lf 129753378816036) (lf 14430150867) (lf 14430150867)) (lf 8121131061)) (node (node (lf 33537051025421) (lf 1080987063388209219) (lf 33537051025421) (lf 33537051025421)) (node (lf 64325524299813) (lf 9298276011418640646208) (lf 64325524299813) (lf 64325524299813)) (lf 68725718605853) (lf 139104664527037)) (node (node (lf 18144022470681) (lf 1008905282241953844) (lf 18144022470681) (lf 18144022470681)) (node (lf 35738222026781) (lf 15839158380) (lf 35738222026781) (lf 35738222026781)) (lf 15504007331) (lf 9482770504547611443392))) (node (node (node (lf 1155085) (lf 3547567) (lf 1155085) (lf 1155085)) (node (lf 97318121824393) (lf 7822203199355556839452) (lf 97318121824393) (lf 97318121824393)) (node (lf 141300197728433) (lf 87970862596116) (lf 141300197728433) (lf 141300197728433)) (lf 132507192058031)) (node (node (lf 1237015) (lf 117657408987222) (lf 1237015) (lf 1237015)) (node (lf 131404458762415) (lf 8855392013067104190508) (lf 131404458762415) (lf 131404458762415)) (node (lf 134705007206549) (lf 140750105870396) (lf 134705007206549) (lf 134705007206549)) (lf 1040503)) (node (node (lf 121506840682651) (lf 1080947483117223960) (lf 121506840682651) (lf 121506840682651)) (node (lf 1564857) (lf 9150666049822886068324) (lf 1564857) (lf 1564857)) (lf 1135030266232520860) (lf 141304358985951)) (node (node (lf 123705863954589) (lf 1135030261064368224) (lf 123705863954589) (lf 123705863954589)) (node (lf 68723570810909) (lf 846764700003172384) (lf 68723570810909) (lf 68723570810909)) (lf 1108016365720846502) (lf 3162383)))) (node (node (node (node (lf 1204357) (lf 3178785) (lf 1204357) (lf 1204357)) (node (lf 1335331) (lf 9297870665461944008728) (lf 1335331) (lf 1335331)) (node (lf 7084401006900703232156) (lf 8117234002149041668108) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 8121098281)) (node (node (lf 97316510998665) (lf 3342687) (lf 97316510998665) (lf 97316510998665)) (node (lf 4094009381) (lf 9150611967044938924060) (lf 4094009381) (lf 4094009381)) (node (lf 117661570228358) (lf 103364428267546) (lf 117661570228358) (lf 117661570228358)) (lf 141303419363565)) (node (node (lf 101715094446217) (lf 864777999202385950) (lf 101715094446217) (lf 101715094446217)) (node (lf 97318524526737) (lf 9150666020136072118318) (lf 97318524526737) (lf 97318524526737)) (lf 6510256153) (lf 17114816747)) (node (node (lf 8117414155484147122316) (lf 774711504548495400) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8120705081) (lf 16577101844) (lf 8120705081) (lf 8120705081)) (lf 9371954918371161194654) (lf 70927023743041))) (node (node (node (lf 1122437) (lf 3326251) (lf 1122437) (lf 1122437)) (node (lf 95119098552483) (lf 8265105198911463276568) (lf 95119098552483) (lf 95119098552483)) (node (lf 12953575599) (lf 8707655913298387664908) (lf 12953575599) (lf 12953575599)) (lf 16846282987)) (node (node (lf 14161207443) (lf 3359091) (lf 14161207443) (lf 14161207443)) (node (lf 103915728511141) (lf 6641611585233067819048) (lf 103915728511141) (lf 103915728511141)) (node (lf 1925259) (lf 122056528871456) (lf 1925259) (lf 1925259)) (lf 2023651)) (node (node (lf 8043492070650799079562) (lf 1008905281906409524) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8855301943827497287824) (lf 9298023806540972556346) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 14967087323) (lf 141304224768237)) (node (node (lf 88521357615255) (lf 1026915282704957484) (lf 88521357615255) (lf 88521357615255)) (node (lf 94905178124558541550665754) (lf 12617441340) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 123710025212065) (lf 141304358772929))) (node (node (node (lf 84122371432583) (lf 3424567) (lf 84122371432583) (lf 84122371432583)) (node (lf 8412526040113757855876) (lf 9150341751067296202780) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 35737953509409) (lf 999895880608120846) (lf 35737953509409) (lf 35737953509409)) (lf 1080994218402152620)) (node (node (lf 86321931657349) (lf 3441023) (lf 86321931657349) (lf 86321931657349)) (node (lf 1433647) (lf 9150368781461153497132) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 8707709976285125509168) (lf 14430134419) (lf 14430134419)) (lf 7852433461)) (node (node (lf 33537319477269) (lf 1144037459983581280) (lf 33537319477269) (lf 33537319477269)) (node (lf 103916265447589) (lf 9150666041026793046100) (lf 103916265447589) (lf 103916265447589)) (lf 12839366271999406669852) (lf 9445872513900345131196)) (node (node (lf 53328528793625) (lf 1080966174814896186) (lf 53328528793625) (lf 53328528793625)) (node (lf 68723570860085) (lf 16577839214) (lf 68723570860085) (lf 68723570860085)) (lf 59930162520101) (lf 3293443))) (node (node (node (lf 1206988891270258692) (lf 3260747) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 101716705222793) (lf 7084360458003596869660) (lf 101716705222793) (lf 101716705222793)) (node (lf 141300197695649) (lf 103364025614356) (lf 141300197695649) (lf 141300197695649)) (lf 9372026984762366017710)) (node (node (lf 14429659287) (lf 138548129915004) (lf 14429659287) (lf 14429659287)) (node (lf 130854635831471) (lf 9150593961442522431532) (lf 130854635831471) (lf 130854635831471)) (node (lf 122609976631495) (lf 15973531758) (lf 122609976631495) (lf 122609976631495)) (lf 2023639)) (node (node (lf 103914386186381) (lf 783712106733486108) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564851) (lf 9372063014101892137072) (lf 1564851) (lf 1564851)) (lf 69825498701911) (lf 140204578824415)) (node (node (lf 88521223381137) (lf 1144046256412147824) (lf 88521223381137) (lf 88521223381137)) (node (lf 95509714816837451367415836) (lf 1062939681140604964) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 8121016421) (lf 3326223))))) (node (node (node (node (node (lf 286725) (lf 3293461) (lf 286725) (lf 286725)) (node (lf 123708011454621) (lf 6641530511643681980440) (lf 123708011454621) (lf 123708011454621)) (node (lf 103916399599773) (lf 1071960074534895676) (lf 103916399599773) (lf 103916399599773)) (lf 7584145449)) (node (node (lf 774704907479523466) (lf 3227987) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 3959808045) (lf 8264979100320919928860) (lf 3959808045) (lf 3959808045)) (node (lf 9445602264933327044768) (lf 122055723565076) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 1974385)) (node (node (lf 14429642887) (lf 711654507528044572) (lf 14429642887) (lf 14429642887)) (node (lf 35737416622125) (lf 9298276000423524368428) (lf 35737416622125) (lf 35737416622125)) (node (lf 1108007568553853078) (lf 140752253354076) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 1153058410315284664)) (node (node (lf 121506840682645) (lf 963856091828633628) (lf 121506840682645) (lf 121506840682645)) (node (lf 2023615) (lf 1466504) (lf 2023615) (lf 2023615)) (lf 123710025195735) (lf 9445881518900173848766))) (node (node (node (lf 1204363) (lf 3178789) (lf 1204363) (lf 1204363)) (node (lf 11208532131) (lf 7822194189957278826520) (lf 11208532131) (lf 11208532131)) (node (lf 1564735) (lf 8117261023746805940236) (lf 1564735) (lf 1564735)) (lf 7449976939)) (node (node (lf 96767761850508) (lf 3195245) (lf 96767761850508) (lf 96767761850508)) (node (lf 7315234829) (lf 9372062967922403770396) (lf 7315234829) (lf 7315234829)) (node (lf 745551) (lf 122056126218266) (lf 745551) (lf 745551)) (lf 132507124990128)) (node (node (lf 828750302635278472) (lf 1144001176099864606) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 97318390276241) (lf 9297996781644673400884) (lf 97318390276241) (lf 97318390276241)) (lf 794649) (lf 9372081034554964132026)) (node (node (lf 34636831121435) (lf 1008898685172187176) (lf 34636831121435) (lf 34636831121435)) (node (lf 12953526441) (lf 16577200160) (lf 12953526441) (lf 12953526441)) (lf 6510338141) (lf 70926889525345))) (node (node (node (lf 1220741) (lf 3244337) (lf 1220741) (lf 1220741)) (node (lf 99517413531813) (lf 9150666008041444212760) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325179) (lf 120955675049996) (lf 17114325179) (lf 17114325179)) (lf 13429734148749317144620)) (node (node (lf 46731190542357) (lf 3252619) (lf 46731190542357) (lf 46731190542357)) (node (lf 130304007577741) (lf 9150368779262130241576) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449731087) (lf 96768029491236) (lf 7449731087) (lf 7449731087)) (lf 2056371)) (node (node (lf 18143888236565) (lf 1080969471201927232) (lf 18143888236565) (lf 18143888236565)) (node (lf 1532083) (lf 8855446067257749012544) (lf 1532083) (lf 1532083)) (lf 16846151899) (lf 139105067049149)) (node (node (lf 122608365592731) (lf 864786795630952494) (lf 122608365592731) (lf 122608365592731)) (node (lf 1126004373065261234) (lf 2023622) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 140752589668512) (lf 141303956250849))) (node (node (node (lf 684626317392527492) (lf 3522875) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 15503515811) (lf 7084324429206577840156) (lf 15503515811) (lf 15503515811)) (node (lf 96718788228421268019740704) (lf 15838576654) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 69826572574767)) (node (node (lf 117110136348821) (lf 92368641548328) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449468967) (lf 8855274919476792344620) (lf 7449468967) (lf 7449468967)) (node (lf 7852499029) (lf 130853695766576) (lf 7852499029) (lf 7852499029)) (lf 16980549861)) (node (node (lf 33537050976269) (lf 1144052853146370172) (lf 33537050976269) (lf 33537050976269)) (node (lf 6936804533563976614036) (lf 9298240000213807661152) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 123709890977949) (lf 2089087)) (node (node (lf 10625612834976808796184) (lf 1080969473349779520) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 35738221977629) (lf 96766150443022) (lf 35738221977629) (lf 35738221977629)) (lf 15906676901) (lf 3383707)))) (node (node (node (node (lf 548871) (lf 3195163) (lf 548871) (lf 548871)) (node (lf 123708011454609) (lf 6862900447727854010392) (lf 123708011454609) (lf 123708011454609)) (node (lf 139101174472885) (lf 15838806124) (lf 139101174472885) (lf 139101174472885)) (lf 8121098341)) (node (node (lf 43433863667727) (lf 3244381) (lf 43433863667727) (lf 43433863667727)) (node (lf 1342130966965354530) (lf 9298023790048298139676) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1867988) (lf 6936696432321592819738) (lf 1867988) (lf 1867988)) (lf 8657969263)) (node (node (lf 31338296188949) (lf 864776894858919964) (lf 31338296188949) (lf 31338296188949)) (node (lf 62125695672361) (lf 8855274920576303972398) (lf 62125695672361) (lf 62125695672361)) (node (lf 794711) (lf 130857722298476) (lf 794711) (lf 794711)) (lf 8523849851)) (node (node (lf 103914386137229) (lf 1080949682140479516) (lf 103914386137229) (lf 103914386137229)) (node (lf 9076653869361316282518) (lf 16577036300) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 123710025162911) (lf 70927023841393))) (node (node (node (lf 1089541) (lf 3309861) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 6641611576436974796824) (lf 1351717) (lf 1351717)) (node (lf 8523358271) (lf 8117288045344570212364) (lf 8523358271) (lf 8523358271)) (lf 909419)) (node (node (lf 1543675923) (lf 3342701) (lf 1543675923) (lf 1543675923)) (node (lf 33538393350157) (lf 8855301933377975222302) (lf 33538393350157) (lf 33538393350157)) (node (lf 876635) (lf 90170691190816) (lf 876635) (lf 876635)) (lf 111830139851395718072385586)) (node (node (lf 50031738740763) (lf 783720902490964012) (lf 50031738740763) (lf 50031738740763)) (node (lf 132503030833297) (lf 8855446060660679245876) (lf 132503030833297) (lf 132503030833297)) (lf 6376104027) (lf 70926889492541)) (node (node (lf 52229017165839) (lf 1116985076229275688) (lf 52229017165839) (lf 52229017165839)) (node (lf 16711622825) (lf 16577232932) (lf 16711622825) (lf 16711622825)) (lf 6510338081) (lf 70926621089857))) (node (node (node (lf 2617368583) (lf 3375413) (lf 2617368583) (lf 2617368583)) (node (lf 125905424130181) (lf 8264852999531353325596) (lf 125905424130181) (lf 125905424130181)) (node (lf 9371810785588751483038) (lf 140746884644876) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 139104127639781)) (node (node (lf 83418980840616371656237074) (lf 3375485) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 130304812884109) (lf 8486529186987256873000) (lf 130304812884109) (lf 130304812884109)) (node (lf 16040845519) (lf 13288898596) (lf 16040845519) (lf 16040845519)) (lf 9224480056518695862450)) (node (node (lf 15944730714125) (lf 1008922874092453972) (lf 15944730714125) (lf 15944730714125)) (node (lf 33538930286629) (lf 9150666030031676768320) (lf 33538930286629) (lf 33538930286629)) (lf 9224371956933029675162) (lf 141304224653501)) (node (node (lf 999903581619609750) (lf 1035923581471342638) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1548349) (lf 14899634270) (lf 1548349) (lf 1548349)) (lf 15504023779) (lf 9482770506747171700928))) (node (node (node (lf 756688309946753156) (lf 3375425) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 3288670245) (lf 6641611578635998052380) (lf 3288670245) (lf 3288670245)) (node (lf 141300197744801) (lf 84672327663636) (lf 141300197744801) (lf 141300197744801)) (lf 140203907735787)) (node (node (lf 7822230218758660702340) (lf 102264246198330) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 61026049777679) (lf 9150449846254446313516) (lf 61026049777679) (lf 61026049777679)) (node (lf 14295916693) (lf 122058407919676) (lf 14295916693) (lf 14295916693)) (lf 16443547829)) (node (node (lf 88521223397525) (lf 783709907710230552) (lf 88521223397525) (lf 88521223397525)) (node (lf 9002857884217955877012) (lf 9372081019704308629600) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 139103053717661) (lf 115457138711704186634616894)) (node (node (lf 88521357631641) (lf 1026943870007279712) (lf 88521357631641) (lf 88521357631641)) (node (lf 68723839311901) (lf 1071938084302340116) (lf 68723839311901) (lf 68723839311901)) (lf 131407143526599) (lf 3260685)))) (node (node (node (node (lf 9518817198302440767492) (lf 3326235) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8265006124671624773776) (lf 8264852997332330070040) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 103915996946589) (lf 5903624713299868942348) (lf 103915996946589) (lf 103915996946589)) (lf 8120999977)) (node (node (lf 1216014783430770703) (lf 3162463) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 4094042157) (lf 8855446047466539712540) (lf 4094042157) (lf 4094042157)) (node (lf 15302557828) (lf 96767358402586) (lf 15302557828) (lf 15302557828)) (lf 7584194609)) (node (node (lf 88520954929289) (lf 1116978478823964700) (lf 88520954929289) (lf 88520954929289)) (node (lf 11216124826914795126824) (lf 8855446057362144362542) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 8120885273) (lf 16980599019)) (node (node (lf 6936696433977169445004) (lf 774706006990356510) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8120639541) (lf 2023438) (lf 8120639541) (lf 8120639541)) (lf 140202699579551) (lf 70927023808609))) (node (node (node (lf 9463472261) (lf 3244331) (lf 9463472261) (lf 9463472261)) (node (lf 88255274378863047984037892) (lf 7084387477402337886232) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523341871) (lf 8707601870102859120652) (lf 8523341871) (lf 8523341871)) (lf 15906726115)) (node (node (lf 10403094675) (lf 3309935) (lf 10403094675) (lf 10403094675)) (node (lf 59927477723173) (lf 6420241649148895789096) (lf 59927477723173) (lf 59927477723173)) (node (lf 1695883) (lf 13288865824) (lf 1695883) (lf 1695883)) (lf 2007251)) (node (node (lf 10404369013426366930962) (lf 1080959577409585198) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 7084346957107568115856) (lf 7896071256936496496698) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 6376087579) (lf 68726792364093)) (node (node (lf 52231030431759) (lf 864785696119324716) (lf 52231030431759) (lf 52231030431759)) (node (lf 4094124059) (lf 16577331248) (lf 4094124059) (lf 4094124059)) (lf 70925010313249) (lf 141304359002353))) (node (node (node (lf 13355901063) (lf 3522869) (lf 13355901063) (lf 13355901063)) (node (lf 8412490009117514285188) (lf 8412471988117571960860) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35738221944865) (lf 10737680398) (lf 35738221944865) (lf 35738221944865)) (lf 139104396091565)) (node (node (lf 117108257235091) (lf 3359103) (lf 117108257235091) (lf 117108257235091)) (node (lf 1062952877965025420) (lf 9150620980841263448104) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14698586323) (lf 130852890460196) (lf 14698586323) (lf 14698586323)) (lf 8389566565)) (node (node (lf 51129237069837) (lf 1117015862219309152) (lf 51129237069837) (lf 51129237069837)) (node (lf 93089501971846011145191444) (lf 9372062987713613070400) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 68725987057749) (lf 139104664395965)) (node (node (lf 35736342749213) (lf 1080962876280012852) (lf 35736342749213) (lf 35736342749213)) (node (lf 68723839311931) (lf 15838666860) (lf 68723839311931) (lf 68723839311931)) (lf 1053968771944571042) (lf 9482761497348356702400))) (node (node (node (lf 147336437276676) (lf 3162443) (lf 147336437276676) (lf 147336437276676)) (node (lf 101716705222821) (lf 8264925057125391384604) (lf 101716705222821) (lf 101716705222821)) (node (lf 141300197728417) (lf 8117288049742616723476) (lf 141300197728417) (lf 141300197728417)) (lf 140203907735759)) (node (node (lf 10268893331) (lf 123154967126112) (lf 10268893331) (lf 10268893331)) (node (lf 104465417232550) (lf 9150539918246993887276) (lf 104465417232550) (lf 104465417232550)) (node (lf 16443416725) (lf 14765572188) (lf 16443416725) (lf 16443416725)) (lf 2040055)) (node (node (lf 86322065875085) (lf 711654512695427100) (lf 86322065875085) (lf 86322065875085)) (node (lf 1515687) (lf 9298240002412830916708) (lf 1515687) (lf 1515687)) (lf 1135028616763703452) (lf 141304358887647)) (node (node (lf 88521357598865) (lf 1144037460319125600) (lf 88521357598865) (lf 88521357598865)) (node (lf 68723570745373) (lf 10738532384) (lf 68723570745373) (lf 68723570745373)) (lf 1108012517094375590) (lf 3211535)))) (node (node (node (node (lf 1335429) (lf 3211553) (lf 1335429) (lf 1335429)) (node (lf 303139) (lf 6420241640352802766872) (lf 303139) (lf 303139)) (node (lf 9298023808194401697948) (lf 5903651734897633214476) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 925737)) (node (node (lf 97317584773261) (lf 3514795) (lf 97317584773261) (lf 97317584773261)) (node (lf 3020201997) (lf 9150620974244193681436) (lf 3020201997) (lf 3020201997)) (node (lf 126457663250566) (lf 8117414153830718210074) (lf 126457663250566) (lf 126457663250566)) (lf 132507192107185)) (node (node (lf 101715631349897) (lf 1008893187278503966) (lf 101715631349897) (lf 101715631349897)) (node (lf 106114751783081) (lf 9298239972726016966702) (lf 106114751783081) (lf 106114751783081)) (lf 991317) (lf 17114816731)) (node (node (lf 8117414157133615890572) (lf 783718703803252776) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12953526453) (lf 806232304564568090) (lf 12953526453) (lf 12953526453)) (lf 9371954918371161129118) (lf 70927023611969))) (node (node (node (lf 10000375941) (lf 3440943) (lf 10000375941) (lf 10000375941)) (node (lf 99517145063587) (lf 8855401009271242670104) (lf 99517145063587) (lf 99517145063587)) (node (lf 12953575583) (lf 891816089708101644) (lf 12953575583) (lf 12953575583)) (lf 1941613)) (node (node (lf 14161240211) (lf 3391859) (lf 14161240211) (lf 14161240211)) (node (lf 97318390243469) (lf 6862972514117985091624) (lf 97318390243469) (lf 97318390243469)) (node (lf 128657491869834) (lf 129753110380576) (lf 128657491869834) (lf 128657491869834)) (lf 2023635)) (node (node (lf 8043618172539944263818) (lf 864793392365174842) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8855301943827363070096) (lf 8855446063959214129210) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 14832853203) (lf 141304224768221)) (node (node (lf 105014166282395) (lf 1080958478233501740) (lf 105014166282395) (lf 105014166282395)) (node (lf 105016045559963) (lf 16577429564) (lf 105016045559963) (lf 105016045559963)) (lf 141302345490593) (lf 141304224751857))) (node (node (node (lf 92919001325703) (lf 3506487) (lf 92919001325703) (lf 92919001325703)) (node (lf 6912548903) (lf 9297915703657241051164) (lf 6912548903) (lf 6912548903)) (node (lf 70922862534705) (lf 12616957966) (lf 70922862534705) (lf 70922862534705)) (lf 1135039063399415980)) (node (node (lf 99516339658901) (lf 85771235647516) (lf 99516339658901) (lf 99516339658901)) (node (lf 3288719375) (lf 6862999537914772619308) (lf 3288719375) (lf 3288719375)) (node (lf 981902380739747986) (lf 13288996912) (lf 981902380739747986) (lf 981902380739747986)) (lf 16980582645)) (node (node (lf 51129505521685) (lf 1117024658312331376) (lf 51129505521685) (lf 51129505521685)) (node (lf 103916265447573) (lf 9150593984532266614870) (lf 103916265447573) (lf 103916265447573)) (lf 12839492374438441861148) (lf 9445872513900345000124)) (node (node (lf 53330676293663) (lf 1135009370343440442) (lf 53330676293663) (lf 53330676293663)) (node (lf 33539064438813) (lf 17181335680) (lf 33539064438813) (lf 33539064438813)) (lf 7315693605) (lf 3318163))) (node (node (node (lf 95118293082253) (lf 3293515) (lf 95118293082253) (lf 95118293082253)) (node (lf 828759099802173604) (lf 8264952078723155656732) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 141300197630113) (lf 8117414150532183326740) (lf 141300197630113) (lf 141300197630113)) (lf 8855513644349823500462)) (node (node (lf 10671546515) (lf 138548129792067) (lf 10671546515) (lf 10671546515)) (node (lf 1071961176731410598) (lf 9371954890327439704108) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 122609976533143) (lf 17181491328) (lf 122609976533143) (lf 122609976533143)) (lf 991349)) (node (node (lf 121506572230797) (lf 810733704497758236) (lf 121506572230797) (lf 121506572230797)) (node (lf 1466535) (lf 9372081028500401651824) (lf 1466535) (lf 1466535)) (lf 53332690001951) (lf 140203773386943)) (node (node (lf 106113677893785) (lf 1135043455203901560) (lf 106113677893785) (lf 106113677893785)) (node (lf 95509714830349899516968988) (lf 1071946880395362340) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 843877) (lf 3178773))))) (node (node (node (node (node (lf 548869) (lf 3326229) (lf 548869) (lf 548869)) (node (lf 106113677861009) (lf 7084252369413516525592) (lf 106113677861009) (lf 106113677861009)) (node (lf 139100906021037) (lf 1622152) (lf 139100906021037) (lf 139100906021037)) (lf 991335)) (node (node (lf 774704907278172292) (lf 3277139) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1342104577880981538) (lf 9297996768450533867548) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 9445602263833815416992) (lf 129752305074196) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 7584211053)) (node (node (lf 1253401) (lf 774704907143184412) (lf 1253401) (lf 1253401)) (node (lf 62125695688749) (lf 9372062976718496792620) (lf 62125695688749) (lf 62125695688749)) (node (lf 6510272597) (lf 129757271130206) (lf 6510272597) (lf 6510272597)) (lf 1153058410315284664)) (node (node (lf 103914654638221) (lf 1008892088102420508) (lf 103914654638221) (lf 103914654638221)) (node (lf 1368215) (lf 1114231) (lf 1368215) (lf 1368215)) (lf 140202833862875) (lf 9408965512754617893054))) (node (node (node (lf 1335435) (lf 3195173) (lf 1335435) (lf 1335435)) (node (lf 15235063971) (lf 8855211858086892765208) (lf 15235063971) (lf 15235063971)) (node (lf 4362592315) (lf 8781343810401557757964) (lf 4362592315) (lf 4362592315)) (lf 7315742819)) (node (node (lf 96767761850504) (lf 3244397) (lf 96767761850504) (lf 96767761850504)) (node (lf 33538393350181) (lf 6862963501421172195358) (lf 33538393350181) (lf 33538393350181)) (node (lf 876623) (lf 129752707727386) (lf 876623) (lf 876623)) (lf 1153054011731837104)) (node (node (lf 828750302635262088) (lf 774711504212951080) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 132503030833321) (lf 8265006135112823734324) (lf 132503030833321) (lf 132503030833321)) (lf 8120967193) (lf 2072701)) (node (node (lf 52229017165851) (lf 1026913083681701928) (lf 52229017165851) (lf 52229017165851)) (node (lf 12953526425) (lf 990890335050367008) (lf 12953526425) (lf 12953526425)) (lf 70925010329693) (lf 70926889525313))) (node (node (node (lf 1351813) (lf 3260721) (lf 1351813) (lf 1351813)) (node (lf 95119098552453) (lf 9298239960631389061144) (lf 95119098552453) (lf 95119098552453)) (node (lf 12819226783) (lf 122055186694156) (lf 12819226783) (lf 12819226783)) (lf 13429788193594314407980)) (node (node (lf 46732801187861) (lf 3449251) (lf 46732801187861) (lf 46732801187861)) (node (lf 103915460010125) (lf 8264952085320225423400) (lf 103915460010125) (lf 103915460010125)) (node (lf 1504262754990153742) (lf 8707655926492527198244) (lf 1504262754990153742) (lf 1504262754990153742)) (lf 1859795)) (node (node (lf 18143888236557) (lf 1116998270033264704) (lf 18143888236557) (lf 18143888236557)) (node (lf 1466531) (lf 9150593972437638709312) (lf 1466531) (lf 1466531)) (lf 14967070875) (lf 141304224719085)) (node (node (lf 855771900802187414) (lf 963865987433283630) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 9224227824150620029082) (lf 14765416540) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 140752589652128) (lf 141303956119745))) (node (node (node (lf 756683911430455428) (lf 3277117) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 15503581351) (lf 8264916049926136627228) (lf 15503581351) (lf 15503581351)) (node (lf 106115691421857) (lf 15972810766) (lf 106115691421857) (lf 106115691421857)) (lf 110620845065368920025317422)) (node (node (lf 6641530511650192507012) (lf 94567664803884) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4228243471) (lf 9297996777246626889772) (lf 4228243471) (lf 4228243471)) (node (lf 6241820693) (lf 140749300564016) (lf 6241820693) (lf 6241820693)) (lf 16980549845)) (node (node (lf 51129237020685) (lf 702645114417414168) (lf 51129237020685) (lf 51129237020685)) (node (lf 9002857885867424759972) (lf 9372026976508780085344) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 139103322218709) (lf 70927023726687)) (node (node (lf 10625756950164884652056) (lf 1116998270368809024) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 68723839311925) (lf 1114126) (lf 68723839311925) (lf 68723839311925)) (lf 16443547813) (lf 3178765)))) (node (node (node (node (lf 286739) (lf 3244315) (lf 286739) (lf 286739)) (node (lf 7084274890716363292816) (lf 7084261376612771282968) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 106115557073053) (lf 15973023854) (lf 106115557073053) (lf 106115557073053)) (lf 925797)) (node (node (lf 1215997190170861574) (lf 3277149) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1342130966965370914) (lf 8855392004271011168284) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1736836) (lf 87971265249306) (lf 1736836) (lf 1736836)) (lf 7584210993)) (node (node (lf 2214797333) (lf 1008892084880957468) (lf 2214797333) (lf 2214797333)) (node (lf 62126769446957) (lf 8855301942174068244526) (lf 62126769446957) (lf 62126769446957)) (node (lf 6510272537) (lf 140753327095916) (lf 6510272537) (lf 6510272537)) (lf 8389615675)) (node (node (lf 121506572181645) (lf 1116978479159509020) (lf 121506572181645) (lf 121506572181645)) (node (lf 1515577) (lf 417806) (lf 1515577) (lf 1515577)) (lf 140202833862863) (lf 70927023841377))) (node (node (node (lf 1409392645) (lf 3326245) (lf 1409392645) (lf 1409392645)) (node (lf 55528894308389) (lf 7084333434206809341976) (lf 55528894308389) (lf 55528894308389)) (node (lf 4228341807) (lf 6493992581253686394892) (lf 4228341807) (lf 4228341807)) (lf 876643)) (node (node (lf 1812111379) (lf 3162479) (lf 1812111379) (lf 1812111379)) (node (lf 59927477755949) (lf 8855446048566051340318) (lf 59927477755949) (lf 59927477755949)) (node (lf 1486246157188972610) (lf 96767761055776) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 2023669)) (node (node (lf 10404224882845128286226) (lf 837764098019508268) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 106114751733905) (lf 9150666023434607001652) (lf 106114751733905) (lf 106114751733905)) (lf 6241869907) (lf 70926889361469)) (node (node (lf 17044242358287) (lf 1134999474738790440) (lf 17044242358287) (lf 17044242358287)) (node (lf 16711622809) (lf 11811577904) (lf 16711622809) (lf 16711622809)) (lf 70925010329633) (lf 70926620958785))) (node (node (node (lf 10134560903) (lf 3391797) (lf 10134560903) (lf 10134560903)) (node (lf 125906229502117) (lf 8855148809891132719132) (lf 125906229502117) (lf 125906229502117)) (node (lf 1581121) (lf 9932275726) (lf 1581121) (lf 1581121)) (lf 139104127639725)) (node (node (lf 83418980840616371454885892) (lf 3416479) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 846773498580074636) (lf 8855464068462118993960) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 130856783569094) (lf 120957285662756) (lf 130856783569094) (lf 130856783569094)) (lf 8389599349)) (node (node (lf 33537051025429) (lf 1117009265149542484) (lf 33537051025429) (lf 33537051025429)) (node (lf 31339638464533) (lf 9298239982621621616704) (lf 31339638464533) (lf 31339638464533)) (lf 1810525) (lf 141304224522429)) (node (node (lf 999903581552459926) (lf 1080959577745129518) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 35738222026805) (lf 14899142750) (lf 35738222026805) (lf 35738222026805)) (lf 15772459235) (lf 9482770506747171569856))) (node (node (node (lf 1155211) (lf 3408193) (lf 1155211) (lf 1155211)) (node (lf 3825541157) (lf 6862972507520915324956) (lf 3825541157) (lf 3825541157)) (node (lf 106115557171361) (lf 8781343814799604269076) (lf 106115557171361) (lf 106115557171361)) (lf 132507192090799)) (node (node (lf 7822230220957683957892) (lf 105562781081664) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 91277957943850287122137102) (lf 9298023798844391161900) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16443482325) (lf 129754989428796) (lf 16443482325) (lf 16443482325)) (lf 16443416757)) (node (node (lf 88521223397517) (lf 864774701003046936) (lf 88521223397517) (lf 88521223397517)) (node (lf 93696104730989123072213014) (lf 8855473108646722584676) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 1135030266232520916) (lf 115457138711701987074490430)) (node (node (lf 88521357631633) (lf 1080987065535823968) (lf 88521357631633) (lf 88521357631633)) (node (lf 33538661785629) (lf 846761401468289050) (lf 33538661785629) (lf 33538661785629)) (lf 131407143297191) (lf 3293453)))) (node (node (node (node (lf 1106053) (lf 3440927) (lf 1106053) (lf 1106053)) (node (lf 8265006124671624741008) (lf 8855148807692109463576) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 139100905971885) (lf 6936642381429482881036) (lf 139100905971885) (lf 139100905971885)) (lf 827433)) (node (node (lf 9961593105864873598982) (lf 3211615) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 3288702989) (lf 9298167905236374257692) (lf 3288702989) (lf 3288702989)) (node (lf 127008023044231) (lf 8117360110635189665818) (lf 127008023044231) (lf 127008023044231)) (lf 70926084186161)) (node (node (lf 88520954912905) (lf 1134992877333479452) (lf 88520954912905) (lf 88520954912905)) (node (lf 11216124835161333678124) (lf 9150593962542034059310) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 794709) (lf 16980599003)) (node (node (lf 8117288054694580748428) (lf 1008893187614048286) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4362543145) (lf 806232304161914900) (lf 4362543145) (lf 4362543145)) (lf 9371954918371161194702) (lf 70927023808577))) (node (node (node (lf 10000343173) (lf 3260715) (lf 10000343173) (lf 10000343173)) (node (lf 88255274414894044026257412) (lf 8412580072309605793816) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523341855) (lf 96766418878476) (lf 8523341855) (lf 8523341855)) (lf 16846266603)) (node (node (lf 14161191059) (lf 3342703) (lf 14161191059) (lf 14161191059)) (node (lf 59926403915789) (lf 6862963506918730334248) (lf 59926403915789) (lf 59926403915789)) (node (lf 1925339) (lf 1062958374448889888) (lf 1925339) (lf 1925339)) (lf 2007219)) (node (node (lf 10404369013426501148690) (lf 1080959575597277230) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 8855301943827497320616) (lf 8855301948771138011194) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 6107586587) (lf 114852675792889672658419772)) (node (node (lf 86441664369572614550798358) (lf 963864887921655852) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4228341787) (lf 12616958003) (lf 4228341787) (lf 4228341787)) (lf 8657838113) (lf 141304359002337))) (node (node (node (lf 13356032135) (lf 3359031) (lf 13356032135) (lf 13356032135)) (node (lf 8412526037914533249156) (lf 8486258964412544385052) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 70922862567473) (lf 11006148622) (lf 70922862567473) (lf 70922862567473)) (lf 139104127590573)) (node (node (lf 99516339626131) (lf 3383707) (lf 99516339626131) (lf 99516339626131)) (node (lf 1062952877763625100) (lf 9150666016837537234984) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14295916691) (lf 140748495257636) (lf 14295916691) (lf 14295916691)) (lf 8389566549)) (node (node (lf 51131384569883) (lf 1135030260728823904) (lf 51131384569883) (lf 51131384569883)) (node (lf 93091568025198314593337380) (lf 9372081002112122585152) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 68725987057693) (lf 139104127525053)) (node (node (lf 53328528793629) (lf 1116991673299042356) (lf 53328528793629) (lf 53328528793629)) (node (lf 33539064504365) (lf 16577822828) (lf 33539064504365) (lf 33539064504365)) (lf 1876069) (lf 3162371))) (node (node (node (lf 147337511018500) (lf 3195211) (lf 147337511018500) (lf 147337511018500)) (node (lf 97318121808009) (lf 8855220867485170778140) (lf 97318121808009) (lf 97318121808009)) (node (lf 106115288670369) (lf 90169885884436) (lf 106115288670369) (lf 106115288670369)) (lf 140203773452463)) (node (node (lf 10671562903) (lf 131951060148336) (lf 10671562903) (lf 10671562903)) (node (lf 1071961176731410598) (lf 8855401020266358947884) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1098999269653364884) (lf 14899789918) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 2089207)) (node (node (lf 103914386186389) (lf 756690508969213980) (lf 103914386186389) (lf 103914386186389)) (node (lf 1515671) (lf 9150666050922397696102) (lf 1515671) (lf 1515671)) (lf 1135030266232471708) (lf 141304358887615)) (node (node (lf 123705863954585) (lf 1117024658647875696) (lf 123705863954585) (lf 123705863954585)) (node (lf 95507501207548606221221916) (lf 846766899026427940) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 1108016365720617126) (lf 3260687)))) (node (node (node (node (lf 1138823) (lf 3244321) (lf 1138823) (lf 1138823)) (node (lf 6644080675) (lf 6641602569237720039448) (lf 6644080675) (lf 6644080675)) (node (lf 9298023808194401632412) (lf 6493947545257412608012) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 991273)) (node (node (lf 97317584773257) (lf 3309923) (lf 97317584773257) (lf 97317584773257)) (node (lf 7315234853) (lf 9150666010240467468316) (lf 7315234853) (lf 7315234853)) (node (lf 126458200121478) (lf 8781496940485470027802) (lf 126458200121478) (lf 126458200121478)) (lf 141303419363505)) (node (node (lf 720660063086346376) (lf 1080950779504255006) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 97318524493969) (lf 9372026949020989390894) (lf 97318524493969) (lf 97318524493969)) (lf 696345) (lf 17114816699)) (node (node (lf 1302559) (lf 810740301567524904) (lf 1302559) (lf 1302559)) (node (lf 12416622761) (lf 12013748250) (lf 12416622761) (lf 12416622761)) (lf 9371954918370892693662) (lf 70926889590897))) (node (node (node (lf 11074117765) (lf 3457327) (lf 11074117765) (lf 11074117765)) (node (lf 125905424130211) (lf 9150548914451132366872) (lf 125905424130211) (lf 125905424130211)) (node (lf 17114341567) (lf 103363488743436) (lf 17114341567) (lf 17114341567)) (lf 68727060930661)) (node (node (lf 7748434236364146507923) (lf 3424627) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 130304007577765) (lf 8412499016312405999656) (lf 130304007577765) (lf 130304007577765)) (node (lf 1695823) (lf 130852622024736) (lf 1695823) (lf 1695823)) (lf 2023603)) (node (node (lf 8043618171440365453450) (lf 1008908580441292858) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 434227) (lf 9150593969139103825978) (lf 434227) (lf 434227)) (lf 16846135515) (lf 141304224768189)) (node (node (lf 122606352326811) (lf 1116987275252531244) (lf 122606352326811) (lf 122606352326811)) (node (lf 138001528627387) (lf 1622067) (lf 138001528627387) (lf 138001528627387)) (lf 141302345474209) (lf 141304224751841))) (node (node (node (lf 92919001325701) (lf 3522871) (lf 92919001325701) (lf 92919001325701)) (node (lf 11342766243) (lf 6420241642551826022428) (lf 11342766243) (lf 11342766243)) (node (lf 70922862469153) (lf 1622030) (lf 70922862469153) (lf 70922862469153)) (lf 1135037413930598572)) (node (node (lf 117108525703317) (lf 83572548526104) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449485359) (lf 7084360466799689891884) (lf 7449485359) (lf 7449485359)) (node (lf 1744981) (lf 120958090969136) (lf 1744981) (lf 1744981)) (lf 16712114405)) (node (node (lf 33537319477261) (lf 1135039056821846128) (lf 33537319477261) (lf 33537319477261)) (node (lf 101716973625493) (lf 9150666042126304673878) (lf 101716973625493) (lf 101716973625493)) (lf 12839492372788973043740) (lf 9445872513899808129212)) (node (node (lf 35736342732825) (lf 954868683783176256) (lf 35736342732825) (lf 35736342732825)) (node (lf 68723570860077) (lf 17181892736) (lf 68723570860077) (lf 68723570860077)) (lf 15906676963) (lf 3326211))) (node (node (node (lf 6346382602072256233604) (lf 3342667) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 792726454291169416) (lf 9150395794262824747036) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 7121298999747529801888) (lf 8781496937186935144468) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 9372026984762365821102)) (node (node (lf 14429642899) (lf 139647641542782) (lf 14429642899) (lf 14429642899)) (node (lf 130854635823270) (lf 9150666019036560490540) (lf 130854635823270) (lf 130854635823270)) (node (lf 1108007568553951430) (lf 122060555403356) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1056889)) (node (node (lf 121508719730843) (lf 837755302262030364) (lf 121508719730843) (lf 121508719730843)) (node (lf 1466519) (lf 9372081032898448162936) (lf 1466519) (lf 1466519)) (lf 69825364451359) (lf 9445881521099734106334)) (node (node (lf 123705863938201) (lf 1144050654458658936) (lf 123705863938201) (lf 123705863938201)) (node (lf 106115557187757) (lf 11812274224) (lf 106115557187757) (lf 106115557187757)) (lf 6913040425) (lf 3195157))))))
set_option maxRecDepth 524288 in
private def p28734 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7c25a80fb1ac10eee095806f03a2029447a8727097215bc478855519bd0e66095806f03a2029447a88ef0f5236bc6d681e303c236fc46f88e101ee3744090412b83a201bc1cc8dc907c204ac0e88437090a10e438387bb0776120c03780a511d223b4470840f050a239a3ddc1d100de074c05288de8e0f12e409581d1086e121421f83850706339c393806f02421eec0a183410aea13cc052870711f21e2c47f47bb886e04ac0e88485087e0e0c090838519ce1eec48c878b1ad624523ddc0190d9f037c24744378256339c1d483a703a20f8462d806f014a23e446f878b11fe162c1ffc51511e50f866e58c98877710ec6d0412b87320744037812b1b910d06038806f1872307c0b08c9682571f1c3e487bb0f12372c0e8807100de029464c88ff11ee23e46288c5b0de610dc38686cf0b721db446a88d911ae233c466886307fe06646c788e111da0f841a0812b07750ffe1e687390e6e1904473840f07fe2384476814b1ba70d041dd4dcb87320744038806f039216346e580a511e623bc21e87c7038e23e407b851511bd372e0e88dbf0b260e64673842d12961e2c38589469b930294477470b8dea1c2a6dfc07108c30ddc1b981c6885b01c46df439983a201bc1cc8ce70f2210b42c980a511fd10b66e58c9887331e246e58dc903a201c403780a51932164c0e4857911fe1bcc3868dd3085a1db446f88d503be0e6446b88e110da06641e684609ba723fc38686f300e207440e4857900de03dc0e38373084a110c09088ed1ba21db41a083d511c223644678863077630e60a3814b1871374603880f7038e10940e4857911fe370c379870d0eda21b46e7c8d711a9372e6e4844f03a201c4037819f0856372c3c480a51b5607540cc8197079a030406e80df11d623c41c886db06b2373643784609b9737240e885c69b9307440378dc91b9616e40528ce71b561e443d188ff11f21bdc6ae4dcb9b92370662d8c9983a201bc6e04c5b80e2314464c81a318b5314603881a7035a31426e4c1d100e201bc2c981c90b720294673879111fd371e29a81b30261371605781309b8701c407b80dd038e23ac221843d11da0c144774dc1814a238a6dfc43d090a0ddc0e34dbd90da0c126ddc1311b7334a43f34db7820636d626985029b6701bc0524447888e0bd41c381c69b6319142eb84909b5f074403880270032007c25a8dad0392165422581c71ac223d40f188de9b5b238c0ee88f49b57238c0ec88de90a3231c428486191ae21826d4c06f03a202926d3c56b03ab23840ea88e29b4b083447c4da391de23e43cb88fe863b10ec18e4d9d828e31ba18ec261063a0bd2382c6f50e09366634b86911a19362637a8d3e9173112433e4855917236646ce47e38fc621521acc33f06b1257e37b87130efd07560ea88ee840b15ac102807100de36224a1c95f0f461e7c4a1495f92be1eb44a44da1890a0dd417a459380e2164c0e44d9f868a1c7c1e54d9d92961ebc4ad4d9b8dca1d721b6c34306d936663ca87971281363e03883451b1d365e389875a9b2b0d0c1ce836898d7194c12b41cb828e31aa0e4c1c90706072a6c9c1e70fd23646465881c90e31f8c4384d8f88720f0a45dc6f50dc60e8c38247e58fca22ec3564d8d8b9a17d2437c86f109f233c4274d8b8e3e1e0a6c4c41303312026376836a8fc31f844044cc7868a331a6c3c3450dee1c7c3664d8586860d9a1b5c34306d5347614e829f1875258e4b089630f22251a663c71f1a3930be66382a5185d360e1528a258c56191a17dc7130f010be617c838105f5146651485191449200e45988028ec7150409d436586860d923afc7630d621d7a6c0c6fb01f6134c28046df8dea1b7c6b14d7f8dca1d846bec6c10bd1215e1a283c2875b1bd41d644658dce1d82214c42908ca0dbc42b886c9ab71bd46ad44878df209942e985f2824f1ac436184f6823f049c1bb811e8907121c1b984829af71d2c3ea856f075b0eb437087089af32d2c5b387ad16d535de5a68b790f222dea6bac18509e215c26b9c189008202026b8c1811adf01bc01e8080914311e4235838c8fbb1f74450408380de0b2c01f808289030e042404d6d807a063c0404d6b87521c2a6b4c0410921359637a8d649acf01bc02080829acb0eb438548b992c625543ce8946907f0af404145f7917220fa141c2630bed09fe13f83750505358e1d687089ac303dc07a85991abf12e40154d5d875e1c2a6adc3af0e11356636f87029aaf00c415480771aab0c543f488cb1085354e03780829aa323244184d4f8fda3536459888e90731f7441c482d913220b2419c8cb1065352e17080929a931fcc4124d478126349669288329a8b151c25e4d438062348403b4d418c5a0b7c1444d3f8dba1c1a69ec3ab04f934ee46788bc9a731a2c3224d378c56191269ac36f109a215e46b88569a6709dc0334d31906223243f34d2f894e0a22696c7e70fe723243f94d2b822a0e32694c8c91015349e4068d2591961fd2691c8ab11321fba690c23510531fac06dc8c51051034e06980db0055347e37c82630719347622283ca9a37111438f83c6849b08fc126802a9a330eac07d8503061e048c2648d1780a6127268ac3a703fa0482308cd1516ee184456a4d158bf217fc56b4d1384c617ca187c0fb0a010c161c883cf08c1091e1878305163508ee11d82470055) (ReplayFast.packedGroup 6 0xf1a60ecc1d02be05240b18c24983b32440b58157183932466168153192136de2da855c9b6b0ddc23f4db388aa0c5a425c86b109536be26986cc917b22f435648f391e62a326d6c03d02ea02d40774dab876a2fc244ec02304a9206644e88189b5305246114da78292056c6364da38bae19123c1c78319d11ffe46587fe9b430e0c23f4d1f9a3e15ba6c5c4ef09d2307a69fc4f11a7d358602384909a7f011424a4d1f89de32662748c50992f1bec6db4c5b821e032a4eec8c51001256e0578134878b0d141e247838f061c9c67c89dd0e5a256c4b1480b9016232440d495b99fa14ec2dc856f0b7214ec5e284bf18be131467d89030eea256a0edc53b03b5208e435882298a3307c25e4c398df636d260fc63b0c721b324eeccf90e6a33d24dec45503d125960c284f10aed258e67b84c318bd256e6db85968f071e0c674494785ba023a452c2990c8d223e03884bc8f071e0c1578cf88f071e0c45284a7094a33e432388a91166223c4ad896119ea35c46408169128d25860378d7292b71e0c4528099180d23362de88cc8f071e0c45249578efa1672360c6b30d821d824aac7750cfd254636e87608f07129c67c8c430f06317c3dd815302ca130c67a8ca1190233dc2a085bb1ae9253e38c83c4914b0a5465a88a505ba317a452c455094e0c5c42188cb114a191c67c494d85ba0c5a4a5c3a708fd245e253891692933544451494789ce157a4a1c2d513791e0e2538cf90f06310a4a0c4df0abd219e45988668fe321ac3f8493b8b76249629d8d749247054c03c49218e4212f2410c8b3104124764218316906320c446488409237232c44545038df6140a48cc3b513b9245e1da828a920714ec3ba8902922b14ec481c5b90b3924060b1855c91ff01c405a876291f702d42a3813a91e72bbc03e89e88b431bec37b85a091e31bec37b859691df0df436485f291d709e403446778cee1272471c1470b3602bc6dd48119166204246ac69f0cfd23363ba859c915700ec034487f8e7e1d24366468385ea1a0a437c26d1aad21b6368807690ab157c424c5d70f7f137c249433585760cd23ddc735057205ac3c1c6470e23348c03c4709886e2242383c46d08f60e32378c349068e00aa368cd230c8d19d644c88ab0c8d19b644c88488ccb199468285a51a1519962d585b119fd097e68f838d093a127c12f84b5099200ac26d85008b3f0114278848e8b3700bc0ac80748b27019c03283ab0241121601d8490888f00bc03d8d230c8910de44c88aa885b011c24944258b3e12c42cd440d8cea19b425e440981fe14021e1c6f7088a362a1b3c6f70f0509061a2840106d20d9c1e1804304820ffe05a802a81bb0d0c06e83a106d10756038834503a90f864b183e112921e2c4a543e18f2e1e8c4b243bb9286251c4b087a712b90e6627686cc868308746a142058dea1c220f0c37706e6073a0edc5bb0ae5075e43f84ae83ab110c1e141d385ea099c33c412b825636a447d81d303aa074420981db0905074e0e98da903aa074410281d703b707840ea81d10f72076c3dd420583c204ac25c8437122d07866d4812b11f6074c6d481d503a21f0c0ebc42d11c5074e6d481d50256074400c802518b608140f081d703a60d0447d88f511be16e42b383a709061214206838301de0482102cc5b1b520754095820503a2076c47d84130f72120a102cda903aa04ac10288fa83c336a447041db897212d42ce83990b2d075609581d1097201c425a81db03aa07246df83bb0b2e1bec0f0894912ae25943ce8ce70f9e1c24370851712a10e6e3fa81e3919622920f0c1db03a207546df83bb07c201c425c81c9096a165c08181c7088610942bc839b07fe0784291894683c3075425c807103a207240ed84b50776165c0818dbf03c2078c2048523120510260908523122a037c28b894e87ff250449f895512b61c4437885290a3a1db4480894d11aa048407188d71b7a24ea1cdc1db03a207546df83bb07c2339c25a839b09761ef433f83ff1b6623fc474866519c90ffe0e8806f014a23da1f0c7891b1221521ddc1d100de029409588fb0776075403881d1039216346df81db07c2339c3df88f907fe237a1f0c7891b12368a1ddc1db11fe07540e8807101ee071c22188ed0e221bcc09588fb084a0e140e485791b7e04841dd8ce70eda16e446a834111ae23844368dc287771e241dd8da2873701c422341d583b604ac0ea839b08120f844a4440999ce04ac0e884b9096a102462d85a10b2636cc47f459383a21e5c6d986fb1b5623e41dd88fa8813074449289230f2e248437a83bb0b250e6e0ea8ce703b612e425a859d18b6247448d879d124907560ed84b9096a07542ce87ba83ab07440378dc90e0e1e2409581d100e201bc05287bb1932075447d85b90856065c0cc84090f7e030406f80dd079a23b447c88f111d60e6c36883050f6f21bc1ac470783a2164e03780a51b55076e09581d100de076c2c980a511f61edc1f041db9b52076a1f0c1d100de02946d385c687770ebc69f439980e210f408181c683b736bc477412b8256074403780a511ea0e641dd81db11bd0eee3dd8707073204ac0e883e107751eee0e88071039237020edc06f03a2029403881db193210f40e381030a1e23ca1f0c3a707c2037c090470780de0744052812b0e4e12e447084378ae60d021f0c0270032)) (q (ReplayFast.packedGroup 6 0x33bc0968d1919de381440c8e01025a19dc6778e091b76300a704c12d118323046774e059c0204b433b8cef0fce1fcc3438cf118ba067c6018dbb129f253c66c4dbb8d0a0a946dd809f17722ef410c80f7022e047463d8e0711863812703c19f038606f46768c9b0a6a22626efc09f041e377c031481999b20ac440c4e01825a33bc7008d198b7e3462702c38d05e20cea701c4cb093538060968cef0d2a33bc33b812d19b2300c04f82151b7711f468c4d8d99da21cc68cc69319e504b662e8df90cee2ee45de812d1a3201dc601802d005e00c463d8ccb022e13c46fb80f101d21254010824b0bc2018c6e581f91ae93466096819f1c021f9c3f9894e825b37e409687f50fd2206603b802f1bc904b60968ced1bf219dc40c807718060004016802f012231ec0d98d18903304b46768e010cee33bc46b8cf105ba206268cc11709e2326c4abc0b501d120666768bbd1031232e29e853f0bc21b3240cc093012a012467481b30996326c3b18409093504b66fc85bb0a7604b43fa87e906df01dc01781b79aea31ea096ccef0cee37e470088cb19e221cc67985bb180615e409681d1176e2eec4ab8093012a0004026804b00ee1fbc3368317089e10ac22e821306de045c40c8c7b029a06da4abc2dd1c01232e29d85bb05c2232c2ce8765117e22c445b87e90ff601dc0008092825b38046fc80790fce1fcc096819f129f0b7404a412d9c0237e467780790fde20e433b812d1936150409e83b3121318ac481c2dd0515235e3f387f30fde22d431282e1117e024c04a857f001a216a467c59d119b1c7c22283c491971324674412d9bf201e43f38d290fe604b467688c98366371c462c009012104b67008df90cee16ec29d812900f21f9c1808ce90992167468d8cef00e60b54315890914c62924096885a917f18941708668915f16ec29d84cd0b3919de6778173193622fc45784a50cee1a5c158868b19e6380c678819f10e633b42618c5c8cef12fc252868502e6326c0c28c7b17722ef466c8c5d098a130c6788ce919da300c04f8677033e070c0f881c11132230c148833c8cef14ec2dd80530b3a166427e86771189231e2f5849c918b14ec2dd809f0d0a2ee45de883f11860cec0fe806a918709cc13d838c91831a1c67848bf830a31ec0a18cef1bf222bc2538447191a300a457cc5d115e33640a18cef030a31ec0178df900f61f9c3f987ef107218ac16e88bd8126002c14448b385ba024a457c3011c01227e2698d18913300bc6dd4895899a233241fc4cd12ad1dbe1498d1c8edb01bc41f46f38de61db23b5c6f30edd1da63798768884f1bcc3b54355867e0d521abc33f06ad0c16213830491030d144a74873899a240a432c87310c921ae463888090b3231c42c401590d6005241dc86b107520be435882e902b21ac40a480790d6201a3fdc86b0ff521d64658874904f232c4134887919e22f2431c8cf10c5131e46b84c68b9722642e54869913221a2268c8b309a121ee462887a8fb323143ec4879919221e242dc8c910b51f5e46487d6910b2324457488391922252356c8c30d59220645f86ac90fb230435645cb913e172a268c88709a121ee44284d090f3220c26844c79102131a257c87b095d21de43c84ae90eb21dc257485d90fa12ba42dc875095d0dbe42e836e90b3216c1b747df90b20dba00ac7df00291f6e3ed80148fb31f6400a47d78fae0052204c4db08110bee37b82fa9ad71be46c6476380e21d8a6aec6f51ab9356637a8d589ac71bd46b54d138dea358a141c6f9050504f6038813c827301c409c413f80e204fa0a0c07102811dfe37b877e87970d141e543c9868a0f223c3c6f70f0d1e0637b8780827701c409d408580de0212043c06f010d01fe037807e8e071bd438147858dee1e1205fc349017d0da61a183688beb1be42fa45f18df217c2477c6f91a2517ce37c85f284570d1c115408180de0202187c6fb061d13fe37d84fe8a031bec28045058df6141235fc6bf11dd35b60378d6c9b7705346dd4e038286061463d802f1b7702bc6dd807a9c0333a466c8bbd1806027c6f58dfd1bff014c01d848500ca019c24784ef09d217a42e68d19093d37f604f8dfb80a634ce01c8d3282330e3408c835f01cd37e61528cee9bef011c2778df58bce12526f9c4cb097937c63b38b7a9b9714fc6e54def8dfe27da6f6c27b04e606f40dd838c9bd7027c0298de9822e00dc0324de78196137c2474de58b3e31ea400c8c51002032a6f1c4b10ae122d644c88b49bc318ac15284469bb3045c6ec4ddf88ee376e0278dda9bbb11a4179833a80db02640364ddb80a20e326eccdd901d135ce037809d1ae53766010806280db01bc0c48035010101ae035801700d9375e372875a9a771cd42ae425b86de1ab469d885884a7096c00e82529bab11fc1ce83a701cd37461cf80e69b9714f43664dc98a8a25426e1c7090c9136a66e1815f1b51370e6158153191d364641c881290bf0dbc439885e92a31f444a887d2901b232c4064c9d993a327e0ab8163191d327665c81491945222e6c8888a991b175c2424c7f993e051463f4c21991a30a4610814b18813236646814702c23272646ccb302aa32323f4c8cb0fd123ee03888fa9a370d1468d4dc18a36157a1b3c71d06cd36f639a86469b6b0b545804c918bae095a612c43d1b6a07321e3c3450886) (ReplayFast.packedGroup 6 0x33c433b8cd905c20be44bd43b9825a30fc6778cf104ba19dc66c8e0502de326c0c08c7b180600d417082f907721a9449b43b9815e14cc1708625176e2eec43a81d710b621dc45888151076228c44486670cd238046e38d410c8e19142a98765077210cc67685c90e561cc42eb84250de6125427c88d909be21ec4434e0599e219dc66c829919dd19de0968c3f013a19dc482c1430fb119de12e812d187e02741b78c03006a1f640968c3f013a33bc0b78181193631ec29986250eda332c01982eb043a19dc144800d118320ec0eb47d98082020233bc0af0c4a2edc5dd80410eda332c175821d051220d441b8d5110661f6440888a31162122c2448e011b8e191c33483b707721cac39886f310d6236a1b7c12d187e0a446b3425d825a30fc67581b580da300a096ccef025a33ac0da825d120a317433b8cf1054a129c25284c319da06fc64d815500f223041b7490584ba04b46758cef054a241462e84c300f23844676490599de06d412e812d19d6317433b8cf1094e12942618ced0d2a336470888c18fda35343f78437054a253c324855f09be381233bc4c518b911de0aa807884bb33bc0968ceb054a19dc5128c7b04ba06d4342807317722ef403c8c030286055464d81bd037602d41b78117006e230c04f806300a2376c08c847705ae0cf233bc25d120a317212eccef025a33ac0da82a504ba28946018c7b022e01e40a186770d2a336404f863f0b82084231fc09f08fa083a12eccef0c561fb46a687ef086e2304677812d19d60a9412e863f0c92381426f855f0ab2050c33b85a519d938162eb85dd085a332a31fccef0fce04b467588c10fda3534674825d10b6001c00987ef105a06d4152863f1806014c01d869519b2027c033826904ee08d4665425d8a5614cc12e8c9b19e6383c3958c7b02ce16c47024e0f82da06da460c8c1036935863618502928f0bac14441b598ba04b46758cef036a129425384c5098633c46748ced054a383c66c8d61033e06fc64d815500f21f9c3f98d29026200244a34d61898633b41528d6100f238460a186769ac3129c15287ef086e19142eb85dd1ac2332a707c2a5129e191c45687f1144a31ec6f58c02929f1cac6dd85bd19e506d60968ceb19de2ee45de82a5036a24145128c7b180600dc03b80790062050c0aa8ccb193601c40de81bb016a0464028890d844a00aa482c19f025a33bc3f387f3129e300c675890d02aa2412486cc030c562432706c47d0d3e0cea0daccef054a04b46758bb9177a06d46018a2518f600dc08b807700f200c40a181551996326c05a81b7027203a4391854909ea1b342f08490944b059c017807a92af12b42ae446382da255a0dac46319b233bc15887ef086e2894677862b036938262f085e70d9937e62a38894836b04b467581b519de1cac679825d08c633643f387f30fe2075c00688b288c706d40968ceb19de0a9431584629b771c9c3958cf308fa1a7c4a2c7750fa121c608a88c28aa7168c273855a88c70c043f784370fe207445db8bbb0c8a191c36a872b0e5233cc23e869f04ba075c2458489123e2514356842b10e2118a12ec52b0a5a225467641b5825a33ac6778cf10c4a06d40cf825d1b76336415882e100ee01e404a80070fea078c43a85530c8d36ee5dc8bbd1b7605540b38c9b18f606f40dd8c03013e045c6efc8c300d5046602181189b770974601809f054a01ec017803118f6332c08b8df8921b067c46b8905920a326a12ec19f0c4a2edc5dd87e704ba336460189051936055446b4905813e2ee45de81bd0376230c67488fb8076014c03348d79a5214cc7048130836b33bc6788625025a33ac5db8bbb036a336415882e104ba01dc03c8001000e050c04986770fea33b4296887484bb0b8415886250fde1f9c46b84370cda22d43f98647062a0c5c45f866701260254395872904ba10ac1cb86f30096206642c88da836b33bc678812d19d62ee45de88191b7606d447d815502ce326c63d80b51806027c08b8037041e03a4073846908ee1bbc6ef82771b0923ee5dc8bbd1806027c152807b005a00bc0188c7b1996045c13b820f08d2377a0dac3010c4a07445db8bbb0fde1f9c21b8839054a191432386d50e561ca4679847d0b7a33b4296885b0026122c24486ad10e206d40aa8167193631ec05a88fb027106d6482890d036a118a705cd290a6604d4704c01110b5381627385609c0314cc4ad4dbb99de050c0ff82031b76300c152807b0062332c6fcc27700d536ee0a185a319de33c4312812d19d61fbc3f387ed086e34a46a68df90c8e1cac67985bd19da14b442d855b0022139c6e38c7b02da326a6c6c0391b7520660968ceb19de20646748cef02863634601809f00a60a9403d802d005e00c463d8ccb022e36ee13b80629b1b050c6788cef0c4a04b467580730fde1f9c3f58437107227746fc86470e5633cc23e8c03013e085c083811718f6066c01784e7019602ac007801110b614ac68cc14111f70ecc14648199806027c1088215022e11f463d8cf30ebe059c39585b1152d19de0aa8167193623ec63d41b7816a04ea096cc5d036e04b21b7c69519b104b61b7812d19de317426284c31b1a33c20dbc19f1bf204b425284c319da06fc2dd853b193622640db436f98ba37e409684a70cee33bc2618ced0b7614ec1b787ef086e191c39381da825b))) (q (q (ReplayFast.packedGroup 6 0x31ec2cd87eb13ba0564017810f180600ec0298485091e175c26f84ef019602ac01585d10bd2093412188ab054a37846ad861d0c322ae272bc59f18f600546588009180600ec72b4d2d812234b403a4e57891e137c62d4e5581560502729c75109e615d2728c63306df01c41b74e4f899212f2726c575027e2206221888081e303c43664d45805e00c463d8ccb03e3179469f401583e2351400a4e4b806a02640404e49859600fc0434e478c6637ca722c8030fd9203e4ee880e9c870aa403b4e2583662262703c4c30366025211ec071016a039c11e802a9003039c37780e8878f1c641e34015980630fc0f8801517722ef401d8485113e123c2eb8ccb09be00c47038107022e31ec674827319b20aa41368e2519d6059c5128d430fd6003c4004e2580a612142f185df0076123c2748dcb0d9a1d040ed8573061e082424f849b00ce132c47742739c4a09ca703cc3f002a227c6658c03090a178c2eb803b03e2381c721809f00d6019413d80211b0a039a703cc3f002a227c6658c03090a175c63d8e071c873364154826d0681381e00a889f1996300c01d8c3f03e22ee45de809f00d6019413d8ddb08d2083c14e8e069c8316fc2b94e3f8c6e38f631a86cc9c77039c0748e398dde361271bc6ed06d938d6057814d1b8d38ce14e89478c5a08744a34e318c26296a078c0b709b903ae078801b01d538be2a486cc84bf1d446e584bc83e300545dc8bbd180607c401a80990106354c1628ce900a60194033811d022a097c1c0827c9c5b20e44024d218fd201ea045c03b011510ce461806283e330fc60181f10286005467484331a423362715c74b0cb1348671384851996175c018821d04da348403d48bd8fde1f9c41c87f3117938a600580929c4f17942424433980600545dc8bbd0866389634e84cb0c66027c029803b0116123c033849b023a04546c0825f0efa0bcc33f4433980600545de8273813e014c01d808b090a123c03381170bbe09cc2f984329c470e7c37783689c4302741628d669c3f1a1432c4e1d8fce01ea70bc0470bca1252389c7d50fa61c4c3c34dbb888a1c7c3c34d2b8b9a17ca5ddcd310511227e023889e976f134c28048a78c661a7432d41f1914e332c0f882910526336447ec09d1acd229e0f880150bca35a20f8cc3f03e2011c00a889f8bca124243bc52d0ab51f6e08e8d2a8aa714b447e44a38fe201d2219c89f093d0e5e373875c83e30a74665412d8cbe15b424a4015825a30fc219812d187e00543ec41ed8016023a0dac03d01dd023601f82bd00fd00560968c3f002a07b467480411806022e0298064802b317400a84c319da1314678812d187e060463d8143036a33ac25384a519de359c148808b03e2204c6948437111221dc2a982d11b760ee4324408b825a30fc6b3829102de326c0c08c7b015e005425384a3011a022c1cb8ccb006608743ed883905110e5e00a808b011a04b461f816f193606c40d78d670522129c677822d057a336434a887711460e5c6a88005051121de6778015025a30fc15e8cd90d2a0a442538876872f04b461f816f1936060463d80af028606d46758015094a128c5db8bbb1146229c45488ad0fae27746a6884b0442154c18a8317089e0e5c10b87df020e213c06580c90db60d5a2cbc7750b2d371605781510261005600a8c5c904b03f4080802a84bb20443fb809083e3050c0b781811936371463d4015825a30fc219812d187e0104677862b04ba00540cf8d710fb2359c63d814302de07c41488c9b0a6602bc46b81311146209440884af0026001c0068e1705b60b7466c876d19960ee432282351c371a14134833a9c331c9c3244e17812e34941444e15904e08d20dac12d036a30fa709c72b0d2e192a708c02100c9383e10e8288802b31740968c3f002a050c6a24015825a30fc00a8d4588661f6247ec5a50ab50dbe2668d44802b04b461f804106de300c04c8d67002a23f40248ce909961274248806700ca17bc1248d3c9c0b123c6f3c6eb0bd1372601982391092033a6d8c053005523f600a8cd9025a30fc60180991ace0a4412e816f193614cc0c0804119de18ac16e89050fea025c0d98ced11fa004c1448d510d2a228c6d848fd99de18ac0968c3f0132359c148825d193614cc63d804106de01bc0eb885b1076228c44482890aa6086c0448cf30eea109447e84b7112923f626684bd0a8633a402984fd017e00aa044c72b0d2e191a00ac12d187e300c04c8d67052205bc64d818118f602bc12e8533008233bc1b7876d199600cc315821d11fa00540eb8815107604c4044828891fb04b461f8099008223f467484cb00a6123c0328d810935253e14c8de691fb33bc0968c3f013a153c4a78dc90ebe23f26e4c69f112a11f42de87751b91379e16e89050fea024a482c8330c560b7443a801305110056315821d002a075a460c0e90dda093c1d08d8486df0dbc62e487b820e032a43bc6450773175c6b4436f99de33c40968c3f07721a2c66c809d120a0dba379c8c105110dbe0968c3f19de1a2c66c809d06de1f622e4c8890ab50dbe677868b19b21a24679847d025a30fc0b78c9b030231ec057825d0a6633bc312809d06de01043b68ccb00660bac10e8289106a20dc4ee8d4d0aa6085c0838de6877304b461f85c9120a0ee233bcddb00c517260968c3f0867026460143b98772) (ReplayFast.packedGroup 6 0xf40c780869d9f13d41cc4ecd8a8e3b2e0ba81b69d93058403a4ec78a8204fa2cbc4cd0b2d3ade6a685589c7b05b40df81b699e3198432d87151c7933be2b78ced8c6e18d427784e90d9933ae23e833c99d302746b84cd983460242417c82f11590d0614e834099971d2c2b747d78bca1f5a658c21d0469326e3228d2300ed31ee2998874980700bc03b4bbd862a02545dcc7f310812b0e2e885cd0056127c24e84c9081123ae08d88ea84cb16e42b9402d85ba1fcc6a88d4b00163a7a00acc0319d2014c016803519da050c037801519622ee45de80871ad2123c3758ac318f6167c2768ceb0296326c05a802b0486174411586cd06ea0e04132854b1c7639bc24f8c5d89923602561c02d180633b40a187d918ba026c66c8035091e35a437585d7010e0a44674806f002a32c45dc8bbd028a057464d8ceb0a8213a47518cf1158633bc7138ccb043a00cc4a3826d1d6d2b0e0168c0319da050c3ec809b05f233c466c8c5d05ba00d42478d690dd633a404380530c7a1a2c16882490d4a22ac6ad8ac30c3e2c6a762c4c909393b0e01080689d83151c0e6408d8136023275fc52b027d3af612780ea9d7718cc33f4eb9891e126c2748500918301044604eb7906a036c11a492192420f12758c62b03ae205441d8eb09d6b17343664eb3901a20cc758ce9702613abe2a285431d153ab631582990c8a10dc42e4ea78a8a12f26ffc62b10b533b662e802d1bfe00f4037801519622ee45de8ea719da06b460185ad1d5a05d405a80870b3e170c5268ce900a600ac6b4848f0486174437584ed0d9a152c09f822b08860e1c0e64ead802a32c47538ced1bfe317460185ad035a00b401e81c919d2014c2cf8d69091e170c52680df1156285436f8eab8a522ac2460c0b51b5a23040434ea798ba00b46ff803d00de300c7538c9b02ea02d40438ce900a6132424e802b1ad23aa62e68265048608aa753c0151962068c6ff802d007a01bc5dc8bbd19d2014c264859f093a126c6b4848f19d6173427d86eb09be14cc2d986cd0ab6151444484bd0c4618ec46b84c519e13a962c084f909353a8e2658c509d430b8404a4e9f8c560a641444e9d85ba3a6e31582889d3304fc440813a9d2f003c1444d4b898a352a74ac17d01013a4e39585b50ac1316e2b985710dce1c543664781815e316a38fc71f088a1e02744c443027d37fe744802d0082300c674848f1ad21bac0298dff09963a3c24d4e89805a01046018ce9091e35a437580531bfe01bc27b84d309ae3a2424f4e9181360b146a94e8f89a613da734c1ad0b5239a2746c54b0a923a2e2ef85e30d993a1e43b8e590ff6224a6ffc02d008201bc00a8cb117722ef47438ce91806014c6ff8d69091e127466c84ef09d217ac2e68dcb0d9a12f431d86370e42188c6788cef0d160b7c62e84c51d16199c64d88b702fa1fec09e819f01293a2e0d184c5012a199c45a87f89d13121c0154e87805a31ec00a8cb1177a12fc67484cb099231746788ced035a043c2d68c031bfe336417081e71d0b399c04a4dff8082026c3b68d53058a37fa016c02d18b9174e13285d304553a0e01b84f11a7e03a407786ed02363612740c1030a0934e63128d388b9314cc62d85a91a52172273fc6e50bd139f6260885a9cf70e841b44807900e224a73cc0290156095c1a580c89cef142c0f34e7589b6140a43bc5a910ed39ce0bc8e71816a04fa737c4bd027e1c841e24e63816e13ec26e486590ca1ab262dc1a70a6a04c261fc62d05111f5e15f8252805b30fc01687d70062227c66547d7980600b461f801519621f5c675816100ea1fb46a68ce900a6005465885b317722ef401d8485091e178c26f85530ab633b429585330992326c24d807109f61ff671f84bc805b30fc00a8cb10fae33ac0b08bb9177a33bc67485b31806014c3fe80050002000c016802f006231ec6658e65020e39ac676880b193601c405a8de50a8e00ac0a081c51cc5202e29981a30262202c0f347fd99d2300c02987d719d6005465885b3187e058467780750fda20846a68e6f00e2316c01b80b50056086c3fe819f03ce041c7328069199609a415b8e578bba350a3fecceb002a32c42d981611cae33b40d687fd0aa5395e10d85471cad316e61f87d719d60054658816100ea1fb46a688210fd627742d98c7b09ce043c2ad81e70a56067c62d4e6f8fda353441087e71a52300c3eb8ceb002a32c42d98c3f02c2326c0cc85330346238c098855b03ce31ec05584df020e00dc074425d8a66068c12e813098b730fc00a8cb119d605840ce8c5b18f539b605580ca9cbb008c12b4e57828237961d98d458c560a941468d3100f1316e09d80ab1573139c62d48dd9a4a02523ebc0150fae30fc65881591bc91ff628f81e68faf2ae461f889f1a8a332c3eb8e5713ba1fac14e807a8faf2ef45dc8ab9180612142f1803b091e13a471f85df1b96167c63d8015196230fc6748d45021e227c6658e6b19da132425e80711cba326c0ca87fd043a02bc46e87d69cd706b42d68e699cb2079c733c8210fed398e73282250236398a732c03900ca01a413b80a49cc7044c1c64e6180ae0e3272cc4c31cb12ae661f8ce9002a32c42cf8c7b005e05642cd87eb13ba043c72e8ab89cbf028408f89669cbb0064038848f1936137c72dc0af019539660d68090957300546588cef0b3e)) (q (ReplayFast.packedGroup 6 0x45c0b6809f00d2039c1cf823d04f93fc601b811708c522e645c86789f8300e47e04469837a11a410a40659bb601927f7c5cd11dd3fb640187ed0b353d7e0218f5e903f277440f4feb81361db27f4c041010d23fe0bc88fe9fcf14fc7454fe58d2a19127f1c54102fe15d26efc171077a06f409c48719bbe019443880669bbf014402787db1bbd3f860df854702e204ea7efc2cd1aa53f76004881d0ffe032a7edc1171b19036e06d88349c9b063c05a85411c9a3b2a3c0c1450f013f66165865e9cb7051472d4c518dc21c0a422c2df19620c5406d88448ac713a42b18c509c7b151c71e4fd7872e19627eac4c31d493f4e01d848e913706b426185a90a5a226a7e8c03d010d34be16e8d2f11653f3e26984fe9cfb14b473e46818c4a1a1c322467b8d0212cc33d4fcd816a04e2486c05712193f2e07d812098431e141e1843f083d307660e8c2081c71bbc0718e7a83a712ec25a81d305f11c4638886489f9334c474d4fc7803212421acc6d906b13f16038885707920dcc35882048da71b4c1ab4d898f820ea46c4456b8ad6171a7e1c18b1f653f0613b82549f7f1b743814fa780e23e9a6e9c70f1ba5112622487849f7b11041e54fbb888219fa7dcc1271e5d10ce0e081c308653ede0a5808e9f6b3544694828b050e12b4007813491bb131446e8946905320a411b4f5d8b76084a6dcc5331eba36e403c4fb38e9e15ca7d7c39f0dda092c1b541318dc63eba048c09102610e8e1d1836883df07bc101859c9f63049c2324faf874608127d6c4170ae90fee0a983b500f60fec7d5c8670fd9024625280909f531a843a6865c9f4f110442b4fa59c8a01ea7d1c7570cb93e86152807a8f671ecc6c44f9f82fa07227cec6e11ab53e6e13382fc9f331de40e1859c9f2f0e0c2804f959aba3594035489b913616027c9c533076a3d9c6c88eee9f2302545dc83169f1f058403c4f8d80720d6c13c82509f170a9c6d94f8983263dda7c3c17d010d3e1610e8d409c8700c47214f838eaa1b3236dc3590db61b642af4f8182ea35ba7bfc8b317720c527bbc03f1eed3df660f8ee49ef70b7418a4f79807e0b1c6a94f77858e021a777c62d1ddd382e1d0836491d7043c0f3489d807223aa1fbc3b50c5a382a0ecc12f035307641fb404b809606a40484017802e22727bac023090e12727b9c667116f20ec45b4f718b9a17c244dc89b0ff602427b7c29d1c6634c45124f6d8a66068c09944a99aaa01e2008c4a9002212ac7b383b51ed7204c41c828c9ed3061c160807e9ecf0ed40ab81349ecb05f4040408f834607a440e881b101a1fcc04a808f094a002409841bb817206ec09d4f63830e01fa7b0c16313793d7e1b08250844b09c411282509ebb05540984f5b9a9e01e27acc7350c4a1b427abc4110ebd3d5614b807686c70954129822706c61b32257c62b05460ed4257885d102220e409a800f1df5021616680849ea714cc0a581309ea3058c2d4852d1a753a9629688830fe616a472c81ad00923a927a7c2b100ed3cfe22f8f3e9e9b177c2f18dcb0add164e07d859289471574251889289bb02f426e4f0f9e1e01ea7a5c74d0cc1332e29d85b91995398678780788e1b1c343b4405580aa398276ac17d1da93d2646487e69e8f0d441538a609e8b054c4644f43808212527a0c029003a03b279fc5b703d528161a88a049e7b0e0c1b981249e77126c26485c49e73005c72e4f37808603b479ac02904ad018e72e80629e6700ec24a4f31856601ea797c5670dce1d62796c193010d03862818ec50a01035607080d5005510b6704842c87bb0fa41f783dd16412b7656e83d914c20f3c53243d995ba0f4c1ec8ade947f02bc0178a3f02692b765318add07ca2b8a794c34506863ca2573c18b083d28ee51d8aef15c20f3c5734a3b94762b8c1ed8ade94770f541f38adc81f3038c51d40f581f203d401541b586860d240da4f2b83161d3c2bb4f29831611d43a7841c919334a43f984c311913c9e136835104713c9634d8ee69a43381c6e387f5000634825aec0ff0055290e2f684a0947f20443f6807a94771bbc1b548d391a6290c51d8523147d290e294852516b9234e28685110a26290a3f1c7e311a52b5630186190c3a2b52791c4b709623c8637c86f70cf13c7e02180e69b8f381c6938dc69e3b3c7478f861d0c1e2b4278fcf1d15ae185c5b94f1d8c32187c3098ace9e37139c78848d58eea235278cc2a500f13c5e158868b0c8d3c560578f110a4a032a462c8c502613c4e0aa853302613c460b38ef91e1f353c2ad4f0d854a01da0f6c29905ba0c5c421884110661fcc0f68e9e9e17051c158807884c3019403382611a793a4601a8e909e1322242ae4f0783260b0404246d18da201ea19cc47106713c160b987628b33151c0df85989e07376c0334dc58a663712780c4e70aa53bfe08d8efd86ba039a219c09f08653bee315828c9df300bc0b38074810300d40404ef78f0a1dfc1b986b10e0919ce33982670be53bd62a3813c9de71c5438b84bc884f10d42134ef1802e008c12c4eef85be0a2a776c1890ae13bae36f83ad09253ba63e987d10dba344a64dc0310bba326a773c6330cb93b9629d8ee3899a12f2770c031056e01da76fc00100e93b7615e80869db7112c3c3476d807e1db2744ce89036d3b66726813a9daf05cc76ac5410ae13b4e2dc85969da3) (ReplayFast.packedGroup 6 0x3632229c4531031437601790dca25320bc3224e2da01238b477d51278bae32c2892c167144a443e88787eca24700ec378512182a6447e0188f30a23b00ec438511b8dfe2d8a7b9c8d7111130fe3168f73187d4466307861d1961445e26f8f32a20f177488350098066056c1a880c89ed70874804495b843a18b414d8f6b12b544561a88236905305941a8882900f5444e14f8cb0a1ab0a8c86a51119b2204ba887cd4d1e0130f601c90d890570a6c61e4803900620aa886c0f71c75442e23e85bf0431324610d8c90a2131d5c8215107856e189434384469f071d147c1510582fe02e2881c5b519fd44060b08c8294d70f9c535464d8c9a15ba87fc3a70241106e0c18361083543f60f0820ea1f713ac05b80e8826704bc099800f21f312b414650f788b20fe2865c41501d9363613b801704a636341a590caa1eb01ec6988946a1e70e1c1ba8120827f02f409f4e5386ea394a878c155119143be1da90ee9ca70dcc17f40f19ca615d43a080f0a1df129425390ed826a003c14650eb830611c410c50e9834e314a7a5c2c31e95439e25b85749bb300dc04f8dd8a1cb02d40b680e68807100c07750e38eae197a870cff503c9437e21f867ea05340a400a4e7785e239da86ec15900f506de0bb81b6a1b711cc19e50d986860d1c1284e7785e60e325f4c15902be2fa2440c8ff1ce6220473b50d785763d7a86ac3b51df6003c097433788e60cda869c107207141ae35786b90dee41aa689c16b02a6328a3c3c7131dd2344c3588786823305b408c4275857609d219ac47106694346261885aa19f35342af50cd80a6127a699c09f1a65432e08380d09fb7027c7ed50c98dee19ea863cc53029a313a840c36121014316014801d01dd046605a8118a10342047af46898d1218948604dd9830a3762861ce3d1945430639681650da142fe4198288a17b059403d4f9385763e4a856c471215942ee37a86f70fa542de85b8576a173235c3f350b79f3a1f52811c2bb204542d639390b38eca1f42858c2eb117b22f403b41419c5e0502714c0770fde1f9c41c87f31c523a6a857c7db0ced42b615d833c9eb305ac7ac4fb585e61ddc33d4e1d876a054c7da8e1ca15705846dbc72b1b6d410e2a0817f0ae540e61b090389cef05e482145078a0e39da854c14703cd429e1da8fb4a14b05cc81a50a388ea05c410950a182ce1cac368509f88be07aa84ec22700553ff634b8ffca13715040a04d559aaa3d3a84cc3d5062d085e23a8216a12f3c8c2d04f63807e3d8a84ac5bb0a7620fa777c3b51ddd424e393841c9ec70b1c7b15091855e1cd4325508f85be18b410e86f2a11b1cd40ab855ca1171ee417d50898e9e1f52843c4571981421639a8faca1071a2c836508180523c7a820c10f208141fe4108846a0fb10fc3c2507b8e420f22250c5ef094141e60a483b5203941de20b80eaa0eb089c2ea48a58c562292839c3b502922a0a132c53b04c941c62dc856ea0df1dec392506d85be0a5418b4e7182ea39c2835c7610f99416e08d905aa0d3105412b506791460014832cd511d3d418e4198e9aa0c30d0c1a382569ea7000c7a9505f84f209c41c6505d82ee04fa82dc35f1e3d36ce1578db2a0b3069c82848d191a21ce282bc62b053e383a257c53302ae12ba82acfb51145218e14a8862a07f00e413c903ea0a700a41285051829226f2826c2ab086e18ac8268d36a09f0abc6de4d37853234da826c839105a32c41858e0ea08f14cc823504b905e19227d6c1eb11161582726cdad02ea15047688fad1c9940f681e864aa093003c06750478296156a05cc0f701721d8a822c17d208715042ba504182b607aa81fc35f04a140f618c903b83c6210a431c45502920ed418b8fb510811f7e43187dea07302d40bb8f1ea06f05f481ac5410279404e2a39012a067316c25e5031887a11fa7e6c1751f9940be0b185a91ea2222c4de4e738a8239ca816c5b5205711640f4502982be059463941cb82be05640e55027833a404c0cc50258a6605542ae502386c2060c659c471084531d625b865c98e331d40b5816718e131d6659816518e9408637c84a09f470b0c7d14c3f843a30fa43bc16110ed405632c84b70add09d613a9014a03f14cc2968ca4a03b14d40d38132a0370d241a2813e81fb03f407b8f1e9f4b3e940675019816a05dc021836101dd38be2a58e2ea02f12dc32f501586b6094a809c0b5028136163768d84a0231bec081838ca01f1d5c806c18b03b53e6607b81209f270d841294871813e21c21fdc2a107f50fde0ab83f69eb30ae47ac4f2780663c9a561c6bb158509760a5825c9017052c405490585322412610c95f1841237617588dc9b730a547c943dd82aa36e21ecc3dd07b1389629a8e24947f053451f4c9b856e326a460c8c11e8517260a585c8917f1a2c45f4f678a663d9a7b6c14b1ed93bfe2de8f988023004c00849238572248a484c0371dfd172e24585ca90f3122443c44d189121342369c29912110e561ca86d2844b00e41124f69813a3da2521c4cb14853cae2df8f2a9bf306fc6fc4e0182a23802805c041091d03e61d080f888131bec20450098c5a0a32803c09f08e20cf2802c5411be5400e07b81cca00315040b985729fff07dc7824ffd88be0c5a7fdc43b05f93fe63ab8fe29fef14b42c04ff5833e05027f9c4df1fe108f601b80b51bd2)))) (q (q (q (ReplayFast.packedGroup 6 0x125e204802b092e041428243f5831a0fd2765d113105e34da3feceaf0ff9205640a88929243151c7658e71038a45b44904d1d8382070c82f4c2f8986058444d4b219d1239ba570c29f128d2b7e0d688ea926b043c72d43f5859a3f421f7c24d23310fa61f4893507ea0fbc595493587d22bbc1f98ade87d30fa41f683e515c124ae1a1839f071924a63cd8b6c87bf0fc41ef8b20896712c42598724861b34746174303a3860c0c494830712550c0e18683031269470e4988927061624b2592c3d107d60f8c5924b7da29e35dc5be8b50a3830dd41c38124a37f014c01d808b00ce36047f790cc9fc700ec7f151998076014c0344c7d82c2056463e4cdb8542336a8a7c76523314536023914ca00b01c480248c182ea230245fc4c5117d3ac62dd8eb09f0b0a4c7c24e89816a3a2284bc047229d2e5e0af8b969cc7150c7314f4b8d423d2a84ac1c3212939d62669096976f040c5db40ff81fe39d2737c0711cdd35ee85d8d7a908b0a4c4224363a0c20d8a73cc01b1cf1316e25b8c5aa37b02bc0a88dc69dbf16cc7304ea580de00ec15e8fe291373a9444d87e71dbd46ee7e984851ddb1bac27b44638a82011427888ff1aea07dc2314eb18a763bb204bc2dd098606cc4828eb10fea003404b51b989861fcc42d800d1cb109160358e111c760914073425d82aa13140d188d70fce3b24000800304b9235626688d499b70a9414b8cdaa36f00040028d2ea36b08741368bb8a367068c52651b18bda418a363c6c70bd146be155823497731a3c5dc48b991720bd28d6c67911720d9a8d5c45f19e53c5e3128f16a353121401d85d7091e192426f9156a34f1a3c858c2e110dd3a863f788391c651ace36386b309ed19462628ea0874f0a9485842118ca239fa091c211042a0e9c0914bb78b1a2eda51cca390a522d6a708c01b1c21469608b8183041d468e0b5911ea343060c16c5069a0d209528cfc01b0042019a00ec023003a019a8cec167220d466e5be8d7716ff2df45bf5199a33635dc5be9198a3371e4c3cd878d16a52dfe3d38b7e96fb1eb43cb8b7ca3331e4c3c58b4e96fb1e8c5be4ba785ba2e9c45948eb8b5a23aa734c15d1cd1465e2788e4ca21f3be40b3910ea32b15040bc85709d0f21dc0b08e87112600043f88ec8a0bb152c82e4fe3890a014c5618de681e3372c0784e83807602d40bc84f11d06100e2018fe2a32705f41628fe89c831d2c720519182de392a8a1d1431111463e2eb8f42a31b3d0c7f486570ae9462e7458d68a313014c2e6849ca30f00ec242848f0dd6173c2f45185890a175c3f784371a6d38a615882dd1c51460e31b84b300a63f4c64b84d30935409e8138ef4a303151c0388e4ea2ff0b34796517d830e0b347f4517b899245e6029849d1fde019a8bbc66d062d35be0c68d6e9e4b1894345904e9e0b06fc782448d8bae12324a2c5bd12893ad62a18545096e13343ba869b1e4a196c33c87471d6945d6037900b1b17362c7725173859a42ae3a68f2481130ac47c787ef0fda10dc6a68089095a42aa6f3c4851bce3f4a8b8ce8b0cb1297652e807d135d45b60bd8f76a11f01e43f787ed086e35344abc9570c91100e0c880b5080639ca6ecc4f11bb13a3e01b887095bb0a4c8474a838dc23a3a1eccadd07b22a0c53c83d114f52a0e1f183d715051ec68b687b1168e1e6c5b547b18f321ec45aa516f95da1ec457d516d8f5a1eac3c98b4a84b3010c1b08258a0c718d42ea4e5da0c61fd264bce8b0909165e29d8597192e21ca2c7c0391cba01a22c3c58f0b0e12f28b5c74b1e4945a60c08e4aa2cf0604053516582aa01d2876c153055a01ea84fc5b5213d136e26d80ff017d3b7601f8edc90771b843824815902a20ec87651639b061b4445180051aa23bea49cc351076a24e28b0c0051a81457e2668954a28b05cc8a2515d8c663b928a6c37d06e2453c8a682bf050145361a383430bca095a5dccd4105be20c418a4ba9852e0a745d448db90a2236a02fc53b0979017602f805d00552e9e5dc8312973b011c164914e972f0d148a6816b02a62e5c5d38e731739456e16e896ca2b3029c3ec4b2387ce0f5459142cb80820b2c8a75157895a157a8a9c06f22a51bc603780410de1455610e9115806644528a9c0351b61406e1608fe89d83137c7e9413986f60dfc1a2834902723b0480d4ee38c663b8a8a8c2bf1879453e1a383430bca096261ec277187945360a18167029a2e9c8a28b9ca29701140154db1868e0d246d8514982fa45123dbc347069200dc6d841b5831e06d2182c391079e1edc1824a8d951a0f6c5415147859a021a8a2c5412035450e6948f668f7f1efc89651418bae38642b750ef9036079a2adc8a311121914424855a87ef34a415190ef07ed417605a83c120b944b60b1912ca27f010c15d83611ebe3fbc12c513d8ec605fc00a513b9a0a16a4685471386e61c4a6a7cd4f0ac10a0e1418f71090e095289cc2c11acd44de26f900a82830f040a0508988e642227f3c53d1fcd123626f848ca267372c2dc856f0fa213a43b986cc9cab1a842e348678766067c72a4837853644ca0ecc835106e2774408886703b2402289ac0b520b944ce1da8f6aa1ef1cb487b513188e60cea147c00f051d382e5008e0b14c144be0b4912d8e6a1582895c6e906d932466488e9aa0e338fc8714d8d8e9e41c240cc7eb13ba) (ReplayFast.packedGroup 6 0x406e315829f0c8930f61498c3c9fb300f40ba8f811b82029a7e1c17b20350a061c0837305013d2614e88dc9e230f2c20e4eb78a763f0a6e0c2c5010d34d62a3813a81bb01bc7f1401784ee005c00e806b04a21bb406e4b538c4a2d4a635c2b11a72228c45687f30fe2352c0008f4e987f02d474c44eb8076370224ec0b7008606441b084eb01dd015e02b85ef093930f616f8c3e972f3adc45446078fde10dc3034b8181ea04825aec62b054636f25abc6330d3a3e8a2b1c4ef0ac52d4e3438c9a96870a5c8b08f549633325c2768fd295b7011424a8e630c3d296e38b8e9884b3385c2f284f509da096471f82270cbe1d0c3664955899a1a6c4aa442b92ee26341888980867f0cfc2158d350dc51c161d4870486cf10fc1b346e38db20f9c1ab43a38dc60e8a082c10516b9254626980e0927308e44af865c9017001403d47119c92179470b8ced0ada3f62365c4df231d02160c980848d9303a4076836103311ade23e89448abb14b42d2855c8c0702bc40545fd8c4a13140eb45f585d612ee018829d11790dfe5d88b85068f0dfc2fe859f178e12ec5d59151187a09dc1a38bd305220aec2eb80150c5605ac39a8710897717d425d8b9e8beb00ec0388db1178112ee2fe829d00620dfc2cf8bc700760bdc35b837102aa01ec3f7882d1782121424785d7040a32c4134861901be46621bfc03b05ee1b2c1a2834317320dfc5e9915117562f046d891bb00e212ec5cf8fa3127200521bfc6b706e20814364837d0c7a0dfc2fa860286ff17f403986c906e20dfc52d8053013e379c0908e648c070bdc36486b70c16180c13b85e8928314cc78849338eea25423adc201169d1b1639389408bfb2e2c5e0915317090cae7a4807685ff453c8cd8b5685ef0bfc17b8291065617f484b8ba886570cac2fecbd305fe0bdc14c8bb086570cac5c582cb17550cae17f82f705262ec217fc2f705fe0cac5d5829d17163a445c2432b85fe0bdc5e9829f17550bfe17f8bd305ee0a4461e804712660a945c042ff85ee0a4461e914c85ef2e1417b875b17150bde5c88b8516320bdc34282eb16862eac71988390fde0bfc7708bd285ff0cac58c8b9105d60bdc1bd86c506fa0bfc35b83710d421c145ee86ff15b50cae5c88b190d0a0bdc5c282eb16862eac7198d51114620e43f784c5187e00c41bd86c506fa0bfc35b837106562d4c5e986a10e0a17f25a9c073068a0d0c31e8fa11b060b5c0a19092968718b48a88277187a2f4c1a382bb0bae005432288a3115a35443f88289051600141da8f5900f62e7c5e39145172d2c663628bd8958b16a47fb4ac18bba3b2a303cc8d1a7117f62fe860715b6194c58c4abf85c213147bf42f797621b145ec82f704d21a145c882e1098a3dfc18a800110862e145e087e922a601dc5c54ab5883208621a3c03920c10bde5d882f70d8a2e141a386a485ef2ec436286a50d8a2f6436286bf0d6e0df41bd837105be0bdc55a8ac10ca62afc2fd8205158924ce3b682bd066643621cdcd37073622ca362cb850d8a1d6e8a98bc08d8b2e445e086c50d0a2e145c5837d06f60c0417a82dd068a21bc5d580391b6201c44968933173e0ed400a82c917a632345a146c5970a1d6c5d88b8b17a618ac1b886b70d3e1c145e9868519361b145d54b439a6e228c45687f31aa21fc48db8f4e96670b7469b903b06291d6e34e8bb0868f0d1c1a1826904da2eac01c8c6b04a11b165ee8bd30d8a1adc1a28343187a0aec195875b002a1cb437f8b3316860f3c5a94a5b8d9237ec6f34a5985ba2e42168c2d10ffb061c3ec461f8bc61ff230ec05100cd186630c8a5b0c3a2a7a30cc61f0c322962722c05b005538c62a391349877011c2474ad799aa0a746254555951e2a542aa8aa08d7b1af427b4a9b829646ca186c299061901fe01a807e8c1300bc304401784ee005a54cc0351e59295e14b830c94ab00d404340178072005c0334615a20231ca304c1671df2391406846018c12180454d46098c1229542fd8a568c13182430a8a988f871f0c2414a9d95ae2a7230bcc3b0c2e38c261dca9b0c3e29524ddc015052a30ea309c9bf0c2626ea7eec4b90ae138762618e289b530a8470e44a180ae132c2504b77898a18941d34b71854a22f25b7cda900292b56866849b0996121a569c6f50dee1f2a305c60b15aa181c30f8ad295af181c30f8a568c172b545bb860b15ad2a7652d860b153918460ce909b0329180e308860316de18645b846038c0e180c5b946118bfa183c3098b768c032a742ff8a5a8a0b14143088b730c022dc2708c2b90e6a423a6e8cd81091d09160358e111ba209127e8c1451cd7068c46490ee9b8345ec8df498b9a52206c47549898c7612f24c2c5331b8240924c1c5b10e56409244dc2d11fd11936676864d1e851c6e0d68e6b1fba23aa381c4c3113516263818d590dba19622c2c1ad0ca114764c7851d0c26262228ec98f0e36147447085110a52148c30f8607130a259c4c38977131636047f785890b0a19ac25e451d8a3a260a38dc98d0c32263a11cc71b0efd08ce11c8005046536461da9079043a364477d4d7d89ea3d0a358c6b11af93a062e8822a8b1b16347404ad1875208124abc91b03c6255a4a4c62b043a19244a4828c959b3ba419d46018c0a2b42282c5050c022b3c2fd8ad28c0318543048b6e8a0b186c300860d1599)) (q (ReplayFast.packedGroup 6 0x1d047d4433785760cda85bc2c30e863b9a68fc5631a3d428614d8946a137175c825c62b0536412a76cc2db11a9381e16e8136895705f405e8ed8826f0ed429a81b31c0e1fd44068833213604da11ac6b30929004e00984ab225208d2379cdb90a66004400786f2a137003c14350978e460f22257c011095d422e1a889d4a0d71ffc4138dc8a097412c8aa488d911a41264ee80cca077203c09750338e9e40ea818c6f921913cb61608f2ca05b0a6c8aa44dd8a7a13a426e4ed38a763b4a75eced109e2063c75e8d3e9fcf115c18c4d3b82d634ea7d9c0a112f13ea612a8253044e1bbc3664f9f816a452a7bec6ef073e0daa131c2631ad539be4ee90489c0b381424246358c6a12f26d7c0710a963a8a120c6eb1b5d07360c78ed100de150407b41018b8627ba07bc0b5007a39c409d8e89039a15ac07b81011002090407340d199ea169467b40cd81a2000c0664d85a30646020fcc1790a8202d474c8e8911fe35b401e8e6f0ae616440fc856b221a0732125c39f04963612793c26d17f93ade20080e28fc70e4475b473787ce1cda39cc4750fa90d6639c87e306b136861bb8da098df052463747378db21b8c3f18736993b327400a4ef582f6451a777cf9f0b853bb60fd806890eb0ed464a45518aa221d276dc6f50dee1f3275cc2df05d6316275bc3e706b120a6019882887ef055c1fb4e0b8572382a048c14701213a9614a8eee818f062c0634a5782c2295a35bc69f0d6d38a61618fa88e2316e475b42cb85961c4256ac05315a90f7e1f583de96ff1e6c5bf4689805e1a2202bc4cb00ad387621f908a90530acc41443f79aa20fda705c02f218137c601790a099e70b147524b7f8d0a2dfa55cc15d1571165e2dc85968d130ae43444c298dea41aa576c16320592a361538f26950f06cc6474a6b831615ca532c43b21bd12061ba84808dc70e443714989901a20cc86a47b3876a04ca341c6f9070a0e2437b86828b9f003c1184091801e002c69487f3012111162a2898887d300ec2a184851dda123a0a8cc23183205446224349951a0f3c1f38a86822b045c08a85bb18510bee5768cf307d229945358e0a822b045c08a811d00760d2426484cd090a123c61480ff09de135c05f8173037e42940ed84251b0e1ecc22285cd05f6422c10a80610c150d261a48025022e045401d8485091e30a427784d70a7612f405f88f10b9e05cc7f34c298076121424786eb1837135c27b4b0782ca447a57ec0710a82391a572c171037e3bd24dece67137902460d1809095c714048c085028a4f149c614815f02c6056c60d4679982e35ac33c4ab7956e2b8c57e879315f52b8e3cc87ab160d2ade57f8b030f2a2be2188cae5156e0c445714db1a1261242076c131075a03b26aac3810eee17ca638c2f311a9253e261852d129d30b634582b1157e0b840008d54982b037c68a452798e230a460a81691859146628c851b0a4e2bd263ec2a5190d31061528cbc8f6b40fc014905a85f71ed417d4c29985231f452b8c40985331c46144da586ea34aa1d2c56d08c9091601b824486470e94191847e9b3f0e74205847e9aef14ec2b94019804a00640734d258ae6049a41dc3a91075099e37c8267071930d62309030982f19e4133867e95e3179432d4a5782ba058c60b428985620b74714862b000a00041448d2511651dbe1868a570ede30d204bc535012d2bb65768af096b709b46ab48cb9a7e35d46fb88ca87c30b248384259859209620f0cb6316ca1e8c5a24067829a019c5f840c78b7e3eca033c14d1b62059400a903302b2323c0a1806719563cac23a874f0b7e031c720853f03c20f843e786e10262081420e837307950f86720853f201e3cac23a874f0b7e3b6c6dd8213083a2b9c16480f883c31a6c5ad40c788ea1d3c2df8c95194e0f840f087cf0eea329401780c683c33cac23a85bf0dc2356c10282131d6e07825adc5bf0faa42dc4a286e10eab084c0f0820487c311d43a785bf0d4a1f543e890b70262084c20e844b1b3d019e0a68db1192a059400a8ba1173e40cc0ac8c8f005e050c3c480670a7616ec8078ca71e9e1a5c3f784370d561bfc01d81db0ae241d4393875509d2257478b8f7d1951031e70e8c5280cf053465285ab0f1236c464a8165002a40cc34c86ff007641d40338757194e1aac1588b6315fe159c20b8b5b018e2cba033d0330f1205340a18159191e36c401d90750dfe325434c8ba1173e019c1f08ca109623f4c26585731b4a158a1f0cca50f1232a4354907d1be1019e819814d028605646478165002a36c437f8c950d3203046508789007641d402984b10ae60f84033820900d10f8624287891f5e108c20e824907860f846bb8fe31c8e1aa26d8c165002a40cc0ac814d191e2e845cf81431d7232841398db09d7300ec238809f17422e7c2dd8215038621c26d8c03b013e014c6fd808b1fc6045425a8eb889633f4c27484ef090a014c01d84b1097214fc24c8db115861b3283acd5918a21252819c167029a328a80bc7f30c4a216c0068d4a9aaf0b746ab4fe79b9640ca24cc6fb0df2126264ccfe7202d2c2634e8ee6960b17b483a4aef9b9632622b5c37706e607320ffc1ff0ad52bb65828aef0f162bb2582c7970f222c12578cb0915e21e8c58340e9a19603a2201c04509e2100a849ceaf1dc541860c68f76a07714ec2dc85970add) (ReplayFast.packedGroup 6 0x333462f8c43002a328465a8b6f006201ec3f787e7107234a4880424b9d2200641258b5705860d740bb8ccd188632d467a829d0b6605845338e510b850d761258b5700e23a4400c8ccd1886320465a8cf5053a16cc78d91250a563b8c67b424b9d220064319824b0176333462f8c43002a32d4018815f00f61f9c3f6888310423534741836f19ea034467b81ad0986154c2838ff6817702ec61882a119910c0e2838ac484973a4400c8ccd017618cc62f8c43190232d481491dd00f61fb41b7882115be33da05dc29d1055006605d806d1d22092c8a98018849702ec7258143006a447c8b4806d2322333400a8ca119ea32041a880af0066139c40741d590ae24ba05dc0bb0496014c2658fd31a2e12c4701805709322bf42748e4706ba07bc8079095059e075417a8c9706e20bdc5d8827d060507563a08633059e3b9c338872503aa215c4578f9686bb0d1c139424b817600ec1258cdd199a317c6218bc1178a09b431890db0d3616fc3a585e32356123a125c0bb007618cc34e809f068e3e8c1258a8d199a2f1400a8c81110e0d4467e907513ad02ee05d835d00a63f4c2428e0300ae178c26984f70032045c1b8827d23310e7e02b81ef9b02466413e83770a0100662428fd300a6380c2ef84cb0932090426980570076049c08b8de9233209f41bb839f0a0236c4757877b03de00621aec0bb19ba333462f8c4319ea00c415480770fda3534136803b06ba33dc7288ca10a660554317863199fa1a646ab462f899a18cc34d87750cf21b1424a435d806201dc3f68d4d0fde20b43f38bc51782443c640811711ea05ac0aa80151942439405a834b06ba377c118821b1bb60ffa19cc2931ef509ee04588fb00ae34f205dc69d013e0d1c19c8cf5199a2efc5e18c5f18862f14018821d053a09ec7288ca10c5e0b0c47380ba8c5f055403b87e71a521fbc41c8633002a0ed46d48f67051a04cc16d82e305ce02cc058862f0c62067c8af86fd12aa162447c427b868e0ce4666803119ea0a7403b87ed1a9a1f9c5e28cf704f6449400a8c8102d623d646485531fe6328219cc4cb093209ca13dc09f068e18cc71480bb0b82199447a40bb813e1a74161865f0672401c45382f104f63a0405d4acd85e61ddc2358acca1f30ecc4814eb58c66133475a84bc9cdf38f4629424b822e34fc27881851bb2092c0754e3984f6092c71c849481770bcc01d8e771d16376c05d802a951b0db437785e31e6520a61a88b07105239bc3f5480380660d445468803019d03c649d80f09e1f14cc0aa8f0e947f0ed487c8a3e8abb1574604502b8b5e40aa8eec031005e31da8edc157184515d61b686ef0ea215d28ecc82111d52a1e0d68a86a3af019c0a98c6ca17b00bc85e50fb8dfe31a27d5c2cf22d503c601d8117030a43ec2788d3f09fe03c24c2c15513090ff61a8807b1f560ff28eac4831345474e5cd8b990d99474671e8c94a39f070c41f4fd7830e005273ac5a71899203e067880f1ecd25563198e7512aa424c2228fd71e6541ae724916701053f7e88f80a71fbd16d622f85b5168922ce83588b28d8b1b1432c4edf82c23b7a05bc0b7016a15321ffc07107fd37263ff88271b9122e645c867ca39b19e432c51cb80e23a3425e4fe78d323f9a843c015216e421c65749ad99fe05a4642460d9356269c30689ac94bb050c03e91cb14b91d765ff826d17f11b9e7a186590dce3bcc3ae51cb933e0f6c4d051c9852a337a351c0c70d453bc603880b506020dfc02382bb06c246ec84e85e11de1471e0aa8bf0a38b3e0c366838d077e1082440c4f111010cd613b8334a38713c486251bf86c2060c78f4b438fd220cc5a14335813e0cd2862c2bb218946ee82e8ecf20313b4e08b8ed2a367045c81c50c59ebe06441b090c4a1b71a6c86d508d8a66423279ac4e91c2d3a9e00d8f348c6f18dc75348878e9616fc23e87d10eee4472380c4e509c2221a37ec7010dfa096a497c3b5125d33be3a585bf18ea2b4c677865ca35713a474587710f961f448cdc47b040933ae7748ceaa21316fc88440f18bc6177c078518f993215d2484c9091bb50ce61618338a2f70d440b280cc843f087c11b4ed39da621cc0c290fb0382140a8abc73522ae1eea3a3c7470cb145861d98efa92ab18cc4aa51178bae445a835c7f905ba45da2e7c843104e173c835515982de02743ec49d78dfe275a8aac19f21a945366c58eb0a2970a548804933888a24ca89ac6310c5e096a894c1871eed37260198169054e0d442e782a706a2372288fc187228d0b4604c82d0a22b1bb47a1430b843a00cc05783b51ece0d44409882d107208c4185828685a30b446b3510d8132020a880c1a3076a052409942c1858206347f4411983760462222c4cd088943be10d802a8d971b2c89641c787160e140e385a0a1bf20344198132a1b718cc71540818136020286cc455208142de85b8ce708b200521b2c39d06c93f0e31582a309213c8e07b8fe89b87003c88a44918e6a0104805849109be175c6e1912c82f73f0c0bd915892031cd44804b2182ea02d45904d7d899a3c8c47843999e8635f41cc4ec380363b0a865c5c712e143261a884e72183043c0664935806624d285bc45523552fbe0b1814b17dd242e1a8890a8cbf1a7485b4587807609dc32f44b38b0e0f042594fa98576436a32fc2bf1c2e17942748ced0cbe))) (q (q (ReplayFast.packedGroup 6 0x3d0c34d8655016e19942e084f715961bbc1f98ac68733007c180837f00de132c1628b091de6391c1cc8429003e0c041bf82c5114e132c319869d1e4201bc7468e4689ab0a54703425f80de391c265915d0c661a741628b091e4245ac12f85ed2359129e39183c48047008c1144499803e0b3400c80411fbe18cc03784cd097a150c34e88a71e42187a1fdc06f1c8e132c8b982cd0c661a7432f8b091e4246b43a985ed07f61b321ccc63300de133425e84450d3a0b14790839887b300f404391671aa50e6675a865b1b3631d21bbcd671fd205bc05340b78ca63d0c33285c109ee1bbc24c807d14a62a4c1178a7c804701bc72384cb0c6605d446083d909ea1a0c3298e2f016e17b40119062816f01042a4854b0a8e0e6405b8a43061e0ddc57143d9807a05d40434229899618cc790806f1c8e472c373822907b112664e989a5045e27b2114c4cb0bda175411488b8885315341fdc4d52015007e00c801f17f10dc600c8c06803f006400f8c06869b1e242e0401f8032007c5f040b18b3e306200fc0b10032007c5ab87570eba09fc05188e51c8e0d341548bb506a50d365ab84cb0c661a0c1a6837b06fa0dfc52c82f513390d364728e470a7a14fc8ae8757135e2d5c0188afd0c662fc4745859f21b61964342834d00ce431c6ab8c78869b266c03d89770fce103c2b2834d13461ea44d2435385222ea464c401f806202c400c80150566007c3ae827f06e20cac0a9807b0fde1f9c3368bff1fce3eac1a6cc691192342a195cafd17e1007e00a80b115fa132c00c863306021a741bf8f21003e0acc0188be717e2302c0a9832a816300645f08019016209fc3ae86330062028c1a9834d18122ffc5f38bf1055205548b2899b12ee1fbc20c882d1962355c2eb8e1e86a718cc2658019016209fc3ae80a311ca12f45c28b8917fe2f9c8e583530d0a355a1a9c9a70c6626ac30686590bf21b7424c89a8869b02c400c827f01461d7414e82cf133502ce1e783d5133e44ac4d740b1816200645f040b180320a746048be70062132c319869d1e420c041bf80770fde1f9c41688391a52129c605836f17e205541a685d72126449c135826f043a08dc0588015058642ac4738907126230442c480a10406080430d916e816308745f88b83170e00c41a98dab1ece36a414680b101660b9c89a434d82aa00c403b87ed1a9a1f9c69487ef10d220e45c18b870d3a0c0431988a70cb20b0c39380151ece36a41fd83b5204a440405882e3069a0fe42d88428894f1fb46a687e71812129c8788bf0894f302426586330d3a3c84180837f2396229c32c82c30e4e00540b5855c893317b471743d9a3961d1c7174371a2ba0b3c493401f96ae1a74319915d0a760f6424c801f1f4e178c2ef83710e8241ba24cc3d922ba007c29d84cb0c663c8475d867d0ef617b41b887510dd615bc2c58e0287b34574013801f099618cc79086590ea21d048d883718d9a13ec70142618dfe16242e08b628177113c859401981760984253801883971bfc6264019839602ec1308afd003218c45b741cb8932098428383711756072c61943718176098400c8631017609842838afd00a600642cf881b1c0606541b88fcb07b1206e00a826122ba126405d8afd0032167c0e58a8d032a242c60c45078176098400c85070c632d5c052827a8a0f02ec1308afd00a600647e9859f09d2380c0ca830f07b1126605d82610932129e03784b11c8d126600c80bb1746098457e84990a0e2dba24cc019195a2e8c05d826115fa167c258850718e62a340ca8e47121600521cfc1a3153601f45544261817609848a9839e868f052c0d184c30b521bf482c42618c6202ec029801900761264283837f068e296489180a504c223a224cc0bb1fa6014c70184d30996126402b8485003230740cc83d91f3a360440d80a5094d206e34e83470c32187c03088e087b3005405d84cb0932014c70184850bbe3f4c01d8019011646640528e39064a0cbc1a38b0907b21c6412046318176132c3198630901f043c30443038fda353441087e7110605840d684c3060621da318c07100a6448c31884bc8dfb207440d880d0fe623121cfc06f006a0e7c26584991b610e7e319806f1be63a440298fd309aa0e7c7014631890a126474641cb8176132c57e80190a76071c8ae8fd3090a167c28384ef09d2177c0e581950d9a18c447046c5801234b233cc2dd177918c605287410ef61a74584831b1d7511fe01b847e8c5f168c3e845078176132c02980191fa612142ef8e0300ae1264120865f014a022c253cd3d11f511fe2e983fe86ef0ddc71d435d8b660c4e087860284630dd423f40bb803202ec1188ccd18be337465a82dd062632841ae8c43006a45cc8bf8cfd19ea117c2db8fb686bb09b416e82930c66051c6ab8d210d0a1a6467b8cfd099a1dd43a691cc862709b416e8293050e310c0188d570d0a1a6467e874d0c660dbc32c8cf70bae06b42618cb11a920252143c0351de908c605d801906ba333462f801519ba32d422a826d043a0b74189884310821fa4406882710661fcc88082871c1e46dc65083b3094e08c47aa809506a2310c0cf8fcd19010d761ae8cc3052a33221aec29b0029092e16e81ad1f2102ee00c8e91049602ec5ab82c3199a310c6508cb519ea00c40aa85b30a66128c3938b088177092c74880190176) (ReplayFast.packedGroup 6 0x472400a43718f1200641b8801508ae11221b8c2c90d05097e3c480191272097c581426180321e2411f863119ca340c3268371072e312c1308371003233943c486311ace3fa43738cbf0cd2104c2da4397803219343c4829715f20986327826086e30064318870a847f0dc411f8e911c4201046e083970ada402a1cbc789003210841cb876707750e5e00c8c0e847f00643c4837112be0e5c11f87670b5600641ddc68d0d8508fe00c8c4b0b561d5c00a872706020dfc00c823f197e11640af83bb05220afc32b8cd51a7e00c41fe8c88877700645ed8757002a1d441dd8cd505662adc6c48ae88777179479a8cf0847f1d5c00a8019113e0f7c66a8d89056608fc1948ab6872f00643c483970ece1a343a9439780321e241b8895f1896340c326852d077600646818bdb0e4e1e241f58cbf02c2128c018802f19aa322412c839687d71e2400c83df1b1211c455b8015072e0acc66a43df80320f7c04f8c0e86e30c041bf878900321a741628e210cba0dc42d78421174a12da1b8c6610bc61e2449c837107d61c141eb43718cc2178c3c489390d920dc438286f08d3b006434e87670e461dfe2d586c28ea7199436147238d1a1a72364c789127219841b88b6d0bc61e7c3828b6a8d3b1a742d580190d92198457c85e515ad1a7600c8bdb06020dfc3c487230e8e33b4628865d0b56078483e869c8e8f3d3480a47238032312c681864d0a5a1c8c1ddc2c3057e005466a803107751c8e3c48019127219841b885e50bc61c1456b8ab68e3b12142758fd28e2b1c6409e46e78032026444f827f15923c9c60043f18f122d9436183eb0f161b9c5b140b3816608341f8470b8f122d9436183eb0f16358c5b146f18f1a1e4c5b446e790761c142f190148d871e245b3907d12be1b0a1f5c78907d51b263c489ef06520fae1f586c39dee078234ec371065227d43c689f286e30dc44948b488d370b7c14b8b43123919fe15087b2859b0b745874085810a064c1668a55014d19a624190b71689120605289ee88930c0416f866908922d44240867e8d07333c16f84408cff0c0416f8ffb163d19f680f8535194519ee38580b28cd32c7c83e8b0e888318b42208f848cbf0be44e7465985f229da220c8b70cd10eee397844084fb09fc3ae89aa847300641cc80b30776028c3c282390efe0e041b986590d861c74695827d097a133c8cc830f21990e5e70b8af10e2a0e5a32dc51f147102de3d880b70cb61ebc3ce8b7a8cb702dc3d88b510f2a2d3209fc171027d19560b8813c8c9b340c2d38d088c67276c4fc83db13a918c6346869919c9186e6af802b1b1e1c92253c4a7111e215a11fc61b047e27dc3ca89fa8c3727d44f8879313dd0dde83d8376868f14cc1a34587a2a2161a255c53d09550fa629d83e886e31e9c1b84259973a0962120c6fb04810d9631d83648c1b1a7c7da45f980e23e7a17dc42305f5162676d91328087010c364456f85322cca186c63d0619005e01c8016867f0e4419f44b7896e193204bc299012d159614f89488abb01c4490454d853e3642283c3890a0d150e67a91251901141e1c282f52061126641281ce888305ac25144298786110433d4201840208342b9434394ca0d0a12fc29704bd10862148421220632ea1d8ca8721d231521adc4cb00a60d1402b87db00d1047613c835b08de04741d84285850a2cfa1ebcb6307ae2d921ccc39909321e9c3d689fc8933279c3cf89e8885344ec66044218b5e169c65c43fb99be169c67043f382621f321f8c9f713f61e2c4fc43eb96ce2d943c88b4487bf278c4f7879b13e908fe3d5879913fd04162658053068a00e40348e03047e041482f40d781ae006a1ecc9e513b60f544fc401b8036414a1ebc78b16cd0e761958014873327e44fb87a313c90df66d090fe86730ce459b8b2907b62d3a00fc057003d0dee26d802a86ef23347dd885683c307841bb8b690f5a2d221bbc7a70f4a1e7c5a343718f1a1e945a54349869229e454083d514f50d962a2906e868b1bec8104019913e00621a1cc1705ea19fa19ccb2316620f3c5a042ff85fe0052195c32b188a05a460c432b82d6059464142ff9a26476c622425f988a39d462342298eea16f43e940b78f6235e45b187971689008e0118a3b07be2cac1eb8b3a8167453c17f8b7d16fe1e7c5aa405587e20fac5934023889e2c9451d401fa0220154701401986e2007c011806f1c8e14fc319900500320fd416681930eae438c05983cb01660dcc21c8809084502ce210841f073a202200cc0230c66132c00f8229003201bc72386830b3e005429e853f0166462c195814f173102ce0118633003e08a400c806f1c8e40142cf9097002a02dc05380b31acd02de00f8023045200643ae827f031229441da832a816700543ae827f014e02dc4bb89a10e9602cc52e8365134508a6180837f04bd008e00f8019170a008c020849907f63f7a011c01917ce30245fc801f00de391c00a8041073209fc3ae8bff054e008c5f8815704522fac6e4884306160ce2114c01507b2425c6d58228804700641cc875d04fe008c5fc4229934201f452840b7814e421c8ea4023803e00641bb829100de391c2a3801500460d0c1a2837b06fa0dfc52c86f117222f3417a804909862e9c55e83cf1575008e31984cb003e00641bb868300de391c2a4854b0a8e005474582290046)) (q (ReplayFast.packedGroup 6 0x25ca102c061014d04061a68061014e1e32030c69501520d3403084850bae077c06e82050b86040462a8cb9098614b42d289531d5908162428053008201bc2cf86f10c3a090c124802b233210245c090cd1c063692080c5c30b5a09f414882c70202005463084c30b55077e7e984851ace23ec3c284ea80c302a4020834d20163f3c03087d91ace1e344f5856d0ad2064c74a89ef002a15f42bd899913f6331c22586331b3e0f62030ccb50082402c3cb86f10c3a01f427884ef1ad232040308f890492005422a815b0c322b4454540619ad20104378861d00fa13bc7e785e90b9a01843058f9d040a3b0c2b583a90ec60ec45278a1703be2ab2030cd6900c21b7c327810f0a23144452247978b8633d42d689530a5a317c26181ad205e2abc00a81c922da33342ee8eac8f2306b481745ab8b5631823c6c5c30f1a27ba30ecf8707620724555427d85322be2080c2c700fa00540b18a9481530d3430e80a90d2a09f408084f1023e25cc38b8bf484fb02a461d827c82031e34080461d8c3a1e4c34a87908f2b3b043a94793890a3f4c052853d09d51e461a684818b8612043c6c5ad0b4a32e23c2c24904f51876603834d0c3a3f4c62182b109e2137c65a8c810b5a300c0178159021e1f9c3f587ed1a5227744108781019623ac86c8ca10156067c89e461d869a170c0528cf50b4a1a544f742639ad6098c30e477f82b628123b0c291055e3f5c7f44101815204023a9c52d1dbd1d463608be68e470a246304717821e2faa385c1c90762265a382c56b1f311bc614882af15320052373c6c1189d1b560b288288d93003c6a146c189860a2234ec6df09091a6e627912518c11a364b182888d0731142738c188c9f28f42948b5e8c9b03e47be80688bff0aac1588c328bfb307c58245b5849212122d7c1a320a116ae22a862b05ba22cc6d9800b217e210a2d3ce0900a61bac7018daf00a6360426d83ee8b27029438e453d8076014c045859f0947164c7014459856209b472b4233a12220bc11943f19f1641fc86c43df9b8640221cbc68b0c4a0b842628c6b185a17fc333437185f22c521a6c34d1a0e342c1cb845906e20fc467080150d2a32ec1ef8c6288b334243128ce10d2a2f445e68c4705622d4c6688459002a128c65d85bf119632140b2802f0da201ec39387ef200220e47528ca48947005434a84550d3511666708c471a122d4c668869517a22f341d68c63014a0b8432f43ad8e9e37dc0238475018e3cac2df853f0a7a372c3ea8e09044e04c41d68256872f0d34670839706e2341c00a869518c60f7c65d83f180da302a1efc455055e18ac16e81ed062e218c0cf8843194a20cc87c903686e3338468386951f120dc21cbc34d19c2341c34a8d0b188e0f7c1cb8ce1188e318c00a8d0705621a545e88bcd07e216fc4658c8518061fbc210c8390cda0ac4315840505ba426448143f199c2311c68382b10d2a02944a143df9a0e3384623834d0d2a342c1ef839799a209b42ee839687bf302c631874f188e338434a83df014a11d42df83f087bf2f445e688f7051212fc67b84b11a3e3f4a1a6c3df06990fde3fa865087bf3384683869508420f7c36083f719a235fc13685dd159e379c13f43f79a0e338467f801508b2311c0208f251146198c34a84490e2e1c6416f83f7194a39c463182f9135a104c53b816f1975116631286950f750f7e683845907bd108667f8d070842116400a8ce10e6a198c34a82df05f22c7222ccd0719c2116466882ab0bba1a044518d511f09116667f8ce10d2a44a48b68cbb194a407c63181c90346247c32887fb0bf9108668383df988e338463184c505110d361a68cff19c2341c1ef8d07002a33fc34a84591976128c2108c468947341c00a86950946302a25bd0911092455a251c16b055e01e43f787ed086e3534848911722ad116600a8cff1a0e1a542098c6288931d842328df4882711541578b5d115a212c4a643fb8d2a3e3c3dd87ed095a35342d9890087bf1c9c670869507be334415585dd0c96228c6a88cd119c20aac31583fb1c1d0f7e3938ce10d2a0f7c8948c4718c61016158862b114a0b74833886c87bf338434a8cbb07be311c1588f8f0fde10dc452434d9a12342c1a68cff080a33846838695002a104c210cb5d11463544605919118c632941da86d2882733846838695002a0abc39a8db4880b341c67f80150e6a338434a8cbb02c62a841578b0105aa01f44fc434d9a0e338434a834d06e3334413685dd06e10d361a685a31a0e33fc67085c318160ff68948c4718c60a2467b84a500a63c6c7018c8508120fae08b91be869b33fc1a683eb08ea0fc460543fb85ba318a1f8c047179a33dc3e887770faa3bac1ad43eb9a0e0f7c6838ce1188e0ac465d8f8f0fda35343f7843702c208b434a8bcb179e34dc45286d50bb21ca42d98a9515f216cc1e6840f080a10545a28b3d165a1144371884d10c21f946e984e1208d0f7e670869522da32941638cbb18c6072414c81a315550eee2ee826d0d2a0e5e0188eca86e315bc631434d9a0e33442ee8ce104da0d341a08c46869b302c0378fe319ed097e1a6823f803208fc318825f04c31d9c3bf425f84be08fc2d5801919ca18c41f88757002a115c5a28d892235097e00c823f0c6209843b384c10d86169c3c4842107f60064318837112722c0c12f8041223e) (ReplayFast.packedGroup 6 0x16fc3a583b10e8e400400a84df19da019c6548e2b015e175c2f2880319a90b1e12182c708a6127e23b8cdc88a7006408b80e119b90b1e12182c708ee33dc12182c708ee114c67a447780763f4c24280530bc613dc2698281096a126a229d10f190110d67b882350be10b1e1218019022e038467b8243058e006408b842701c33f4c24291991c4e014c27685df11de127c07081ef870e07ba213c24518bd0d3662f82e110de3332163c0191a22340c29685a50032340c14b8bd917b60d341638ca90fce11da1a6cff109be13d42768e611c7e05ac00a874d20ba45c2122c2e1098a18b414b8b43117a1fd412242c798ce32a468190f11a11090e121806119c5090e16386c100c20d342138caf19ba2ffc2d68c5906fe167c63c810f086a090c3054435828605f47358c94884f1b041638061069a2ecc5d78caf19be31642d4852d009a06b400a8cdd0b86109c64a81c90e16052c1cf88c9155e1904784442782f645b4305404d898616a42968f51009a222431291b8809b06b42968f5102c6222444987f3110646e44118e59009602542c1862903d20134213843508a51b0616380610c3a2ffa35fc60f0c91187604c81df19b90ec679583b10dc211d43a7818b0b7e40047ce8754858f01841a682c717fe18746578c3719be0a943ca46bd856e1b241ee42c780c22ffc03082c719ce0d3423a86bd19be1d3c2df818b1e560ec427790011ab61d5235ecc3719ba19562d2852d1e3631e408b8c590c160fac81c80ab192a0a940d983dc858f018467382c7069918ce37c849e8c17121401d8fe31c0a12d48c442c78c160b1c5ff861d8f263372163cbff186e0a9400a85bf176a0dfc2cf8fd3090a31e462c84df09d2175c0178e250daa325466282c72001182e61b82a5002a337c29685a50779169e3438f588b030ac4601457d8072141c29ad05f06b514962878a908a2f3d143f3892287df16b41f7450da3b21fda26bce89200640e21f7c4c30a6a052437e905087370e6c451800b20c90c1e57c85250a1a145c5138af71b022bca122c0011a9501fe04c81170302091403f424380de01047e9828103be026424280531fd2090c1248307005646642048b811b4a433206cc05301b2037c1f744aba00a18e4265854100de3e246fb8ea315de12aa240cfef1a2d0d6636c8358868f1abc35e43079fa6121428385a6858f1cf470441d384da17748d741b5948214a45b14119a3361f2a03ace89023101861a6806100ea074c0da8cf9058e037205dc72701750b1e6068cf9197a01040378bd317ae12147e985e10bce31942d682811c120b1c29f8f890b3e3a8c00a8c871a1a43647338584858f319465e806f17a62f5c68084f720c200541a38ca702ea38bc791428180a6135c2698ad50055074e03a8061036a02640ef8cf8836b0184606407580c20d3403a81d319f206d46248cbd19a60aa4680875309be3f4c60641d380c201d4687834d03a6340467c8c4919a600c41548c0d0076167c25880531fa6321c0638c650c9a005416c816500f63d1c3f381731e8a329a0e9ccf9181a31246698e430fce220c63284c300a614b42d2910f190e04dc3478d0d1c06015c27c823d0b0206cc653413799a6312415485aa80eb018403a813719f206d63c98c0c826f01841a6807519f231246808cbd02c2120460680530d1e34342658e0309f21c0c632407580c2343c1a6813719f231245e98bd70d1e343426580751a0237dc31982d519b630340298d17090a3f4c6328e030bda13a412082dd0a022bbc3b8892d0706074a03ac68f1a1a3124606827100a6015c632910f190e08f465388c90fce01d403c8003060e371a09bc0611a1e0d340da8d0117ae2f4c2df88cb190e31243198015055a059463282d505ba29a409b8173194d06d6030834d036a33e2138c16b02ce055400a8c872366329a0dacc0d1892014c632910f190e045c8cc826904e208f4653815511922104077c2971ef5018634a860b058e01841a6861d0caa301c0c48df7225200543b0806f008e03bc6088b89170a2f9c2df82dd026e2fc42a08ed5200206ec274873d0a023a8c70482f905022c54589844f0afa07b2077c1891fd225840238d3f09e23af40da824f01de082446580211bc60d12140c5bf217645142a090011d323a8c014828104ae04c438983688cab182c030861d22520b1c1a68c090caa228c5f386b58a5a18ac4a7800d21a1195600a8b5d181118ce7948475075b16fc85d83ac85030a043c3461d858e0d343a88be08c171a54163875d17f22f9c2a1c5dd0add0b1e34a82c6877b05ac2a142c780c20b1c05f860a83eb02640ef40bf890a014c01d85e10bce18742cf84b11fa613a41de90cd1c06126c37c86bf1fde17cc27584b50d9a46641c3890d041207ec0fa80bf0e2a34921dec053081236041de91988c3b179c2f08053007618748668e0309363fbc2f984b523323f4c486811718351876029803b08120ef46e891988c1703742ff85ab840a3f8a163c061058e392c8c8809900da061c6b380150f060a442bdccf5095e32822b5c03b20161acc70245439eb634ea225c54318850f663848d3a877b0934124829912610ec62df874f0e710ea635a86c6858f0d3462f86c1188509f60de83bd0ca90816169893082031c8c62240a98dce3062030c69500c22fd40548061020208146b6811f0e2e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42e6258625028616f462281c108ea042c0a881159fc206fc08a90a2821713246098c4b098a045c71e82131846067c0e180950fea31ec085893683830bfc71e839c8373078c5c68b8b099a310c0e08df9171a2e2c0dc815083c73124621827906221c4423a8c131896131417086250d16132402985bd188a0d5c3418d1709360fa42f58eff0cce3e6c4588b11126e2c5458781e30aa22a0c29182470c8d0d5e60984c5022e38f40c18c231226084c63d819f07ed0c466098279189613141708c490d16310c26480150622311429d8eff062f014c01d8d17090a3e6c8bc8fef1dda29da188c6250d16014c79288a3110a231c333427998862e345c5827908ea08a44a287491ab602ea13cc2791892310c34a8df909922e345c581c1002a3124622868303361cd45478fb1154109e66218b8b171a06e608b80bb8eea014c2de91991c06015c77484fd0e0d007e163801f1a1e31a405d81b9191638f46558155127634120dcc171002a019c2c08ae50fde0ecc41c86d282e3054c0b28cab1c7a322a05dc2c7003e31a468782b117ba2f7c03c87ef0cda22d41cb8d11099a02ec0b880530d2a00ec68b8e030bda13ec0348c8b07d206e468285bb0316244462d8df28373139c0dc827d038620fc65585a3128106e6687869518d22f741ad80ef84d203ba034c117030601a45048d650a522a7a0b8c01f19f902ee00f8c691a1e0ac403c84210fdd007e00f80bb0c523432085cf9b1a2d02ee00f82c704f2042c05d8c6118ce1c4400a858306ed02ee163801f04f2042c05d82450e22340a05dc2b1002a02ec0a9816502e21a2c31282e1098a190404980011e9e21b43f783ed22ed05c66548e3d191102ee13c810b056216f403c87ef086e19b445a81710d160b8478b88bf01760c5a0b8c0790fd627742648d0302e232a42cf8c89005e02bc68b84851fa63fbc26f887b233105c626481bf02e640d446689148217132422c8c67062217c400a84750d162e3c5c982b10b7a15e40e880790fde1f9c3f587ed086e34a44ee8f171a721c9c39887290fa21f540b88c530a661494627802f09ce02bc6e28e011e36033c06584310726143c08581b909a2205c428886b0bb60d5a292c1170306084c5048a950b2a14920b8c54f1c7a05c42cc8a830aa9116622c816702aa181c1228ca88c0f38f41228c8888b30c4400a8475056216f403c87ef086e22d430384591e2e42d445f4459856201e43f589dd0622005423a85bd195214cc22c8c89005e139c78a44598562045c0c18213033e0f74055800f237e116466a460790722b941d986d286231324158816b0e6a01e43f787ed086e35347928311195214cc2af84df09ce322408b8d171e663fbc8cc4311856205ac03c87ef086e3c943f68d4d1c7a3224273869522ad09e613c8311002a1c4467a43118622181c2c1c15302ca160a10ac5bd037e3c140b9900101fe08543dc84248c0f319c1bbc2b10c0e01e2188c31102a60ddc49d90c286ef05946404311856201e43f788b5062109e61bb82788be3059c0aa85839cde313a1bbc37702ce05546508e3d19010dde2de82b100f211d42f88cfa86230e5c67d4279802a05ac158858300f1007e16385bd099a35f4188837717a63404439909519f200ec68b801f06b617b413c8e0486ef0c4416387750b7a1b1c1bb82c706221b1c2de8d7d099a1b845c88c61038321cc84a81c10076345c1ad85ed20be3812370c015058e0ac46fc84210fde01e48eb859f05fd108621080148d8f1b1c23a89450e9e33d2363c6c9002a0ac436380788d9300546fc91d705fe00dc76946c78fce34a43f788391bf233d4650915510e51b06158867d80f21fbc210c69508410c4616387750b7a19f4188837788ea08a44a28ee90e921b1a188c2c70cfa014c6fc87750b7a35f42668015055a1b045e98ca71c0613f402b870705aa0ddc77483b506211b06163867d00a61dd42de8d7d0d822e44701805709fa1c1c11489451dd21b74363cd5b23311b0600a87350d2a101233eccf91bf20ac433e8475128a1c9c650853302aa01e43f68d4d130a157c26f84e71902045c0c19077140119f6158854f1bf2005417f8c5f194201e43f788390af60b7448b464185c21a2c15687f50ff2078c3368f1707da0c5a314c24518c9160e2c18cfa8be31fbc45a84371e2e1c9c3e88765117e317a2c1c7ef086e3c9467c44c18c5a0b7c37942c784860b1c7258187028601b48b4910d2322006400a858303ea13022c1cce519c2331464a8c7910ea19f44ad44c1848600641638e4b030e005404c80351aa60a440369169221a4644185ca8d061646d4666430b9a0632246548cd50616422a229c0af1b710b1e163824300323134621871d01c217c423b40e1822e03821d8c5f10e390b1e12182c70b3e114c63c8ce717622ed401785bf0e960ec467787472002005414884df19da32540338e2b015e179466283511f49114e12182c70b3e114c6858bcd17a232142df874b07621d1c800801509be33b40338ca51c5602bc2eb85e510063342229c243058e114c2cf80190982160c2428e270e3a175c8ee868f0be231a466b82e1055209b47bf83150016385442145f1896216fc3a58e41040207ec6bd91988b070b1c12184530b3e2f046408c5f19fa0b842df874b19de400414880671a423282229c59f003234445ed8bd91912) (ReplayFast.packedGroup 6 0x540c581db0202044410680b307862b9c20e824f090904463c4857303c20d9c1eb41018e4e1e242d187a10f521e3c2b98b4d06ce2dea05bc01f0d2e02ec01d8789016241d46fb81010b3e12147e985d70bc213a405b82990c9622b43f881b90e8a474c6018b8b171a3e0a05bc4850bae12c434b8789002a0abc22b903d04d246640fd8209040e15cc6cb80b68203007c34b8c43080a317a05dc01f0f1202c405d803b186e337c39585b10d261bfc088810100c62de454f875f08320a9457f411182aa059c0b58c9518f246cc00a410182e23efc5b18203153d03ce6ae869d233102ee00f869701761e247ca8dee81871a5c0da89f680c7357445d8d651ab2018a05dc01f0f1202c408c80bb05321c9c34b8fbf036a2bfc2038419153e030c079811704122d8c2d88c830cca3114572806681e716d48cc40c3803e1e24058811901761c9c0da86971f7e0a6457f8f57169a117420c8a9f082e2cbc1e6822d03a233d406182090b622d8a061ca4501860d5442987e10222196c09380f3187102ee00f811901621e240dc872b178e2f246308cf50202014c25f84c3098a345c24d8cff1a0617bc27e857d01760dcc3be867a83731a5c3c481b8836b1a5c3c481b4837300ec0da8b791aba22ec7758d590b1d06d60e5840521f5046634b87890ebe00543968457169e046410681c10cca2d92058c2d10162007c6628c37056e06d434985aa836b02c466e41158dfe17745b940b1803e1a5c2ff820501623f8c62140b1803e1a5c08a80b0824f193c28985108163049c0da80b1188906d60da859f18ee477424285d71e9e41343f741b5824e17fc00f8697199e320c018811718c23d3c3f7866d116a1f741cb8d0306221012093c01f0372049c2ff8247003e16c434b87891aba072c5b1820913ed049e0dc80c1003e1a5c2ff854f0e561e2412386830b62310c060803b00a6022c8cc869d036a28e410181270c9a0bb47978b310186291a176ca8f152a3ee455042478d2e0b1c51284df0fde3ccc21b85d71c2506e62ff801f0372045c12341b98bfe007c0dc824798ee30642d883168373007c34b85ff040a3f8c00f86970bfe153c17687890e5600ec0dc8c430a9e16c418b8c93048e07f218bc72b0d2e00c4721886d0fde1fb425684371a9a156488b8e12862333d434b91990996345c13485eb063217743d1862085db1e2400a872d05b20bb2185caff0b461ebc3d08ab715d6387458042ed8ebe2c02163c1670e5628946f887ed095a433a13cc2dd20ad096e2d88df1095a3c6a0fecf5b130506e60c18e3d016a417433285c110021d645b241af823227e2054c0a9190905c6550820316c904663ad8aa0822b46142c040bb88de119c1c6400382aa0f7400186c4803f007c30e801f0176443401a911f002a026414a91692322006403681f50615042e24d8f7506f502ee00f80bb03ea33f205dc01f00da0b1c0fa8cf50132359c14887fd002a45a48c885bd00da01bc05d8c65194e321c05783b51b723d9c6868813099a1dd449988390686188c48140bb81321ff400a8e4b028607d48b4919100da00d439a8c8101763d0c2eb8ca10a66139c2af8891086e1a5484840bb802a1cd40a185bd09be0d1c0938465017614cc05791430abd02ee00a8c53173e1a5416e8115163a11b423d81fd063a19da00fc2c7003e02ec6738bb1176a16f40858ccb0e9613bc2748ced1c56177c74585890ee60462085c49f0032045c66e84c91a2e12148cc85df11dd02ee00f82c7017631340b88143021614ec7204171858e02ec62685bd171a2e2c00f8171201e14ec665874b002a390426f9001030a308c60c80af19da38ac2eb85e5100630ca0b8c2c70176007c00c8c43099206e423b41158fa21f5468d8131067102ee00f82c7022a050c05d900f0a7600547208170821707040a185bd0e9a11d43e887d50ee61de408581ae848f333c0aa8c92822b007c00c82c7017604546348d1105c21a3c67e84c91a2e121418b83811a55045680780150b7614ec00c8ccb0e9639045699001030a0ec46508c81005e43b4057802f09be1fbc3f5883913ba033c1a88ea500322f6466a8ced0bca38aa05dc01f003202ec63482451a2102ee00f80bb0229078e1228cfa81770b1c05d801f0e9a16f423a87d10ef21dcc3ea8e3d030606be0988f108177007c05d811588ee109c23b81ae81770b1c00f8019022e38f405d84c9022902ee00a8ca1035e33d405d82ad098106be00c8cfa8177131462f401f858e007c6738c370176078c66f81af0e2200520d7c15302ca06ba0f1c16702aa06be8e88c7881770b1c00f8ce7186e338c05d81af18b23394262862519ce16f4152892518f200bc75c88bc8363450424a41af98b233942628ce30c4a16f45d78bb319be337402984c903c611d41238c7909ce042c24d8c9509f202bc299802f098a189477c87e70fd61fb43f988d710b621e44ee8d4d036206bc245800d019e032c2af809307261b6439482ed04b5091e5da8bb1022e38f40c18c950426067c46b87e723323b8468e8cc483c7338c672801503c631e401785a683c713240dcc117022b345c8cc8fef0909042e2de811481772ed45d88cdd0b7a02ec02b81170fb60fa48e7401f858e007c6248c13189a16f40f181b918961a2c1708c4302161c4429d84c9028600544928c19029e308c0df88cf2069)) (q (ReplayFast.packedGroup 6 0x26f42c24023854a449200fc01f004604dc34280e1186e310c04b86a51896389c05b8485186630642eb826d0066211204bc0e1004604dc6218c13003e01940638053186e0bdc00c8e031892182c0548299188e102405883eb1846054404b40e1803e019401180e119ba031c09380e10046007c0328cdd018e337c17b8019020202a408840c78962031a088cce319ba008c32a8ce08203038466e80190c15038600f81010d4a227c00f806500460404352874d01c2403c88480c70b7e25942588c8119f62f1462f8cf71942019c1a982e11a41038600f81010d4a1a14070834d19f5040600f80650046006408080c70e2212c40b5410182020064011801f00ca11d401d82f70d0a06bc2de8df90eea06d4054c0a9022106d614b8c5f19f233d4650840502aa0b74393807909521f3c3f78269026210dc41c8c911a6d06be0118019003e040414b806508ea00ec342816b00a6132c7018d170ce206bc2048c631a0e33fc1f584050c560ff464287270aae168c22387cf0bae2a0c24941af8032007c011810102d6014c701829705ee02c420483eb0d36130c1448d01004a329a058c137007646cc22580531c0602c42048ddf06b504060d78019020213340da81b99a2e17b46f341b599f20eec66641af803215e4305816b98be1a3467c413781321ff2080c0191a0e0eec66840258366000a011c0150202008c080801f004a049e35280e188ee02de05b8484804b006408081f5004a005401d801f0d0a337c6718c370e6a0a940b580e118f200bc85e86d10fde1fb425684371a9a215432540e1804a005408081f5186e00646718c59003e015c032805305ee08f464a851701c23382080c02519b90386054860a81b3014c86689511fa502c60298e03081201c412684848153014c08b88ab09960d1470180570b7a347427e88950e0e12e42428fd301b2084a012c0a903ea007c3428015004602c46098c6101c2319c0128e2718ae3ae4437402583ea304c01d801f0d0a0092070c1f51826318401d801f0d0a0064012cc6502d60ab403c87ef0fda10dc6a681268047014c00f84b10b3e12147e984ef09d2009427580650d4a16fc713874b1c82194c2ef8a8d040207ec01188ab1b0e1a743e740259fa613a427784b100a600ec00f82f70996019468b83450b7e19ac2f686711d461b3401280270e7a1c9430d8fc50f9d02c605480530162006423b8485022e03842ef88ab099223bc68b40b1803e1a9400a80a903ea014c01d801f05ee1a1402b84cb1c0601941a28101026e02c46248d01190e443c68384fd1bf20fa477f811103360d6c49582d91e8e334a058c1af188a1a0c60c80b118660444623852d0b4a18ac05f411180a6380c26584fd07d23bfc08841af855e04dc33e4101803e02a402b81f500a61a1408b823d11560bfc13481af18920a5c03c87ef0cda040418a41af80a6045c4558269003e1a1424285d70add05c63dd84ad077902a600f80a90d4a019400a817100da1d2c2df900112ca320462182ad005e019c650807b0fde20e47528cfa82e3317c00a80a903c6310c8c89169190233ec65080af1b7233d2054c0a902e201b46214171803233e400a80a9003e1a1400c8783055e310c8c8857a826f050c725832a8153007c03281370b3e006467c801500e605c40b286c9015105c63608c5e826f33d400a829700e6007c342816b00f21fb46a6813722ae1eec39a84df095a0ef428d817109ce32020b8c019003e019408b82d50a321ef45154137803233e2093c16b096d046601786d48223014c2658345007214d2080c2dd18c9030e1a88165019101ae035919f1ffd02fe39a8b97209d02ee14c8cdb137502c6157835104da177411940698942102448640658d560064354406384da2b0200fc01f0f12018c00c806500d200ec0fa871d1c4e3f4c24280bb096241d427485df0bc600643188bb1176a1b3437f874112ba02c4264861e817701940318485003211dc05bc11701c24664059c4c9090101a60328063090a006400f87890c623f4c713871d03ea01a425880f30166403c2dd8015059e0a541858af88167006431880b10eae159c32b8015047e0c1c1568c4681631e24100823880d312142ef8e27003201a426484771a2e045c477919880d301a412f8c6280cb337462f8063113e018c00c801f0c6202c404c82f900c902c662182450032312c5ad8cd480d3006412f8cd1188e42c4684406599f60b8434889ce80c7018c67180b100c62f4c01d801f0f122f5c6328699016601942588df71fa641d427486ff12ba3a8c68682e105f22c6a032c0b3003e018c058869918ca07d4624805300761e24680827100ca16c40348c871e3600bc14b82dd094a12b445e40b3803e1a6405881f500c604da058c06319f101960318d01003e1e2400a875f0e5e115c0d7406380ca07d466e80b100ca0264036801f0f1244a43af803b00c61a5c00a872d0dfe2de2032c0b10076007c3c480bb1bee41d403280b30962167c7e984e91762007c61b8bb50d26316463c86ff005e25747518ce5098a189475c8b7081673374032c01f017602c405980b70e4e1cb400a818b03b61a5c05f87270e5a00540c581db00761e2483a86970202044408e89f70f1627ec1cc86f7087e082c5e08064816f007c01d878920ea030c059c01f0d2e02ec01d8789016241d405b87270e5a) (ReplayFast.packedGroup 6 0x315c00a85dd07ed0f4e1e9859f00823cb400a8bf9181a17741f98bea8623043c18843d3813600d46a982911d2a3cb43318015078a1314316828f1941053e0a78c4487330bac6a38ae0851f0524147400b84da1a3c155800b00022afa005c26d05c21a3c155800a829f053c03f420382b60d4410190a0859f074400a845502b625ec4e28da11a2904be00a81d118462dbc0d183b5025e0252109c75708e609941678212829f0744331839917c2053c0e8866304ee073c621414f83a2198c0a78399814a310c38e8be0829f053c5f04325a306167c192414f80762e2c5c68663029e167c2478c4309d233b41928741192d053e3058c42824716ec29d8173037606fc091407f829e30240a78cb9188a007c20c809f060201fc210414f829e30ac2cf8c5507a62fd46578cb50cc60ec4656824980a600d40378485039e1784124824d11de0e6486643d398e62fd4748809b084e32f20a7c59f085a35cc0c4806d0cc610cc01f8e491f12021c352801505f23ae45f3818900da2ffc5f58c0d0d1e00b453b8841029e41b45f8844f08ae0f4c1f28061161a2c2c75881bf1d6e3d72219c06d1ae602365ff83b117f1002e55f831500160234421442d988610c4216809f17c110c600f8be0885b2f84331871c80bf132402f442199be31146308cb919061db471087fd199e108468044278eda32b47838421802a17741f94393820e0daa149c293072510761b0849d0322471220cc0351ed10e162a0838483a7079440f80c881fb05dc07e408d904e074a00bc09b011a0af400b43df821e0f7a20bc4e7225d1016180837f006e070a1c2c17d0ae50bce01d8eeb05e50bc68c38ee484833b946c586231b463cca082c4cb1a2e17b40298e03007601bc6b4900b04820a042228d811f2e0412171c1431d1230720e1c09f08e246940c1811703860bc4219409385c6024a013c2bb004d0bde34f84710d6e08a417b87491ab50cd62658d170bda0cd21b5c1a32151009e0298e0301f6132c68b85ed05da167c6fb8fd302422bbc0138f8c866b014c6998de6841b014c70180fb0996345c2f682ed0b3e12c42428df71fa604841208aef1b020dcc6df863b0ef608342ce85670e490c5e566887085ef085423886b70b7a2ad2179c3af23310bc601089088433139c1a8810f036d06e626581b88337027c13b869f1bf211f42de8e0d1afa2b341788e8f0fb6066c10c42158d3e11f43ba85bd19d5047613b803b013e0cd418b82f305e241d408e90ae81c716fc07141cf8b3e3f4c24291990bc20b9a07cc2151e0a06fc17b871f01fe1092078c2c30eae403c238818b15ce108c16880f107160de41c286af039e46941b540f185861d5c2388ae70316108c16880f1060e13bc07c43759f5e3df479943339c6e0db42778f3286570cac17381efa3323fbc86681ef01b10c9624285df0e3a3f4c04f82e723320ccc192865c85cf00ec20282e71f9603ec1ba85f301b10b9e02990cd093634ac25a82e6865701bc2648ef3021612f4390832a81c705cc2a090011dae442c74c873d09d2038c7048ea681f311c40c58cb303b603e487e836a880b3dd462e8ad487fb0ff425a84c91b022b547c68b8087fb014c24d8f751f1a3f2a1f9c3f321410fde41b83f381b640b21f6c09b22710f2e7c783cb11790ec613683b087af3b0474343cb800a2eea173c375170104de77087ef107210dc3f382b70c56087425d8efb1bfe19241738136878b026c6b484eb2015037e6a8855a81ab014c264849b09f6345c0378d6920161bac7f784f71156037c06a8ea91fd10f0e02286ce877b17741cdc2dd073634da1ddd129014e3de21d8c21d05262ee21d6c06f22990e964e589d10bf627321cec2090a8a091a12ac48711de17cc12b825506ea1bbc164836887333b447c384da872f05f472481f887270b7c56e84410afe23721b3cd5106cd0a3e1da81a321be1fd466c800b00124444146412f8fea2034419828f025d0dee64f8bef17e50dde0a98bf086cf228c80d416b8c5605aa1b1c54b048d0c2e185912086b7019c5524357857242f21a9c5d70d010d3615c8bf6868f39740494345888a0d0e104824686730db427791148657402c0be90371aee09947638bb700423cea18ecd8b091d0c5e238869f07590c461a88a1e83eb106c3a281f51f050c2e6988836860f0b0c3ab818b231d0bde0df90a485db1bec31942d188c63fe41e084ef09d20dac1bc8e8b20e10b3e6dd8c210e9a107a138c4f1232905ae0a58533054605aa12fce0906c5091e2168e0909ea17f4767423f881214042a4813a826f1cc409b423d8fd220347a98ec88473177482542338c5a17d2109c2c30e9a1a841f98422840b178c102420d878a1c84253420b8c6e2b6c31a8ece841313b47314207813a1ff2102ce3f239505c615c81708407412441a42019e1a055485c41fb9de60e946bf8f4283eb0e141e541e385720ef20b5c16b1201078682388071cb5070634f8336836f0574446912c836b151c59040118a6618b441b829b1072004442e41af8a5a46e20b5c3b51029054615184ae826f1ca46e9848b09122192093c2db1c3503f61b087b5036e3a2411280fd0719044626b81b682032b64538807d138903863458f2505c222b44258db2818f345c029847e812f058c2d48096816f0ab41578c48816310e421e90128153151c8134097835a))) (q (q (ReplayFast.packedGroup 6 0x1fc03780170cc602f471e818117e2055c6d582f914de425c83d8e4f180d02f600a830103a201cc03f854f0cc62fac2738169030e2fc40df854702de04ec72482f9017a2fe4539835109ee1bbc536418797d6114c00a40d1802e02640248e2117fd01261688099002e034400a81871eee13146068bf90d1630f400985eb180e012476240d183a20264039807f002e303479288a3115222146a688bf0eca03445f583070992301a068ce3d17e214cc06843078e6a139c0b484170abe168c29585330b3a06fc5f842e38302226a168c099098a005c0e8807300fe2ffc008c8fd22b2081c15e8bf1002a00445fc409983a2008200bc1d100420b4404c8f63002e007a168c1d10042007c748916900da15aa0fdc06f03f504460bb8110856707443344273a29212aa122c047089103de0ba80f6846705a486441f585c6149a0a9c1530cfd07ce6ae8232820b454c08240618602018205dc3010175070e1fa8396827f152409f415189de2bba07bc07101ed03d61508a3e80eb05b403a40e383e63bba068c4c5202d016607a8058804309cc010801f00cf09145ff402181e2227c180837f04e603c401080d1181a019c0a88b891816038c29685a51de2070a0a8cbeb0046302a033c0671c7a038e26291c717e20bac1528151002a0aec23881832046106c52f87191f7903460108c0d004230240338d3f08c6175c2f080d1002a0aec238849d03ea408a068c2b91b560ddc5f8868105d64152033c18b17d5008602384c5013e37ec67c806719ea038c67b80d10a5a0a948928c811fb600841f581c3802a0f6415940e3978a33e40718c811c7a070c65080f982a20052071ccf90d0e027c01784e702ce169c00a82bb1bc23e842eb881880cf027c6fd8cf904ee198c6ec8c8100ce33dc1528e251942150407186a32159038e5e2801501c61a2467e4067813e37ec13b8dd9190200bc67c86870c4a198c29d85bb01f2328403382eb054a36a436880150e4e29aa0c5c625005e062a159c6250d0e0ae46de427381e210c46218dfd17c1004e2628398800f001c00941158e5604542ee8fbf16e903c60788c2b02ca32b2078c42d02ca03c46198273048a3312139cbf9022e027c0458ccc81e303c41398cad18e632e47b78c2a84e709cc046c01f011909ce078830106fe0acc18382d106b63dbc5cd8beb04e632021adcc09179209cc67a42d1860e0d6c33183a705a230348ce8420874f32048ce8cf886b72d4c680430788322fe2168c09f0e390ace5f0809f0cc61c7462142339176314407540f18b3e03c2109c2b3160e1fbc3f5882d13ba45ec24680c39b86030a0c5c4c5074d0596262823281e303c404680f117d60fcc0788bf906020dfc2a7807f17ea2e24331816503161d5c23883070586403c1098c210846107c6288c0b18220b443b386ff06b5059601880150566059487a442196a6321a1f9c0f117f2153c1f9807e818700c406143f3981a0adc2ee868111463544719434d869a2fea078c0f1003e198c052871d196903c6213843307e60c041bf866301e2153c03f830106fe108430584850bae32dc15b8681114635444a344218a8209f421043f38866109c2a7807f0876153c03f843d18e6005464683f2887b0ccc01d85410cc6027c0b98e410e3a41d400a8c8102e61504720816506a229fc37f8cfc8877182c00a8c8102ca10e2219c4270a9e01fc219830106fe198c21d80f18eae03c45d28325196903c604f871d01e110ee3058c810c16019c21cd10719f110ce213854f00fe10e40ca830106fe198c5d2801523ae31cc159910706a232f4199843314c2121432b83248873005404f86630e3a10ce1858ca0884f106465644218076381435d88708833027c331871d19990db615c807a817305f40e8801506da0fdc0ad835108aa02e453d43f782fa00541b6877e87a301fc085814e84633fec21d823086db0db437486ef20890a3e1478bf0865728ac51183d514410b16087877e820305f40e8810f02b6280c08080b9817243fa124c1ad1949042e0858083858a0744016866318b21a3c1248eb901050926331824918bd0b160168feb17cd00b601681d10cc60b1418082e10d1e020e053808305f21a944e742c5805a2ffc76e817d1f12005401684c5113e2fc4606862505460a3a140cbeb17e2302c08785ad1cd500b633181d104920a0434782e11f1200545e282cb19f236cc016884085033fac33181d104923372085c2c502160a0419583b117c90cae5f1828198ae3164136868f00820a048bf859f002a313c22a82a702b60d4401985cf06310a063058c5e82170b1402fc1d100be09fc331875d014e0be475c899c80bf0f44085805e83a7068c05781d28217010403781d10cc6042c8a48e8302fa15048c684e903de014c24282ed192e2b0c19541ef87623372085c04100de074433183f700a612147e982810b3e2b0c08582e7099207ba1fbc04122fe00541f2c4c519ba0b84347826d054e2ef41e9c1a319410f4602f860b067333740058cf880bf0ce4020917f00de33145d68bab199a00542cf918318ee017c0ad8cd1035a14342c243398c163332162c3d3058a0c467488be6858b3a440e882c51da2047c02091931e5a2fe419c80151fd2050c5f88beb0346043c0198351015e0c440e9900907a240ea1e9c3d317ce00d404d8f2d1d2a35b46328c53189e) (ReplayFast.packedGroup 6 0x198c0059061002a115410582130b3e340434782af1f2233d40d680d519fd084e0538d6d1811082e830801505c2001433185b302c6084c0ba86a50d1e1962005c20500e6015404c820b199e002c680420b800a003410580dd046b0ce4666421385c211540708fb7194d082e60680a701c235bc00a420580aa0014101c00d014a0b8433186a50d1e197a0efc14b02c2308a0dbc3d30ca106062e181c9132e03960d1824880ab0604096800500aa227c6624055836e00145ff8bb50b3e16cc1fa801502c607bc64a853303462ec400684c50cc60f9437e81df01aa3f4c58c8aed03d2170c0e48ce7089e2a6c1cf873b01ca015455941ef800a0034331817505f23ae40f78a7501aa170a0c0c12d030206de00280bc83030014671862517fe1314331854f0b66060483080150d4a058c39a8687036e32547e984df007d06de8308175016a2a8452d8244830300145ff80dd19b904b6002800d0cc62ffc052871d19b902f62cf8cde8133153c1e8401385f225b2002c0bd036e37dc023830106fe0014009809900e600345c480a103020afc2f28e171e6a07c467683e1023e1c5c0968be912cd06de05e830106fe0014009809900e600342628b89014230240c085b30bca385c60384df0c5a0bac743825d0796302c5f882a1099201c42a3801504163d2c08f87172195060600281811819062e2db85b31a09001600280bc830f01e40b2cd230d01001604c80050b66004c0068165031609dc01c84c50cc6389c8cc8bd7020e18b41758187194e0f2c1508485002a178477882e7091d062e0b28013013200140b082770072198c67c82bf0fae179470b8283069604c426f860101ca203c6404165800a004c0b28098830f068c742836a800b004c262818705d6389c0028d00830f09dc0068663039e060467c8bc50b0d060600984c505d600165bb82a5000a00041a3416585d62ddc15280051f923e3a09dc1590c2903461ed8358817b02f400980d1027606040c3816517f1061e02984850bbe061c2fc85d304560e1c06c4187802602640b28ccf192618b412e41818b3e03420b7c6ff156104ee00981651999034605e80130276034423b8c0917f23dbc5f540d18026477404c8073001a198c0ab811f17f21c5c0508beb02b2259c0b7817f1d4203420b7c01301322fc40d18f4882af0c041bf8fd300a6121427482ed1d161d04192413b980e004c09d8ccd19023dbc67a413b8076004c8ee830106fe02643318ccd091e121426f84e9027601c45e28c8119da0814745810f0426133c3a080150966410a09dc01301323204650810f1fda396a068c01520523cc205ec0bd0026026409d866301a2167c02981251eea17e40ab816519a5055e3128b53199e0974649413b802633345a98cf8817b004c068860b017904be4778fef0469049625a8fe2817b004c04c8c8102b202f2078c29d069903466068b5317f102f66668439190102660068bf5001a026465c80d1017a31cc65e8625002601cc07882770cc61a1c65a919902261eec06c8015090e435a068c01300e6389c07840bd801a32f40c580128133004c03980f104ee003433181cf196902362cf8d0080b316cc15a849080933bc481c838b06f2049200bc07100b20ffa009c01700260034262804917c22fd415e8ed105823fa4604801502ea2fc40d18dab05d63db469380948093003426286631fd630ac31682eb18863fac13b80532332044c06c84870bf244fc097403f8296068c7b99046802f005c009800d007e2fe45f08bf505820054262862d05362374147819f035a3b34605403f801a198c01f8e9101360b041e28f81002a32d42d98cf902d6328201fc30106fe153c006866301e230cc5c685b3007e0bac621918316321c7402482c31c521d0c2e381cb01e619741908b1680930bac31684c5002a04bc14d918111ba06b4623403f986631242ee868706ce2b82009c013009200340468be117ea2fac38b803f057a1db42d98021002a00345fa85b30e2e2fac08f854f0cc602646068e170bca1acc12a82eb017a0cbc18f8e23143a28bc1f18a2c817b179470b87d702621bbc1b485051ca63954518409982ba139c2d986250e6a105c0db86871f5a22441f18674811b3fac0468e27189102367f5800d185616cc60c82770072198c3438c43233201fc00a82bb07fa3f4a03fc4170e122d72024c07f029e3fac0858c088027005c006801317f22f845fa8beb0e2e16cc273802104060052010cbf502f6180c5f840138a9e004c74884771885004e01d800d0026026c1f68d53002a0a4401085b3013201240468c868133334c046c6250921012608784e70405008633183c51969004e0788c491866306401982eb20ae20d44ee8ab90012004a00bc3d1029e198c60483c519e9003600681d1002d003604c801f004200340248be118162ffc170808d1c9241ac0b78beb237a2fc204cc00d1c4210b2010c1d100fe005e03980208023198c130400d802e074404c807300fe0124008800d225200546058c0d0a5a169405e40bf8d0a3664030400d83a20264039807f009213146058c0d17f21a2c4a7800d052502f63458625226e02fa008c09900220744039807f0a9e01243318ce119c6169435282430d0e1e243b385c10d85004600b81d1013201cc03f84c500210126024809922fa005406882e10602026402481d100e6)) (q (ReplayFast.packedGroup 6 0x2840928d170372153c01d812f011902862d98c8106263282046c005014232a203bc049001602343058099018633d48ee82a500ee1fb44108ccd190217740ac8adf0c56111c67b8693206633f2061c60b23ba005481482b906da1fbc3f5882d13ba333464085dd07bd02360058049000a023415291dd1d921fb441087eb13ba1fbc41c81610b663334640810f09ce032c78d862b043a0a340f380ab0a560ecc7fa4099800a33ea046d1dd1d921fac4ee87ef107210dc0b080710076049402991871a2e126c04680570bda08ac015849701562ae463b85dd20ae406c16d86850d26457c645408d99123dd408784e71cda00aa024c00b06fe0124671806704ee0264653808d0b66031c67c80bd820e466204ccbd71de202644408d00813300146868bd71de200541508f8f0fce33e45eb807109963f541a28d0680cf182c67c4049801601240398067014a026464a80bd0b66031c66e81070115026603980a5025600dc05a8cdd00a623ec775823b049a0a94309406786fe09dc03380c30132034415280dd238633d206ec073002a2dbc03c87ef0fce20e469491011941034613b859f00a60bb48cc889d1946041c089814703460a9473b80790fde1f9c3f688391a5220840a9836b002a07040c5409980ce034415285b304ee3e3c04c87ed002a20846a682bb06c23d7c650836b208e041c26f8f4081a305842d98277006e014c26582ed2332015c701889d020e044c27c838d1cee30bc0638ca5054a08243be8f8f0fda20846a681e703d600340cf844f002a113415d83bf04bd031e0d1823d103a0daa061c06704ee0dfc06180c701a23bc48e18bc881a3220467a40c7816a01c413b80370b3e014c26582ed2332243444e85f9213a345c778810702260a94315821b002a0e3473b815f00f235143f787ed086e208406386bf1b05031e1d9872d07aa34140f28d551142067c22640c384ee16cc0b080c301320052061cef102ee1be437a8a9c813305840b8860f1c21019e13b8005013232a403380a1834600142d9823d19f620741c99198813300145ed8ef1002a017c033c59f1a05017e15c815f00ce01e2024c00b0092167c0608ccf00620adc77085dd0fde10dc41688390c5608741a0901b0c923bec11b826f0d261c3c068404982c23c6402f80c10fde1f9c3f6882d107220841528067002a02640dc8ccd02c216cc2ee908f0e561cc40248ca081330a9404b8ccd043a18ac77d81af076638c467b4097824a031a033c7ed1a9a003202fc0050c1633ea024c1611a5200c40d18f6d012207a41828236801b057c2d98e11222e44b2005c00b001a30341bf8bff0e2e01cc050811f11be00146078beb1712011c0ac859b12ce1fb4152882112d62b7c15d8c0b063a0672006c00b17fe303438b811f00e602845f58bf902b2166c2ee82b712ce1fbc3f5896b105a20e44ee80c3002a103c6f09057024e0d02005c37f00162ffc6068c07001a167c604400d800a303c31582a50b663e3c3f387ed035e20846a68c0b001a147c823912d17e2012400a400d97120dac5f880710689002e5ff8073014230345fc85dd054a00c4770821d0c560d043f78c9b04d210dc41688390d0a1a4c324823720ae3bec60883db05b644c400a4005800a002c0068bf500be227c1d88cac80bf32f434584c5040a1212002c00b001a001465740558b6605d40e183f5002a058c53a85c31d9a164402a403f9296367c073402d936a08c44d84013831e3e2429d8ecd016a157474c859107090006273815d021e39a400080968023436440f82328017002c0338073000a00343318011029e0b8400980991902227c02f8cf5021e16cc30182e1199a328434783f1050e0052008c0110016019c06e80e3005a320401f810b19e900fe2d984e7025a131467c862501c200fc00a916d194104b6002823481c70b84002800d0cc6004e053801281bb019c0028bff19ba00b633180dd005a0352008c00b00ce01cc00880e30132227c6408067000a017c67a84e70259053e0338073000a2ffc66e8099813211da008c005001a198c00882e1017e1a9403087890b6e17141b8412d99ea3204666812d19ed038e0338005001a029c08f871718161f642d681ad12e2038c4b44011800a00343318ce319c21a9412186870f121714008412d82ba00cc04bc10f0e35019e002800d0cc6029409682e1012e1c74033814f19ea3204017810f02b20be44b6897b059e05fc0db87f50fd207be14b807a80cf019c002800d014a198c09682e1012e1c7401d854f0b66082c21a85e505f227242e381ef0e9a0b2433087c5074907be2a78a57033a25ea04bc0a50cc6004e08f87170025023e87982fd07060dcc0904067800a080c096405587ea06d2005c00b00aa019c039889f0132023c1d88cce811f0fd400a816308aa0b842d9808f012e153c0f886630426035466681ef1941084e65281ef19a107c61fa8005001a3f641098bf106f616cc047406780aa002c3318005001a0294033814f03e21c742cf8cf483e330240f88d3f17f21d7413f82a90d1e26ac329899a80cf001400680a505c2198c033871d0416179470b84ed05f2092412c86f90dea0e92124c54f0b6627242e3801508aa058c4e2897b1b421f1c60a850313a225b428a89c6841733348d38c4280cf019c5f042058bae0e6a005c20500aa0b84002800d098a) (ReplayFast.packedGroup 6 0x25a201ac10f11be12f4337915a803b018434b89728013002400e806f009a33e200ec00b0602029429e8cf88013002c180800900ca038403784451dca133429d80351ad2123c00e918709d2071c5e08e0880cb002c004803501c2043c67b85ad0d2a03b47c3829101c5002618080a5007614f424784df1886043c01781590b020ac43f787e70fd620e43f989dd0196003c0048d2e803b01bc7728639088a452400e80731b16019428340ed9fa23282071c4c3035a0b741258bbd08aa09b400a8f8919990386037804c81bb115484240d19d36003c55c40738b72165c76a400b801601ca010c00519c900767a1817d1daa41142dc8e7f1eee375a005c021003a002c0258005013600d47f58d6d1e0e3d946a982911a1a3354644801519520ed410e810f015e38b2005c01d0016001462540bd832211cc3a790890ae61f44098853f0eee3c42040c191218a0d8415d908109e61ed4112811308390076010859f004202f406e809b1e0e005401a8d531eca02047f5806f19e60ccc07681c901ca038408780d101c6402c34f85690ada3e7456687d5064611e400e8b8081c703940e485c520ea33f42db816e81c3321c63b8c6d0a9a3212068cf07002a038c50580f31e861ac41d483c909fe283407080d1079e1f0450740f38d3e15a42b68acd10ae0382076cfeb00de0bc2070ca0b14360f6c50640dd817a047c1bf802100823cb400a80dd01c2369c14040e38b8a28542d685b71a1503860208f2d0e2e01bc7c38e95057a0c6c196903101c2132c802863902a23d0c73f904481c332041fb8ccc81bb00841bf853b099a03740e3917481bb01bc22280411e5a3e1c74a831b065a40c46c58f431daa41142dc8dd681a328645088509142502f605e837f00420344013c0270c1503460058c42817b002c5f04021804201ce095800b000a30dc6728bff19ba01360828fe28043002c010804d188a026c6b38cf319e90136010800b009a312404d8d6719e633e2026c021009a0fb400a85b31f85013600580210b6600146258073009a170c62381ad0986310c0298e0309f22b1444b891b017a3d4427684d9002a3ccc1d481111cca308c0ef81071cd502f6204803b0a020c3c081919901da3aac50a404d80e6002c5c68005189616cc1bf84cd009a09dc05e869f0396171c62180531a2e015c6fd839d233203cc44e85ed0ce219cc19681130b3a2c5c57d838d08860a1205ec00518962e342d980bd1886030e04982090c76091a05ecc4d0396171c395869316c63efc5b2404d8016001462584cd00e62e342d9837f186617746218d17230e17b40498c4d0396171c079804d0e562da41088b608127014c70184fd099a345c46a8c7104ce230c08d9198809b31340e585c70d2601346ac8b6280e7002c0028c4b0b660dfc60c810f02ba139c0498c47099a01cc13b8c4300a6345c8cc83e91c0603ec09084fb0c060bcc61180bd0cd6460205ecb8d0c323c740ce85e71c12307c27b877b07821c9439f81ff03962d62049c001183101ce0058073183101de01d80530946022a039c005189613342d98c33021e180c611807118860a7c2ee80330076014c68b85d3005602ac55c8805086e20b488c901a80430084606404d8d260452010c04b009a002c6048be10b6601bc2228077023e1c5c5f58021002a1cd410c807317f101de160801500ce05ac5f84073857a09141518a2a80cf13340da404d8016302c6048be117062e1c0d6800117d60b0400a81631ea20134445902a8097001460740498bba1af2021c1070156137c021400d9b2601e2005c37f000a002c024800d190e34346718bd500ce08b40258d01004e33e2025c159005e043c2d984e71df23c6c30487e70fd61fb425287f313ba20846a6804b1572079c0f585610012024c19f401b99a6321c0ac802f021e16cc77c8f1b0fde1fac3f684ad0a5620e44ee8821053a087455c81e710ce0a32006c0770092002c1bf8073000a003400d80d1007202f467a8c81021e05642cd87ed10422b7c2cd87ed10421fac4ee87ef086e00bc6508cf71cb60dac152862b0a76137c2d181b0817b09dc03980051bf6014c8cc80dd1c0603ec09082f308c2009c09d8ca3032e068c30c82a5065a2922013c2772332009c106401b845a16cc00d8c7918da09dc06380bd1901003603b804900160dfc0398005001a030c068cce5014a337c29e8cdc8187001406881590b361fbc3f6843710422b7c0618cf501320a942a0807100722f1467b82410c56362c34981b10b7233f2061c27700e200e402982ed2332037470180fb02420bcc0708df70a82030a070c07319fe13ec152862b01c2067415d827504be175c1e08e1906c9038630b86190bae1a1422340dd839e340a068c071000a320c5cd8c891bee150464080c380a6132c24d8fd309a63a8a006c077045a0124005837f0036003463c401b82c216cc087859b09ce18243f688211a9a07ac0f384171d2615841c886e303563732006c0051736322463e8f8f0c561f9c3f681af104235346428c81099a09dc0b085b30072014c68b9199093600342f6810701f613ec00a81e702420aec0cf82750742097c2f3801b028101de005803b009201dc061860b190205642cd87ed10422b7c3f589dd0fde10dc0878ccd194233d467b82b7034624d41b5853b11c6137c2d184ad0361030e005804900ee)))) (q (q (q (ReplayFast.packedGroup 6 0x2fc6cc82651a2101960028ca903463e2466a8d0d1912043c0a281e5103a20cc13c401d800a0024686800b00363e2466a82ab00ca344431582dd1c1e20c47fe401b800a0024686800b18960ac400d8c89003a019c654401d8026113c00280091a1a002c03288ff1a22067c6cc81ec803700140048013089e002c087859b02b21fb44108f3f03ca34440d180651951004e00280091a1a002c00d801508aa0abc0098d030b66058c3c887351a1200744798073191201f4047c0e3195101f62a38175187d01ce0b185b3021e139c06e4013800a0024686800b0036005415784550602007400986a71a2216dc6cc872d056627945758b4f00fa159c545815b029232247268ca880270074005801b002a115400280091a1a004c65481a30292010c68485b900c232240c78a4b1aee0f1c83940618292068c22a810f03ca262440e4013803a006c03081cd002607e2030c01d02fa00140048d0d0016006c00a82af08aa0c04644810f02b6281c047804985ba040200ec00b0036005422a8301014a012200dc00900160c04002800100c21a9c688845f1b320be41664001800a002400583011a06006c654801d00020d74644818d00e61f62000c009000a340c00d8ca9003a052c0d185b31a120394000818d1911007600280090b66002c1808c4b014a031c67d81070116303a00dc00500123434681800b003600746848035181d01ce053803581aa33ea00dc005001234342d9800b0602312c05282b1003605846848017006a3222030c74f00c201cc0c9826480e700240028065195234340058c4b0562019e78587ef0fce20e40488e9c80c31e2403040658e9e1e240bf826500c3002400583010d4a0182024c30100c9010e0d183ee803b0b740d684c30a5a025448287f4802f02d40bb8d3512f2067c16990d300190026004800b060201cc00e80a7002e00540218f811ace32741488c090b66012440e880d1066019c8a58ca680cf246c39a86cb12ad01262d985af17e1010e00e8c0d002e002c180801d014e005422a80b700e630242d9873505aa03ca00bc00b0602007405380091ade0074606800b00e60074604801700860c045f881a317c22fe43ae80488087005c039801d1812077c2d9801d00e60024005829917e2068c2998be10086003200bc00b001201cc00e8c090b660c04053800502ee019c81c80171e7a470462482f505ba05844bd406780160024039801d18120c04033816117c1019e0bb82d30ede3eca00bc177027241741e68301014e0114060822d06c2406481c84f509da47040338161171a38248dd8c1f044e17542f6801680cf261c07385c2803b01cc005801d00ce02ec037804d19ea33e400a8695082502ee64e801500160c040528199016e02ec4ba81a31946329c1fd8c2280cf007400480730016019c037804d19ea33e40c68045010e0a448308ca10346052c299862b05ba03b4759869510860c52072c1c90b862932033c01d00e6002c18080a500ce16cc0728c49194e040c06340e5801600740398301014a002403380e504f616cc18082d3061a32844dc81a3132a16344db8c430a6616cc063850b1dbd039618080a50b6606040ef800501ca0a642d98c431942068c29980c700870f740218ede81cf15e44be89870b8e1e243ba899301ce260422d845106aa236c3b540e78f921a544c640e5899a345c02988fb0116082437c85ed0d3a126c1e18361045a15e41e688e112fa261c4c787b70b8e162c1ca878910fe264c42689911b9e1c32033cc451a02328c7858cf50fde1a5447d866d01dd0076004804500e6002c180807101ca01340ba808701ce0054460806708aa170c00e80f70a96119467a816315122a5c6128735149a06b468340e7801203940ba813900e201340058f7701ce03ec67c40e782ea3ddc82e8045010e3e0405a8e3106de100431c8dad01ce3b3c02d8389045617e207dc963199a1a541de40ed84da3332072c00b06020294072801508aa02dc07685b302c603ec6248f8f0fda20840f58103820e022c67c40fb802a02dc22a8301014a1cd4079830105a903ce4da89b90f862702076c00b01ca005405b8073188a34040af80790fde19b434a82dd1b6503960058301014a00240bb813901ca2f5c02e827b19f10396005800900e60c0405281770272039406c827b06020b4c186897902c2310a06cd03900ba044c37c80d9178903961808bc900ba09ec67a405d816a01c402291bb06c240e42f0822700ba095a071d08d111616ba070c96f13c2142c4ef40bb8602005464e8c3508aa2602039c59f0011019616a80bb13690026004806500e62faa050c3b5002901ce037804d19010196004800b06020294640807717d5006e1818f8e80130194004810f001634042d98603194e01c400d8c4919f20134606401b89ce05742d9810f1e36182477c801b0a621fb411688211a9a427c0f587370ac10196004810f00160c0403280a700e61f640a18c090b66139c30180dd002a05ec5f84073801601940048c090b6600d45f040658012043c005806500de013467a85b302ba139c06e8015014245b42b540658602029403b8cf50b66310c01acf1b094a0a2200ec5ad0b6633fa004c009181a002c004811f003a133429d810f0602029c01a869512e500760058301014e043c0328541181a301c265810f006a0072032c0e50392) (ReplayFast.packedGroup 6 0xc0008c0d003e00d467c4021803e2ffa001c0010006007c60584c300060084000801f05122ffa004d1450011008600184310001000e0018cf7000200d46054003807a169429684c30042153c0008025180e027c00185c100460124640811721d600543af87351a7625646ff88888093059c78088891a5238d465040238a9e17040008023022e05b47f881f31f9e234a011c0231901000e000854f054a44940018c810092012c0d98ca0809718ac2618ccd194200c41004049813e1a7c23e830106fe09dc7d48ddd18523a3a001c001054a449401d869f0a9e32040248bc5022e05b431f869f08fa06f405a8117013e0c041bf8ded0cee0cf400182d68093045c0b6863f037a11f4180837f1d1e46cc61440258002443c01a8beb054a130c024802517e101262d2852d03c62e0c5c48b8709860004180837f025201245fc85dd026d00d604f8034809301c4022806900ea15241b1403d807a3024000809f006a33d201ec02106020dfc01e8049054a012c2cf8bea8097302c0258e2517e1012e60886ff0002301c2a08173037601c40178c110d262e242658df30012158c311863921ce382c3938fbf054a00543688f8309ba04fc11f840703ee28a40628af48093000404f80350092167c64040498002027c01a804919ee2f14000830106fe012c00a811d199a328415b8e2480970ae47128ca08093000404f8035009200040b9809f08d22f14000803b06020dfc43840498002027c01a804b178a1504038840d000205cc060803b20ea027c180837f00921214247806b0d623cbc1ba83311bda0c9c10782a5020e0bea025c001013e00d45e2800102e6150404f803500760c041bf848500d621c41318ded085204f2024c001013e09dc035403d80020c041bf847d0d3e16fc85d8049007a302c5f582711a7e13c402288cb030a35d44b28bf1017a1b942f485cd0ba203c47ee909703660054306849905ae36ac5534049800216fc34f847d21760c041bf803d181601245f882a51c4901262df80090996301a01ec0010b7e1a7c23e90bb06020dfc01d809f062d00860108be0801301c476b80090c720542010c001013e00d4621400383063bf2000c0050006000465f401b8556087488980db1d39004e39586930c85000e0008bf500020064001806f0041000e0008bf50002000c657803d003632e400c8cbd0d2a30ac6578297014a006465e8ba30c560b7465a87bb04f623ec00a80d904d2323c0aa84a88007000400d803d000632d400c8cbd0c5630ac5d28ba3009232b48c38c9b0126004a024c4cd00a6126c27e8057003230ac6208cb9197a2e945d1839d113a0e340248c8f02aa01e43f68d4d1306030c660404980ba17e40e280a903ea086c6f2403d80022fd4000803d014a01dc65a40438d260b1a01ec00118e630ac00d8cb91df21fbc41c81670006133400c8cbd174a2e8c620862b004e330434f8775196a014c68b849b00ae17b427d84fd114200f465691871db2383a01ec2771cca04841d786190f9a21fc0ce40278d2637c2001c00117ea000400d8cb91976009c639852d098616946158019197a2e945d18cb503c6005401e8c8f150e3104001403d80ba025a01ac4cb00a637ec045849b090a0ea41874027a21e30aa00dc01b0002001465f401b8032006c037800117ea00860268cb480370014000801b197d00763498e0a8037006c0008bf48037000400d80a50a7a32d200dc00100322e8c0138cb480271a4c660400980e2150425e40018002006c025400180020084748800907ea004c00d8049000a00d400e40218026006c02480051896340c032808d19f602cc242401d800a32a4684801500863392009c59f0013006c025801b0092001400e801300023a440048143003601240c98021000a2f6c6448ca9002a043c0d180af08aa079440e87ff20120b2c66a40138036012c0248009007a065a004c01b0092000400280090082451c030801318fd018600480010082451c6e08e49003601240028021191232a466a8015021e00cc22a835103a50026024801b0012001400ecc891a060d74654400980360124000800518963224004810f19f6007472f400980123672024c01b00c20004024804102ea370417c9197000a340c0338ce48093006c02580490002006c23b80988093000403080411dea006c002854102fa01247248575023e2fb460282c517f9019e16e80548093000403082871d22006c0108015052a115402440618036012c000801b00ce00140304067807a006c032c005189634241eb8d0280c32f6c5ec8d8519f500f600d8001000a33ec00ec1570b25006e00c80008027056c637400b801e3a72004c159028a309a000c00900160c040028d0d0026006c68180010b6600543c880731a12322400e808f007a02d405881751ba9007668680150b66312c34a81708037004c004800b0602001400d80150906368400e8061007a063c768803f195230d40218d090a7616e413285710f72245421284c9187100fe2a080b51d1200fa030c01d000a0024686800b003600541578013089e32240308ca900930014644830105f2012200ec0050012002c00d8013089e0072016c54102f202d474489791296367c78f82d8803b0c040528d0d002a0abc16a82dd0059006e009844f000a0024686800b0036064c00e8ca903460194768841103da)) (q (ReplayFast.packedGroup 6 0x319400c809f0049008e000809f0046009638e8c5e8047000431e833518bd00860008be68037204c40888390fda202c77d40118a5e14c443e40098022002400d83ed17cd006e004801118c2005400d8c4f0042319439a8be71fd608e462b402180220c44004401b8012319c0088c61062231946748c550b66005400d8c571dba05d40b58c5280371894674805918a900260088c6118ce304c00d8c4f09ce008c5f3802518aa043c0108c650012315c15d8277054a059c51287ef0fd610dc4ee80cd06960d4c1294009805e139c2d9810f03c20f340b38b93171e0adc51280090fde1fac41c89dd15720334056834f20ae3dac17282e90fbe374a012cbe70036313c609801118c2319c0108c65013e467462b8dfb18bd00865f3801b0041008e00d8c67002a304c6278c6100463194312873505720d5c3f784370c92175c2428be680472f9c010c47718bd006e6308c1300222e54633802118aa16cc0b0802500360054778817718ae00c4316829d00f61fbc3f388391ed60ecc7188c630b86243c73e401b98c2304c01080450046319415c8c5502c2006a011c0250042304c5f3802318c22f9c62a816123461fb46a68c5f17222e547e98d8509be154c631402598c2304c0108c5502c200446338be7004a009c632803518ae09dc7c985d7054a061a01ac0310025009e012802118a62f9c6308c550b66304c5ca825918ae00c47e984df053a3c3a012c02118a631842998c550b66304c00a802503c63192012cc6717ce304c18580239c4e315a010c01117ce37ac62f4013856e17740b2807a802331846338c59004a008462784e7004631542d9815d021e009c0088c65006a00548b68c570532004a008cc4f004631540208c591dea0054008889f18ad009e0128021189e31840118c5509ce314c05785c918c6010c5f3402198b22e445ca8c6118ce008c62a85b30042314c7c08027014e3194023805d0079011e00a88c109be00d2010cc61004631542d9804118b2319c299814b008e31943458625009200540c68f771fd2315c148802080933c943848900808f008c62a8c5907ea00545f3889f18ae0a9c1368c670d1e115463085b30632211c410905918c6010e06a8c5e807b0ec462b40118b66004201ad12d0e123c92013ceb905f20152012cc5f0046029438e8be68047007c5f3401385be1a2c31280331f0a004c41a8d51108627744518315019a08bc322402181be3e1200dc5b300f238443f685d71a9a1efa009c7ff10663a5c065400b82be43da003cdb7095a004a002c3b50ac9000e22a873507f100060028003181e000c0028001003e027c38e8cfa800700640058c0d000e000c000801b0602007c011802500420b8c5f540218002006c180801f00060084003402580de11140008301003e2e145c4802517d60d0c603402580020c0400f8021804600545c48b85075a302434a8169055e0004180801f00fe2d742d888a3182200846fc8bf080470004180801f22522fe43ae86950a85008616e90a68037000c0008021013a081c8ac806f000e11141e487d90eda35c400a8d73099a07ec35b801b0046246411c8c6c804701bc5fc804d1999007634286970485006e39687351a09001e00180010016302c261801b181214b40118bf1004a008434a801d0eba2fe415585dd000e3ab200ec4c3004a0074010402580823da407c40239812130c8ac80210d2a00741de8bf8803b0eec00a8b5d0d6a228a00dc4c3008200046b98189010e0084148869500362fc40d9801d0eba19e200ecf8909aa005200dc0011ae600848cb8beb003a1d745fc85dd0066006a00ecb8904e6301a005c003000201b400f91691fd615aa001c0030002002c00f8c0c8017000c0008c0d066a33e2004c16709ce353c512400380020024001801f180d000e004800b004a301c001800100460074013801505fe00d467e86930b6205c201acca31a0a1a4c39682b90c560ed48b14027854a000467a8027080a060c35786b90dea2e845ef875902aa1cac37f8aa2804f18ac640802719f900760008003004638f401a80150c5600746418c8b0d261eea00ec62b003a33f201ac547099a06fc2d0803b06020dfc13e8870804b00246214023813e0c041bf821505ee066c16b400b8012301c0008003099a14ec2dd88f106020dfc84a911c8013000c26680010046002400f802101462e245c282b10d2a0094604803517e2471c03c87ef0fce1fac3f688391a5227746a6898318221dd401e8beb0016067c44a839d04fe1d744cd91a112ed002e01082b100163c4a01ec983182216f4299802f09ce02bc44c83070196067c00a8107042d00d671e8df917d6096c60840258d2a0ac4000893b02462fac5f8802f0b0205343f787e70c560b746f08839193621b48538e9f0952175c5fc8727002a086c134804720d2076a004c0010006008c0048025007a00d419a82a517e2471c0fe8c10807b0024012847d0d3e16f435b877504520cd43938ee902621b741528c0917e2471c3158d5b0a6601e43f787ed086e3534324855f0bae177426f84e717f23cdc5f54009899a24ec29d85bb11e20cd400482a517e22fac315802f18061fbc3f388391a5200f4608869310da382c393900d002900f63888873002a067c0a94035866a3022012ce3d1bf20cd41528c0917d63044273804280472f8419a801e8007) (ReplayFast.packedGroup 6 0x7c62c801118c2002c62b801318a6006c6329197000d006e0008c5718aa316404281c3189e043c05c40138002004c6318005003e31540d3801118c2167c627814513161e02009c0010026319c000801118c22e545c89174802700040088c61000a007c0858c5480170004002801118c2007c62a80830016319a003cc4f0066001a008c0010a9e0024005c01900de013462f40078d2a018a002c001000a319400c800902ae317a002c01b0002001c62b800b0fde004400280791825002e000800718ae004413b80051826008c0058c4f0036437400987eb0bae277401580251e720d2c8604025800200ac0038c570016006c00985d7004600146098c4f21ba1fb46a688210fd6277401788390c56004413b81d1004a00a410d828d0766009c72d80cd18a60d2c12982bb002a0f6c1e7803518c2150487040358a9e157c0ce8ebe8057006c88b8012804b00040038c570016006c00985d7004600146098c4f21ba1fac4ee87e71a5200bc4348839002200e413b8fc104ae0aec1a58015004a00ac0388c53015e0ed486a81a9019100960008023000a304c0058c4f003643743f589dd0026175c017800718ae004413b810f1cf1006e0008005054a304a009c0010016313c21b800718ae18ac00880051826008c86e84470c921fb4410801318d21e9c3d2802703d5004e000800b189e0014609800718ae18ac0088447086e1924009801b002a318401190dd0fda208441c81d1004a00a410d80f5051a314c1d983d51d8e18440cf802703c90096000800b189e0014609800718ae18ac0088447086e1924009801b18c21c9c3428025006a0104013803c808300040038c57007209dc5ca8b9108d611e41948f02807b000400a8023000a304c0058c4f21ba1fb441087eb13ba1c9c342802f1072001c62b862b002200f4020828d001e03241f38a3503d62334317404187aa0f6c519403d8002008c0028c130016313c86e87eb13ba1a1441c800718ae004401c827703a200f402080ab001e02bc74d8c5305b601c4722833a808300041d7801500460014609800b189e43743f688210fd62774393802f000e315c008803903a2032406583e709be07ac2d18577032a01c45c0403d800200543938c13189e00bc3e687d5119a16e41a487050c2202ac20480c901960f6c1f38b350a122ce201ac001000e315c0058c4f000a304c3158011088e1a1421b86490e4e004c00d8025002a008c86e87eb13ba00bc41c803904ee2e545c8834b049e3f1c01380c91cf2003c015828d1d36014402783d505b6228451b805b0675009e0878022804b000400a8c4f007209dc0118fc104a21bb41d18e7b1b2a1f34466810f0655006e0008c610f12008c0028c130016313c86e87eb13ba1c9c342802f1072001c62b862b002200e413b8b93171e0f3415d833708e60b6c74d828b001e086c11083b30e1e094420f834b02fe03240678c530212043436b83b710b22342009c001000e315c3158437000a304c324800b189e00442238735002a0004342800718ae09dc19b82db00460014609800b189e43743f589dd005e20e4068400b800220e421b800718ae18ac13b800518260a940058c610026005415d8f931ebe175c10d86490c8a3a6c395868505b60cdc63440138002001460982a50016318400080051826017c011400b800220e40098c5310d2001c62b862b002209dc0028c1300462e545c8802707060e04012803521ae318c00a83b500360a2c005813305b631a40cf88a10b721de448a844d084a13246b083c8806b00040098c53000e315c315801104ee00146098023004a435c01a8014804f18ac0134035a0f20ed400d4027800220e40098c53000e315c0128001004e064400a88390026314c4348437000e315c0088277000a304c0118b9517262e3c5c8803510ae0ed400d901d051a002c0998c63001e08841118c69034206942dc81350a6e14e401e80411bb60e3c1af885f1e721ab42eb87330c910106000800718ae001401181d101a6399201ec93f03ba24f419488ec806b000400a8c5300722e545c880d7207e376c0ea802a804f000441c801318a621a40038c57002209dc0028c13004618ac01290d7002a215c1da801b14c64074005813318c631a42dc8a8503ba41cc194897e804b000413b8b951722086c113828d01020282009c001000e315c01c800518262e545c880710a8205e473980b51d120ecc82d8ddb0c560a94877828c802300040028c1300462e545c88159028e057c0b08c4f18a600546308541057603f2003c001000a304c01882b7004600ec0038c610b3e121462785d7091e043c0ac90dd09be1fbc3f581191072277400a8e5b0196314c055800f02fe45847634007800200146098031056e008c0b0807b0fde1fb421b8d4d000e005439a91a8800f00041e680051826008c116863d230e18ac00085dd056e00c40b0807b0fde10dc32487290e6219140098c670fda35340038c69107220b41808b93171e08748898e9b046e3bec137826b0c0a0b6c21782ef0b96235441e85f718c61d4c428886b0022138c36d400580023fac62b8e9118ca0fb400a809b004a313c1dc80011ada318439a80051f02314a012c0011fd6315c7488c6507da005415a809b00460d440ad802518c23d9462980af076a08740ec8efa804b1cd484d8d688047000462a80010046))) (q (q (ReplayFast.packedGroup 4 0x315463085b318c6170c0e481a7132d00360008c5518c216cc00480190006304c0b080a5001a318c2e1910f130e05dc627400d8002304c62c8c6505623e3c3f589dd0fde20e40b085b30a8e005c627802f021e3c6c55c800d095a02ac007819f1a31000e0008c611826315462c8c6505623e3c3f68d4d10421fbc4348161002a05c47b08003211a00740cf83b30152314a005c001000a007c00380a51826315462c800b002a1154156815f0022314c009803702f2260401f897880270004009801918ce001400f8c55000e304c005801502be31641568455189e00bc087807b0fde1fac3f6883913ba20848208f3f0b5a31a46318ccb09be032c0078d40802700040088c53000a007c62a80071826002c00a815f18b20ab422a80a518ca01e43f787ed0cda20840098c4f021e41040f28f3f0b5a067c6348c6310e6420c633401382f200b44c04011800a007c003800b0252167c0008c55182600540af8c5908aa02946278195021e259c1be898080170004002801f000e304c62a8c590016314c0a3859f189e00bc0f78001021e1f9c3f587ed1a52277441087811cb63cfc63184df18d214ec6c6400b8002001400f8007014a304c201800102fe315462c8c4f021e05644b3910521e6048487f8373075626044bb830905ea25ea003c001000a) (ReplayFast.packedGroup 3 0x564da87c7137d004e000800b18c2001462c80071826007c62a8009003231940448c69014a003400787750af216cc62985331e36313c1588f8f0fda35348128729208e000c3f7882d0cc62e4c5c7801313861da446c884f0e021f8c4d9836118ae00c42ed821e802700040058c61000a31640038c13003e3154004801918ca022463480a5001a003c3ba85790b660ac47c787ed1a9a314c8128729208e138427285331e36000c3f784370fe2198c5c98b8f082a004c3f189d90ed218ac46c87010bb23f92009c001109a1f942458627098e075a008c987137227d420a840f0ed2274c4f188d9109e1f8a007c00118a6)) (q (ReplayFast.packedGroup 2 0x4c4bc8015089e14743e2842b0dbe124a00ac1eb1302041c20580ea80270004002801f000e029462a800b18c216cc60981610012198c62c801918ca0ac404480031f1e1fb46a6800d18a640942998f1b0e52003c2bc8c690eea0044627803b208e137c410801303d6041c290808b002a103c07480ff01c1) (q (ReplayFast.packedGroup 1 0x304c052800b18c200242d981610cc6006463282b101123e3c63487ed10423534001800d18a614cc82390251e36137c394803b189e003c2bc87750022) (ReplayFast.packedGroup 0 0x108001000a007c62c8c55000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28734 : (runProg 6 (evenMask 217) (s28734,get4 s28734 0) p28734).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3903 := (m.poolC true [13] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h44 h52 h71 h85 h98 h102 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u35 := (R u52 (R u44 (R u36 Z1826 36) 44) 52)
  have u40 := (R u52 (R u44 (R u36 Z1835 36) 44) 52)
  have u4 := (R u52 (R u44 (R u36 Z1838 36) 44) 52)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s28734 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3415,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z817,Z4906,Z817,Z817⟩,⟨Z1531,(R Z6827 u4 4),Z1531,Z1531⟩,(R u52 Z2652 52)⟩,⟨⟨(R Z295 u102 102),Z3680,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1040 u116 116),Z5125,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1654,(R (R (R Z7257 u35 35) u40 40) u104 104),Z1654,Z1654⟩,Z2857⟩,⟨⟨(R u91 Z555 91),Z4094,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1201,Z5504,Z1201,Z1201⟩,⟨(R Z2219 u108 108),(R (R Z7805 u40 40) u104 104),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u52 (R u44 Z3072 44) 52)⟩,⟨⟨Z708,(R Z4757 u8 8),Z708,Z708⟩,⟨(R u91 Z1387 91),(R Z5954 u4 4),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2404,Z3259⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3472,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4954,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1551,Z6921,Z1551,Z1551⟩,(R u52 Z2669 52)⟩,⟨⟨(R (R Z401 u71 71) u104 104),Z3799,(R (R Z401 u71 71) u104 104),(R (R Z401 u71 71) u104 104)⟩,⟨(R u21 Z1103 21),Z5188,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R Z1817 u97 97),(R (R (R Z7362 u35 35) u40 40) u104 104),(R Z1817 u97 97),(R Z1817 u97 97)⟩,Z2900⟩,⟨⟨(R Z614 u108 108),Z4242,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1237,Z5587,Z1237,Z1237⟩,(R u44 Z2239 44),(R u121 Z3149 121)⟩,⟨⟨Z725,(R Z4787 u8 8),Z725,Z725⟩,⟨(R u91 Z1423 91),(R (R Z6264 u40 40) u104 104),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2434,Z3276⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3545,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z914,Z5038,Z914,Z914⟩,⟨(R u91 Z1590 91),Z6986,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2768⟩,⟨⟨Z459,Z3839,Z459,Z459⟩,⟨Z1135,Z5335,Z1135,Z1135⟩,⟨(R u37 Z1972 37),(R (R Z7467 u40 40) u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2939 121)⟩,⟨⟨Z670,Z4526,Z670,Z670⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5703,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R u101 Z2311 101),Z3192⟩,⟨⟨Z757,(R Z4811 u8 8),Z757,Z757⟩,⟨Z1483,(R (R (R Z6570 u35 35) u40 40) u104 104),Z1483,Z1483⟩,(R (R Z2482 u104 104) u108 108),Z3303⟩⟩,⟨⟨⟨Z184,Z3589,Z184,Z184⟩,⟨(R u91 Z967 91),Z5089,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1628,(R (R (R Z7146 u40 40) u71 71) u104 104),Z1628,Z1628⟩,(R Z2805 u102 102)⟩,⟨⟨Z500,(R Z3978 u8 8),Z500,Z500⟩,⟨Z1158,Z5441,Z1158,Z1158⟩,⟨(R u44 Z2118 44),(R (R Z7662 u40 40) u104 104),(R u44 Z2118 44),(R u44 Z2118 44)⟩,(R u121 Z2975 121)⟩,⟨⟨Z686,Z4722,Z686,Z686⟩,⟨Z1350,Z5840,Z1350,Z1350⟩,(R Z2355 u38 38),Z3209⟩,⟨⟨Z793,(R Z4851 u8 8),Z793,Z793⟩,⟨Z1510,(R (R (R Z6723 u4 4) u40 40) u104 104),Z1510,Z1510⟩,(R u98 Z2577 98),Z3337⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3437,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z821,Z4917,Z821,Z821⟩,⟨Z1536,(R (R (R Z6857 u4 4) u40 40) u104 104),Z1536,Z1536⟩,(R u52 Z2656 52)⟩,⟨⟨Z317,Z3742,Z317,Z317⟩,⟨(R u21 (R Z1065 u5 5) 21),Z5141,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z7270 u40 40) u104 104),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2861⟩,⟨⟨Z566,Z4131,Z566,Z566⟩,⟨Z1206,Z5508,Z1206,Z1206⟩,⟨(R u44 Z2226 44),(R (R Z7810 u40 40) u104 104),(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R (R Z3102 u108 108) u116 116)⟩,⟨⟨Z712,(R Z4762 u8 8),Z712,Z712⟩,⟨(R u91 Z1391 91),(R (R (R Z6000 u4 4) u40 40) u104 104),(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2413,Z3264⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3491,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z872 65),Z4963,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u27 Z1558 27),Z6935,(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u37 Z2708 37)⟩,⟨⟨(R Z405 u104 104),Z3814,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1107,Z5215,Z1107,Z1107⟩,⟨(R u37 Z1882 37),(R (R Z7375 u40 40) u104 104),(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R (R Z2910 u104 104) u116 116)⟩,⟨⟨Z618,Z4258,Z618,Z618⟩,⟨Z1241,Z5604,Z1241,Z1241⟩,(R u44 (R u36 Z2243 36) 44),Z3166⟩,⟨⟨Z729,(R Z4794 u8 8),Z729,Z729⟩,⟨(R u91 Z1427 91),Z6354,(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2439,Z3280⟩⟩,⟨⟨⟨Z88,Z3550,Z88,Z88⟩,⟨Z922,Z5058,Z922,Z922⟩,⟨(R u91 Z1597 91),(R (R Z7013 u40 40) u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R Z2778 u38 38)⟩,⟨⟨Z480,Z3866,Z480,Z480⟩,⟨Z1139,Z5399,Z1139,Z1139⟩,⟨(R u101 Z1995 101),(R Z7513 u35 35),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 Z2943 121)⟩,⟨⟨Z674,Z4546,Z674,Z674⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5736,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R u101 Z2320 101),Z3197⟩,⟨⟨(R Z772 u71 71),(R Z4819 u8 8),(R Z772 u71 71),(R Z772 u71 71)⟩,⟨(R Z1498 u85 85),(R (R Z6608 u40 40) u104 104),(R Z1498 u85 85),(R Z1498 u85 85)⟩,(R u57 Z2503 57),Z3310⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3603,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z989,Z5098,Z989,Z989⟩,⟨Z1640,(R (R (R Z7151 u40 40) u71 71) u104 104),Z1640,Z1640⟩,Z2830⟩,⟨⟨Z507,(R Z3994 u8 8),Z507,Z507⟩,⟨(R u21 Z1163 21),Z5457,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u98 Z2148 98),(R (R (R Z7697 u35 35) u40 40) u104 104),(R u98 Z2148 98),(R u98 Z2148 98)⟩,(R u121 Z2979 121)⟩,⟨⟨Z690,(R Z4734 u8 8),Z690,Z690⟩,⟨Z1356,Z5850,Z1356,Z1356⟩,Z2368,Z3232⟩,⟨⟨(R Z801 u8 8),(R Z4857 u8 8),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1514,(R Z6753 u4 4),Z1514,Z1514⟩,(R Z2589 u116 116),Z3373⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3446,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z825,Z4928,Z825,Z825⟩,⟨Z1541,(R (R (R Z6862 u4 4) u40 40) u104 104),Z1541,Z1541⟩,(R u52 Z2660 52)⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3747,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1095,Z5168,Z1095,Z1095⟩,⟨(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),Z7301,(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102)⟩,Z2868⟩,⟨⟨(R Z586 u4 4),Z4174,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨Z1219,Z5555,Z1219,Z1219⟩,⟨(R u44 (R u36 Z2231 36) 44),(R (R Z7817 u40 40) u104 104),(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,(R u57 Z3118 57)⟩,⟨⟨Z716,(R Z4766 u8 8),Z716,Z716⟩,⟨(R u27 Z1395 27),(R (R (R Z6138 u40 40) u71 71) u104 104),(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2417,Z3268⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3517,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z904,Z4972,Z904,Z904⟩,⟨(R u27 Z1565 27),(R Z6950 u35 35),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u1 Z417 1),Z3820,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1111,Z5295,Z1111,Z1111⟩,⟨(R u101 Z1895 101),(R (R Z7436 u40 40) u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2931 121)⟩,⟨⟨(R Z640 u5 5),Z4354,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1245,Z5648,Z1245,Z1245⟩,(R u37 Z2284 37),Z3175⟩,⟨⟨Z738,(R Z4799 u8 8),Z738,Z738⟩,⟨Z1446,(R (R Z6462 u40 40) u104 104),Z1446,Z1446⟩,(R u44 Z2447 44),Z3284⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3566,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z930,Z5076,Z930,Z930⟩,⟨Z1614,(R Z7056 u71 71),Z1614,Z1614⟩,Z2790⟩,⟨⟨Z485,Z3876,Z485,Z485⟩,⟨(R Z1143 u85 85),Z5405,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2086,(R (R Z7541 u40 40) u104 104),Z2086,Z2086⟩,(R u57 Z2949 57)⟩,⟨⟨Z678,Z4614,Z678,Z678⟩,⟨Z1324,Z5749,Z1324,Z1324⟩,Z2332,Z3201⟩,⟨⟨Z777,(R Z4823 u8 8),Z777,Z777⟩,⟨Z1502,(R (R Z6612 u40 40) u104 104),Z1502,Z1502⟩,(R u121 Z2523 121),Z3314⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3619,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1018,Z5104,Z1018,Z1018⟩,⟨Z1646,Z7191,Z1646,Z1646⟩,Z2837⟩,⟨⟨Z511,(R Z4014 u8 8),Z511,Z511⟩,⟨Z1181,Z5463,Z1181,Z1181⟩,⟨(R u98 Z2161 98),(R (R Z7710 u40 40) u104 104),(R u98 Z2161 98),(R u98 Z2161 98)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z700,(R Z4744 u8 8),Z700,Z700⟩,⟨(R u91 Z1378 91),Z5854,(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R Z2377 u102 102),Z3239⟩,⟨⟨Z806,(R Z4886 u8 8),Z806,Z806⟩,⟨Z1518,(R (R (R Z6771 u4 4) u40 40) u104 104),Z1518,Z1518⟩,(R Z2641 u116 116),Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3465,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z829,Z4934,Z829,Z829⟩,⟨Z1546,(R (R Z6909 u40 40) u104 104),Z1546,Z1546⟩,(R u52 (R u36 Z2664 36) 52)⟩,⟨⟨Z390,Z3756,Z390,Z390⟩,⟨(R u21 Z1099 21),Z5178,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R (R Z1812 u97 97) u100 100),Z7338,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,(R u52 Z2877 52)⟩,⟨⟨Z603,Z4186,Z603,Z603⟩,⟨(R Z1227 u8 8),Z5574,(R Z1227 u8 8),(R Z1227 u8 8)⟩,(R u44 Z2235 44),(R u121 Z3138 121)⟩,⟨⟨Z721,(R Z4780 u8 8),Z721,Z721⟩,⟨(R u27 Z1400 27),(R (R Z6202 u40 40) u104 104),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2430,Z3272⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3524,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z909,Z5025,Z909,Z909⟩,⟨(R u91 Z1580 91),Z6976,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u101 Z2738 101)⟩,⟨⟨(R u65 Z443 65),Z3830,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1115,Z5324,Z1115,Z1115⟩,⟨(R u101 Z1902 101),(R (R Z7462 u40 40) u104 104),(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u121 Z2935 121)⟩,⟨⟨Z665,Z4422,Z665,Z665⟩,⟨Z1251,Z5660,Z1251,Z1251⟩,(R u37 Z2296 37),Z3181⟩,⟨⟨Z749,(R Z4806 u8 8),Z749,Z749⟩,⟨(R u21 Z1467 21),(R (R Z6502 u40 40) u104 104),(R u21 Z1467 21),(R u21 Z1467 21)⟩,Z2464,Z3294⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3574,(R Z139 u71 71),(R Z139 u71 71)⟩,⟨Z934,Z5084,Z934,Z934⟩,⟨Z1622,(R (R (R Z7110 u40 40) u71 71) u104 104),Z1622,Z1622⟩,(R Z2800 u102 102)⟩,⟨⟨Z492,Z3882,Z492,Z492⟩,⟨Z1147,Z5420,Z1147,Z1147⟩,⟨(R u121 Z2102 121),(R (R Z7635 u40 40) u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u57 Z2953 57)⟩,⟨⟨Z682,Z4667,Z682,Z682⟩,⟨Z1330,Z5799,Z1330,Z1330⟩,(R Z2350 u38 38),Z3205⟩,⟨⟨Z783,(R Z4837 u8 8),Z783,Z783⟩,⟨Z1506,(R (R Z6622 u40 40) u104 104),Z1506,Z1506⟩,(R u52 Z2542 52),Z3321⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3665,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1029,Z5115,Z1029,Z1029⟩,⟨Z1650,(R (R Z7230 u40 40) u104 104),Z1650,Z1650⟩,Z2853⟩,⟨⟨(R u91 Z546 91),(R Z4038 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R (R Z1197 u71 71) u85 85),Z5490,(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨Z2170,(R (R (R Z7773 u35 35) u40 40) u104 104),Z2170,Z2170⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z704,(R Z4753 u8 8),Z704,Z704⟩,⟨(R u91 Z1382 91),Z5869,(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2382,Z3247⟩,⟨⟨Z812,(R Z4899 u8 8),Z812,Z812⟩,⟨Z1524,(R (R (R Z6798 u4 4) u40 40) u104 104),Z1524,Z1524⟩,(R u52 Z2648 52),Z3388⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3417,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z818,Z4907,Z818,Z818⟩,⟨Z1533,(R (R (R Z6831 u4 4) u40 40) u104 104),Z1533,Z1533⟩,(R u52 (R u36 Z2653 36) 52)⟩,⟨⟨(R Z296 u102 102),Z3697,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1041 u116 116),Z5127,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1656,(R (R Z7266 u40 40) u104 104),Z1656,Z1656⟩,Z2858⟩,⟨⟨(R u91 Z557 91),Z4110,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1202,Z5505,Z1202,Z1202⟩,⟨(R Z2220 u108 108),(R (R Z7806 u40 40) u104 104),(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R (R Z3099 u108 108) u116 116)⟩,⟨⟨Z709,(R Z4759 u8 8),Z709,Z709⟩,⟨(R u91 Z1388 91),(R (R (R Z5997 u4 4) u40 40) u104 104),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2406,Z3260⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3475,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4955,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1552,(R (R Z6924 u40 40) u104 104),Z1552,Z1552⟩,Z2700⟩,⟨⟨(R (R Z402 u71 71) u104 104),Z3810,(R (R Z402 u71 71) u104 104),(R (R Z402 u71 71) u104 104)⟩,⟨(R u21 Z1104 21),Z5190,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u37 Z1878 37),(R (R Z7371 u40 40) u104 104),(R u37 Z1878 37),(R u37 Z1878 37)⟩,(R (R Z2906 u104 104) u116 116)⟩,⟨⟨(R Z615 u108 108),Z4246,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1238,Z5594,Z1238,Z1238⟩,(R u44 (R u36 Z2240 36) 44),(R u121 Z3150 121)⟩,⟨⟨Z726,(R Z4788 u8 8),Z726,Z726⟩,⟨(R u91 Z1424 91),(R (R Z6318 u40 40) u104 104),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2435,Z3277⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3546,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z916,Z5039,Z916,Z916⟩,⟨(R u91 Z1591 91),(R (R (R Z7001 u35 35) u40 40) u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R Z2774 u38 38)⟩,⟨⟨Z471,Z3841,Z471,Z471⟩,⟨Z1136,Z5336,Z1136,Z1136⟩,⟨(R u37 Z1973 37),(R Z7503 u35 35),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2940 121)⟩,⟨⟨Z671,Z4538,Z671,Z671⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5705,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u101 Z2313 101),Z3193⟩,⟨⟨Z760,(R Z4812 u8 8),Z760,Z760⟩,⟨(R Z1494 u85 85),(R (R (R Z6571 u35 35) u40 40) u104 104),(R Z1494 u85 85),(R Z1494 u85 85)⟩,(R (R Z2483 u104 104) u108 108),Z3306⟩⟩,⟨⟨⟨Z188,Z3591,Z188,Z188⟩,⟨(R u91 Z971 91),Z5090,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1630,(R (R (R Z7147 u40 40) u71 71) u104 104),Z1630,Z1630⟩,Z2806⟩,⟨⟨Z501,(R Z3982 u8 8),Z501,Z501⟩,⟨(R u21 Z1160 21),Z5443,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2124,(R (R Z7664 u40 40) u104 104),Z2124,Z2124⟩,(R u121 Z2976 121)⟩,⟨⟨Z687,Z4726,Z687,Z687⟩,⟨Z1351,Z5847,Z1351,Z1351⟩,Z2356,Z3210⟩,⟨⟨Z796,(R Z4852 u8 8),Z796,Z796⟩,⟨Z1511,(R (R Z6734 u4 4) u71 71),Z1511,Z1511⟩,(R u98 Z2584 98),Z3339⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3441,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z822,Z4924,Z822,Z822⟩,⟨Z1537,(R (R (R Z6858 u4 4) u40 40) u104 104),Z1537,Z1537⟩,(R u52 (R u36 Z2657 36) 52)⟩,⟨⟨Z318,Z3743,Z318,Z318⟩,⟨(R u21 (R Z1066 u5 5) 21),Z5144,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z7271 u40 40) u104 104),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,Z2863⟩,⟨⟨(R u44 Z569 44),Z4138,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1208,Z5517,Z1208,Z1208⟩,⟨(R u44 Z2227 44),(R (R Z7811 u40 40) u104 104),(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R (R Z3103 u108 108) u116 116)⟩,⟨⟨Z713,(R Z4763 u8 8),Z713,Z713⟩,⟨(R u91 Z1392 91),(R (R Z6070 u40 40) u104 104),(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2414,Z3265⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3493,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R Z878 u85 85),Z4964,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u27 Z1559 27),(R (R Z6938 u40 40) u104 104),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z406,Z3816,Z406,Z406⟩,⟨Z1108,Z5218,Z1108,Z1108⟩,⟨(R u37 Z1883 37),(R (R Z7376 u40 40) u104 104),(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R (R Z2911 u104 104) u116 116)⟩,⟨⟨Z621,Z4298,Z621,Z621⟩,⟨Z1242,Z5606,Z1242,Z1242⟩,Z2276,Z3172⟩,⟨⟨Z732,(R Z4795 u8 8),Z732,Z732⟩,⟨(R u91 Z1428 91),(R (R Z6370 u40 40) u104 104),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u44 Z2441 44),Z3281⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3551,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z924,Z5062,Z924,Z924⟩,⟨(R u91 Z1598 91),(R (R Z7014 u40 40) u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R Z2779 u38 38)⟩,⟨⟨Z481,Z3868,Z481,Z481⟩,⟨Z1140,Z5401,Z1140,Z1140⟩,⟨(R u101 Z1996 101),(R (R Z7514 u40 40) u104 104),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z2944 121)⟩,⟨⟨Z675,Z4550,Z675,Z675⟩,⟨Z1307,Z5737,Z1307,Z1307⟩,(R u101 Z2322 101),Z3198⟩,⟨⟨(R Z774 u71 71),(R Z4820 u8 8),(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R Z1499 u85 85),(R (R Z6609 u40 40) u104 104),(R Z1499 u85 85),(R Z1499 u85 85)⟩,Z2511,Z3311⟩⟩,⟨⟨⟨(R Z192 u100 100),Z3613,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R u52 Z993 52),Z5100,(R u52 Z993 52),(R u52 Z993 52)⟩,⟨Z1641,Z7177,Z1641,Z1641⟩,Z2833⟩,⟨⟨Z508,(R Z3998 u8 8),Z508,Z508⟩,⟨(R u21 Z1164 21),Z5460,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2150,(R (R Z7706 u40 40) u104 104),Z2150,Z2150⟩,(R u121 Z2980 121)⟩,⟨⟨Z691,(R Z4736 u8 8),Z691,Z691⟩,⟨Z1357,Z5851,Z1357,Z1357⟩,Z2371,Z3233⟩,⟨⟨(R Z803 u8 8),(R Z4879 u8 8),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1515,(R (R (R Z6756 u4 4) u40 40) u104 104),Z1515,Z1515⟩,Z2594,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3447,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z826,Z4929,Z826,Z826⟩,⟨Z1542,(R (R (R Z6893 u40 40) u71 71) u104 104),Z1542,Z1542⟩,(R u52 (R u36 Z2661 36) 52)⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3749,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u21 Z1096 21),Z5172,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R Z7312 u40 40) u104 104),(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R u98 (R Z1762 u97 97) 98) u100 100)⟩,(R u52 Z2870 52)⟩,⟨⟨Z593,Z4175,Z593,Z593⟩,⟨(R Z1222 u8 8),Z5562,(R Z1222 u8 8),(R Z1222 u8 8)⟩,(R u44 (R u36 Z2232 36) 44),(R u121 Z3132 121)⟩,⟨⟨Z717,(R Z4767 u8 8),Z717,Z717⟩,⟨(R u27 Z1397 27),(R (R (R Z6139 u40 40) u71 71) u104 104),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2418,Z3269⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3519,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z905,Z4980,Z905,Z905⟩,⟨(R u27 Z1566 27),(R (R Z6951 u40 40) u104 104),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u101 Z2729 101)⟩,⟨⟨(R u1 Z424 1),Z3823,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1112,Z5296,Z1112,Z1112⟩,⟨(R u101 Z1896 101),Z7438,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2932 121)⟩,⟨⟨(R Z642 u5 5),Z4374,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1246,Z5650,Z1246,Z1246⟩,(R u37 Z2285 37),Z3176⟩,⟨⟨Z739,(R Z4800 u8 8),Z739,Z739⟩,⟨Z1447,(R (R Z6463 u40 40) u104 104),Z1447,Z1447⟩,(R u44 Z2448 44),Z3291⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3569,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z931,Z5081,Z931,Z931⟩,⟨Z1618,(R (R (R Z7060 u40 40) u71 71) u104 104),Z1618,Z1618⟩,Z2792⟩,⟨⟨Z486,Z3879,Z486,Z486⟩,⟨(R Z1144 u85 85),Z5408,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u121 Z2093 121),(R (R Z7543 u40 40) u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z2950 57)⟩,⟨⟨Z679,Z4659,Z679,Z679⟩,⟨Z1325,Z5750,Z1325,Z1325⟩,Z2339,Z3202⟩,⟨⟨Z778,(R Z4831 u8 8),Z778,Z778⟩,⟨Z1503,(R (R Z6618 u40 40) u104 104),Z1503,Z1503⟩,(R u121 Z2529 121),Z3315⟩⟩,⟨⟨⟨Z247,Z3620,Z247,Z247⟩,⟨Z1021,Z5106,Z1021,Z1021⟩,⟨Z1647,(R (R Z7194 u40 40) u104 104),Z1647,Z1647⟩,Z2839⟩,⟨⟨Z512,(R Z4018 u8 8),Z512,Z512⟩,⟨Z1183,Z5477,Z1183,Z1183⟩,⟨Z2162,(R (R Z7711 u40 40) u104 104),Z2162,Z2162⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z701,(R Z4747 u8 8),Z701,Z701⟩,⟨(R u91 Z1379 91),Z5857,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R Z2379 u102 102),Z3240⟩,⟨⟨Z807,(R Z4887 u8 8),Z807,Z807⟩,⟨Z1519,(R Z6782 u4 4),Z1519,Z1519⟩,(R Z2642 u116 116),Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3469,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z830,Z4935,Z830,Z830⟩,⟨Z1547,Z6911,Z1547,Z1547⟩,(R u52 Z2665 52)⟩,⟨⟨Z391,Z3757,Z391,Z391⟩,⟨(R u21 Z1100 21),Z5180,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R (R Z1813 u97 97) u100 100),(R (R Z7345 u40 40) u104 104),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,Z2887⟩,⟨⟨Z605,Z4210,Z605,Z605⟩,⟨Z1230,Z5581,Z1230,Z1230⟩,(R u44 Z2236 44),(R u121 Z3142 121)⟩,⟨⟨Z722,(R Z4784 u8 8),Z722,Z722⟩,⟨(R u27 Z1401 27),(R (R Z6204 u40 40) u104 104),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2431,Z3273⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3525,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z910,Z5029,Z910,Z910⟩,⟨(R u91 Z1584 91),Z6979,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u101 Z2740 101)⟩,⟨⟨(R u65 Z447 65),Z3833,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1132,Z5327,Z1132,Z1132⟩,⟨(R u101 Z1903 101),(R (R Z7463 u40 40) u104 104),(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u121 Z2936 121)⟩,⟨⟨Z666,Z4442,Z666,Z666⟩,⟨Z1252,Z5661,Z1252,Z1252⟩,(R u101 Z2304 101),Z3186⟩,⟨⟨Z751,(R Z4807 u8 8),Z751,Z751⟩,⟨Z1470,(R (R Z6503 u40 40) u104 104),Z1470,Z1470⟩,Z2465,Z3300⟩⟩,⟨⟨⟨Z172,Z3575,Z172,Z172⟩,⟨Z935,Z5085,Z935,Z935⟩,⟨Z1623,(R Z7113 u71 71),Z1623,Z1623⟩,(R Z2802 u102 102)⟩,⟨⟨Z496,Z3883,Z496,Z496⟩,⟨Z1148,Z5428,Z1148,Z1148⟩,⟨(R u121 Z2106 121),Z7640,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 Z2956 57)⟩,⟨⟨Z683,Z4670,Z683,Z683⟩,⟨Z1344,Z5811,Z1344,Z1344⟩,(R Z2351 u38 38),Z3206⟩,⟨⟨Z784,(R Z4845 u8 8),Z784,Z784⟩,⟨Z1507,(R (R Z6624 u40 40) u104 104),Z1507,Z1507⟩,Z2548,Z3325⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z3666,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1032,Z5116,Z1032,Z1032⟩,⟨Z1651,(R (R Z7240 u40 40) u104 104),Z1651,Z1651⟩,Z2854⟩,⟨⟨(R u91 Z548 91),(R Z4042 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R (R Z1198 u71 71) u85 85),Z5491,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨Z2207,(R (R (R Z7774 u35 35) u40 40) u104 104),Z2207,Z2207⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z705,(R Z4754 u8 8),Z705,Z705⟩,⟨(R u91 Z1383 91),Z5870,(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2388,Z3251⟩,⟨⟨Z814,(R Z4900 u8 8),Z814,Z814⟩,⟨Z1525,(R Z6803 u4 4),Z1525,Z1525⟩,(R u52 Z2649 52),Z3390⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3418,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z819,Z4908,Z819,Z819⟩,⟨Z1534,(R Z6837 u4 4),Z1534,Z1534⟩,(R u52 Z2654 52)⟩,⟨⟨(R Z297 u102 102),Z3701,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u21 Z1044 21),Z5131,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1657,(R (R Z7267 u40 40) u104 104),Z1657,Z1657⟩,Z2859⟩,⟨⟨(R u91 Z558 91),Z4123,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1203,Z5506,Z1203,Z1203⟩,⟨(R Z2221 u108 108),(R (R Z7807 u40 40) u104 104),(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R Z3100 u116 116)⟩,⟨⟨Z710,(R Z4760 u8 8),Z710,Z710⟩,⟨(R u91 Z1389 91),(R (R (R Z5998 u4 4) u40 40) u104 104),(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2409,Z3262⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3488,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z859 65),Z4957,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1553,Z6926,Z1553,Z1553⟩,(R u37 Z2703 37)⟩,⟨⟨(R (R Z403 u71 71) u104 104),Z3811,(R (R Z403 u71 71) u104 104),(R (R Z403 u71 71) u104 104)⟩,⟨(R u21 Z1105 21),Z5191,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u37 Z1879 37),(R (R Z7372 u40 40) u104 104),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R (R Z2908 u104 104) u116 116)⟩,⟨⟨(R Z616 u108 108),Z4250,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1239,Z5596,Z1239,Z1239⟩,(R u44 (R u36 Z2241 36) 44),Z3155⟩,⟨⟨Z727,(R Z4792 u8 8),Z727,Z727⟩,⟨(R u91 Z1425 91),(R (R Z6320 u40 40) u104 104),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u44 Z2436 44),Z3278⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3547,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z920,Z5051,Z920,Z920⟩,⟨(R u91 Z1592 91),(R (R Z7010 u40 40) u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R Z2776 u38 38)⟩,⟨⟨Z472,Z3854,Z472,Z472⟩,⟨Z1137,Z5337,Z1137,Z1137⟩,⟨(R u37 Z1974 37),(R (R Z7504 u40 40) u104 104),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2941 121)⟩,⟨⟨Z672,Z4539,Z672,Z672⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5734,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u101 Z2316 101),Z3194⟩,⟨⟨Z766,(R Z4815 u8 8),Z766,Z766⟩,⟨(R Z1495 u85 85),(R (R (R Z6572 u35 35) u40 40) u104 104),(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R (R Z2486 u104 104) u108 108),Z3307⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3596,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u91 Z977 91),Z5091,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1631,(R (R (R Z7149 u40 40) u71 71) u104 104),Z1631,Z1631⟩,Z2815⟩,⟨⟨Z504,(R Z3986 u8 8),Z504,Z504⟩,⟨(R u21 Z1161 21),Z5450,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u44 Z2129 44),(R (R Z7665 u40 40) u104 104),(R u44 Z2129 44),(R u44 Z2129 44)⟩,(R u121 Z2977 121)⟩,⟨⟨Z688,Z4730,Z688,Z688⟩,⟨Z1354,Z5848,Z1354,Z1354⟩,Z2359,Z3211⟩,⟨⟨(R Z798 u8 8),(R Z4855 u8 8),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1512,(R (R Z6736 u4 4) u71 71),Z1512,Z1512⟩,(R u98 Z2586 98),Z3341⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3443,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z823,Z4925,Z823,Z823⟩,⟨Z1539,(R (R (R Z6860 u4 4) u40 40) u104 104),Z1539,Z1539⟩,(R u52 Z2658 52)⟩,⟨⟨Z320,Z3745,Z320,Z320⟩,⟨(R u21 (R Z1067 u5 5) 21),Z5146,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),Z7296,(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102)⟩,(R u52 Z2864 52)⟩,⟨⟨Z577,Z4147,Z577,Z577⟩,⟨Z1214,Z5528,Z1214,Z1214⟩,⟨(R u44 (R u36 Z2228 36) 44),(R (R Z7815 u40 40) u104 104),(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,(R u57 Z3106 57)⟩,⟨⟨Z714,(R Z4764 u8 8),Z714,Z714⟩,⟨(R u91 Z1393 91),(R (R Z6072 u40 40) u104 104),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2415,Z3266⟩⟩,⟨⟨⟨Z35,Z3495,Z35,Z35⟩,⟨Z883,Z4966,Z883,Z883⟩,⟨(R u27 Z1560 27),Z6940,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u1 Z408 1),Z3817,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1109,Z5264,Z1109,Z1109⟩,⟨(R u37 Z1885 37),(R (R Z7403 u40 40) u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u57 Z2929 57)⟩,⟨⟨Z634,Z4314,Z634,Z634⟩,⟨Z1243,Z5634,Z1243,Z1243⟩,(R u37 Z2278 37),Z3173⟩,⟨⟨Z733,(R Z4796 u8 8),Z733,Z733⟩,⟨(R u91 Z1429 91),(R (R Z6372 u40 40) u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u44 Z2442 44),Z3282⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3563,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z925,Z5066,Z925,Z925⟩,⟨Z1603,(R (R Z7015 u40 40) u104 104),Z1603,Z1603⟩,Z2784⟩,⟨⟨Z482,Z3873,Z482,Z482⟩,⟨Z1141,Z5403,Z1141,Z1141⟩,⟨(R u101 Z1998 101),(R (R (R Z7531 u35 35) u40 40) u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2945 121)⟩,⟨⟨Z676,Z4594,Z676,Z676⟩,⟨Z1318,Z5747,Z1318,Z1318⟩,Z2325,Z3199⟩,⟨⟨(R Z775 u71 71),(R Z4821 u8 8),(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1500,(R (R Z6610 u40 40) u104 104),Z1500,Z1500⟩,(R u121 Z2516 121),Z3312⟩⟩,⟨⟨⟨(R Z193 u100 100),Z3614,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R u52 Z1002 52),Z5102,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨Z1642,(R (R Z7180 u40 40) u104 104),Z1642,Z1642⟩,Z2834⟩,⟨⟨Z509,(R Z4002 u8 8),Z509,Z509⟩,⟨Z1167,Z5461,Z1167,Z1167⟩,⟨(R u98 Z2152 98),(R (R Z7707 u40 40) u104 104),(R u98 Z2152 98),(R u98 Z2152 98)⟩,(R u121 Z2981 121)⟩,⟨⟨Z698,(R Z4737 u8 8),Z698,Z698⟩,⟨Z1358,Z5852,Z1358,Z1358⟩,Z2374,Z3234⟩,⟨⟨Z804,(R Z4883 u8 8),Z804,Z804⟩,⟨Z1516,(R Z6762 u4 4),Z1516,Z1516⟩,Z2632,Z3376⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3449,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z827,Z4930,Z827,Z827⟩,⟨Z1543,Z6902,Z1543,Z1543⟩,(R u52 Z2662 52)⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3750,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u21 Z1097 21),Z5174,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R Z7335 u40 40) u104 104),(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,(R u52 Z2872 52)⟩,⟨⟨Z596,Z4178,Z596,Z596⟩,⟨(R Z1224 u8 8),Z5568,(R Z1224 u8 8),(R Z1224 u8 8)⟩,(R u44 Z2233 44),(R u121 Z3136 121)⟩,⟨⟨Z718,(R Z4769 u8 8),Z718,Z718⟩,⟨(R u27 Z1398 27),(R (R (R Z6140 u40 40) u71 71) u104 104),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2427,Z3270⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3521,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z906,Z4991,Z906,Z906⟩,⟨(R u27 Z1571 27),Z6956,(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u101 Z2732 101)⟩,⟨⟨(R u65 Z437 65),Z3824,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1113,Z5313,Z1113,Z1113⟩,⟨(R u101 Z1897 101),(R (R (R Z7453 u35 35) u40 40) u104 104),(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u121 Z2933 121)⟩,⟨⟨(R Z643 u5 5),Z4406,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1248,Z5655,Z1248,Z1248⟩,(R u37 Z2291 37),Z3178⟩,⟨⟨Z744,(R Z4802 u8 8),Z744,Z744⟩,⟨(R u21 Z1455 21),(R (R Z6464 u40 40) u104 104),(R u21 Z1455 21),(R u21 Z1455 21)⟩,Z2451,Z3292⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3570,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z932,Z5082,Z932,Z932⟩,⟨Z1620,(R (R (R Z7074 u40 40) u71 71) u104 104),Z1620,Z1620⟩,Z2794⟩,⟨⟨Z489,Z3880,Z489,Z489⟩,⟨(R Z1145 u85 85),Z5409,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u121 Z2096 121),(R (R Z7544 u40 40) u104 104),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 Z2951 57)⟩,⟨⟨Z680,Z4662,Z680,Z680⟩,⟨Z1328,Z5751,Z1328,Z1328⟩,Z2341,Z3203⟩,⟨⟨Z780,(R Z4834 u8 8),Z780,Z780⟩,⟨Z1504,(R (R Z6619 u40 40) u104 104),Z1504,Z1504⟩,(R Z2537 u97 97),Z3316⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3661,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1026,Z5108,Z1026,Z1026⟩,⟨Z1648,Z7196,Z1648,Z1648⟩,Z2840⟩,⟨⟨(R u91 Z541 91),(R Z4022 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R (R Z1195 u71 71) u85 85),Z5478,(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R u98 Z2163 98),(R (R (R Z7770 u35 35) u40 40) u104 104),(R u98 Z2163 98),(R u98 Z2163 98)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z702,(R Z4751 u8 8),Z702,Z702⟩,⟨(R u91 Z1380 91),Z5858,(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R Z2380 u102 102),Z3245⟩,⟨⟨Z808,(R Z4888 u8 8),Z808,Z808⟩,⟨Z1520,(R (R (R Z6785 u4 4) u40 40) u104 104),Z1520,Z1520⟩,(R Z2644 u116 116),Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3470,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4952,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1549,Z6917,Z1549,Z1549⟩,(R u52 (R u36 Z2666 36) 52)⟩,⟨⟨Z393,Z3763,Z393,Z393⟩,⟨(R u21 Z1101 21),Z5184,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R (R Z1814 u97 97) u100 100),Z7347,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,Z2889⟩,⟨⟨Z608,Z4226,Z608,Z608⟩,⟨Z1232,Z5582,Z1232,Z1232⟩,(R u44 (R u36 Z2237 36) 44),(R u121 Z3143 121)⟩,⟨⟨Z723,(R Z4785 u8 8),Z723,Z723⟩,⟨(R u91 Z1421 91),Z6234,(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2432,Z3274⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3539,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z911,Z5032,Z911,Z911⟩,⟨(R u91 Z1585 91),(R Z6983 u35 35),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2753⟩,⟨⟨(R u65 Z450 65),Z3835,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1133,Z5328,Z1133,Z1133⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R Z7465 u40 40) u104 104),(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R u101 (R Z1904 u97 97) 101) u102 102)⟩,(R u121 Z2937 121)⟩,⟨⟨Z668,Z4470,Z668,Z668⟩,⟨Z1253,Z5689,Z1253,Z1253⟩,(R u101 Z2307 101),Z3187⟩,⟨⟨Z753,(R Z4809 u8 8),Z753,Z753⟩,⟨Z1476,(R (R Z6504 u40 40) u104 104),Z1476,Z1476⟩,Z2471,Z3301⟩⟩,⟨⟨⟨Z175,Z3578,Z175,Z175⟩,⟨(R u27 Z945 27),Z5086,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1624,(R (R (R Z7120 u40 40) u71 71) u104 104),Z1624,Z1624⟩,(R Z2803 u102 102)⟩,⟨⟨Z497,Z3903,Z497,Z497⟩,⟨(R u21 Z1151 21),Z5431,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R Z2112 u97 97),(R (R (R Z7652 u35 35) u40 40) u104 104),(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R u121 Z2973 121)⟩,⟨⟨Z684,Z4710,Z684,Z684⟩,⟨Z1345,Z5820,Z1345,Z1345⟩,(R Z2353 u38 38),Z3207⟩,⟨⟨Z787,(R Z4847 u8 8),Z787,Z787⟩,⟨Z1508,(R (R Z6626 u40 40) u104 104),Z1508,Z1508⟩,(R u52 Z2554 52),Z3326⟩⟩,⟨⟨⟨Z287,Z3668,Z287,Z287⟩,⟨(R Z1037 u116 116),Z5120,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1652,Z7242,Z1652,Z1652⟩,Z2855⟩,⟨⟨(R u91 Z550 91),(R Z4043 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1199 u71 71),Z5493,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨Z2214,(R (R (R Z7775 u35 35) u40 40) u104 104),Z2214,Z2214⟩,(R u52 (R u44 Z3066 44) 52)⟩,⟨⟨Z706,(R Z4755 u8 8),Z706,Z706⟩,⟨(R u91 Z1384 91),Z5871,(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2389,Z3257⟩,⟨⟨Z815,(R Z4901 u8 8),Z815,Z815⟩,⟨Z1526,(R Z6804 u4 4),Z1526,Z1526⟩,(R u52 (R u36 Z2650 36) 52),Z3412⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3420,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z820,Z4910,Z820,Z820⟩,⟨Z1535,(R (R (R (R Z6848 u4 4) u35 35) u40 40) u104 104),Z1535,Z1535⟩,(R u52 (R u36 Z2655 36) 52)⟩,⟨⟨(R Z298 u102 102),Z3703,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z5136,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z1658,(R (R Z7269 u40 40) u104 104),Z1658,Z1658⟩,(R u52 Z2860 52)⟩,⟨⟨Z565,Z4130,Z565,Z565⟩,⟨Z1205,Z5507,Z1205,Z1205⟩,⟨(R u44 Z2224 44),(R (R Z7809 u40 40) u104 104),(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R Z3101 u108 108)⟩,⟨⟨Z711,(R Z4761 u8 8),Z711,Z711⟩,⟨(R u91 Z1390 91),(R (R (R Z5999 u4 4) u40 40) u104 104),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2411,Z3263⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3489,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z866 65),Z4962,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1554 27),Z6930,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u37 Z2706 37)⟩,⟨⟨(R (R Z404 u71 71) u104 104),Z3813,(R (R Z404 u71 71) u104 104),(R (R Z404 u71 71) u104 104)⟩,⟨Z1106,Z5210,Z1106,Z1106⟩,⟨(R u37 Z1880 37),(R (R Z7374 u40 40) u104 104),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R Z2909 u104 104)⟩,⟨⟨(R Z617 u108 108),Z4254,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1240,Z5601,Z1240,Z1240⟩,(R u44 Z2242 44),Z3158⟩,⟨⟨Z728,(R Z4793 u8 8),Z728,Z728⟩,⟨(R u91 Z1426 91),Z6326,(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2438,Z3279⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3548,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z921,Z5052,Z921,Z921⟩,⟨(R u91 Z1596 91),(R (R Z7011 u40 40) u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R Z2777 u38 38)⟩,⟨⟨Z478,Z3861,Z478,Z478⟩,⟨Z1138,Z5345,Z1138,Z1138⟩,⟨(R (R Z1983 u35 35) u40 40),Z7509,(R (R Z1983 u35 35) u40 40),(R (R Z1983 u35 35) u40 40)⟩,(R u121 Z2942 121)⟩,⟨⟨Z673,Z4542,Z673,Z673⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5735,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u101 Z2317 101),Z3195⟩,⟨⟨(R Z771 u71 71),(R Z4818 u8 8),(R Z771 u71 71),(R Z771 u71 71)⟩,⟨Z1496,(R (R Z6606 u40 40) u104 104),Z1496,Z1496⟩,(R (R Z2487 u104 104) u108 108),Z3309⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3602,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u91 Z980 91),Z5095,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1635,(R (R (R Z7150 u40 40) u71 71) u104 104),Z1635,Z1635⟩,Z2829⟩,⟨⟨Z506,(R Z3990 u8 8),Z506,Z506⟩,⟨(R u21 Z1162 21),Z5452,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u44 Z2130 44),(R (R Z7666 u40 40) u104 104),(R u44 Z2130 44),(R u44 Z2130 44)⟩,(R u121 Z2978 121)⟩,⟨⟨Z689,(R Z4733 u8 8),Z689,Z689⟩,⟨Z1355,Z5849,Z1355,Z1355⟩,Z2367,Z3219⟩,⟨⟨(R Z799 u8 8),(R Z4856 u8 8),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1513,(R (R (R (R Z6740 u4 4) u40 40) u71 71) u104 104),Z1513,Z1513⟩,(R u98 Z2587 98),Z3372⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3445,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z824,Z4926,Z824,Z824⟩,⟨Z1540,(R (R (R Z6861 u4 4) u40 40) u104 104),Z1540,Z1540⟩,(R u52 (R u36 Z2659 36) 52)⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3746,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z5161,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),(R (R Z7299 u40 40) u104 104),(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102)⟩,(R u52 Z2866 52)⟩,⟨⟨(R u44 Z578 44),Z4163,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1216,Z5538,Z1216,Z1216⟩,⟨(R u44 Z2230 44),(R (R Z7816 u40 40) u104 104),(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u57 Z3112 57)⟩,⟨⟨Z715,(R Z4765 u8 8),Z715,Z715⟩,⟨Z1394,(R (R (R Z6137 u40 40) u71 71) u104 104),Z1394,Z1394⟩,Z2416,Z3267⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3496,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z898,Z4968,Z898,Z898⟩,⟨(R u27 Z1564 27),Z6947,(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u1 Z411 1),Z3818,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1110,Z5294,Z1110,Z1110⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z7426 u40 40) u104 104),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u121 Z2930 121)⟩,⟨⟨(R Z639 u5 5),Z4322,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1244,Z5647,Z1244,Z1244⟩,(R u37 Z2281 37),Z3174⟩,⟨⟨Z735,(R Z4797 u8 8),Z735,Z735⟩,⟨(R u91 Z1430 91),(R (R Z6461 u40 40) u104 104),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2445,Z3283⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3564,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z927,Z5069,Z927,Z927⟩,⟨Z1606,(R (R (R Z7045 u40 40) u71 71) u104 104),Z1606,Z1606⟩,Z2788⟩,⟨⟨Z484,Z3875,Z484,Z484⟩,⟨(R Z1142 u85 85),Z5404,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R (R Z2009 u71 71) u104 104),(R (R Z7540 u40 40) u104 104),(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,(R u57 Z2947 57)⟩,⟨⟨Z677,Z4610,Z677,Z677⟩,⟨Z1321,Z5748,Z1321,Z1321⟩,Z2329,Z3200⟩,⟨⟨(R Z776 u71 71),(R Z4822 u8 8),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1501,(R (R Z6611 u40 40) u104 104),Z1501,Z1501⟩,(R u121 Z2519 121),Z3313⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3615,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u52 Z1004 52),Z5103,(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨Z1644,Z7186,Z1644,Z1644⟩,Z2836⟩,⟨⟨Z510,(R Z4006 u8 8),Z510,Z510⟩,⟨Z1173,Z5462,Z1173,Z1173⟩,⟨(R u98 Z2160 98),(R (R Z7709 u40 40) u104 104),(R u98 Z2160 98),(R u98 Z2160 98)⟩,(R u121 Z2982 121)⟩,⟨⟨Z699,(R Z4740 u8 8),Z699,Z699⟩,⟨(R u27 Z1377 27),Z5853,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R Z2376 u102 102),Z3236⟩,⟨⟨Z805,(R Z4885 u8 8),Z805,Z805⟩,⟨Z1517,(R Z6768 u4 4),Z1517,Z1517⟩,Z2639,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3463,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z828,Z4933,Z828,Z828⟩,⟨Z1544,Z6906,Z1544,Z1544⟩,(R u52 (R u36 Z2663 36) 52)⟩,⟨⟨(R Z326 u5 5),Z3752,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u21 Z1098 21),Z5176,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1811,Z7337,Z1811,Z1811⟩,Z2874⟩,⟨⟨Z602,Z4182,Z602,Z602⟩,⟨(R Z1225 u8 8),Z5569,(R Z1225 u8 8),(R Z1225 u8 8)⟩,(R u44 (R u36 Z2234 36) 44),(R u121 Z3137 121)⟩,⟨⟨Z719,(R Z4777 u8 8),Z719,Z719⟩,⟨(R u27 Z1399 27),Z6174,(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2429,Z3271⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3522,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z908,Z5006,Z908,Z908⟩,⟨(R u27 Z1572 27),(R (R Z6974 u40 40) u104 104),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u101 Z2734 101)⟩,⟨⟨(R u65 Z441 65),Z3825,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1114,Z5315,Z1114,Z1114⟩,⟨(R u101 Z1901 101),(R Z7458 u35 35),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2934 121)⟩,⟨⟨(R Z644 u5 5),Z4407,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1249,Z5659,Z1249,Z1249⟩,(R u37 Z2294 37),Z3180⟩,⟨⟨Z747,(R Z4805 u8 8),Z747,Z747⟩,⟨(R u21 Z1461 21),(R (R Z6501 u40 40) u104 104),(R u21 Z1461 21),(R u21 Z1461 21)⟩,(R u44 Z2454 44),Z3293⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3572,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z933,Z5083,Z933,Z933⟩,⟨Z1621,(R (R (R Z7087 u40 40) u71 71) u104 104),Z1621,Z1621⟩,Z2797⟩,⟨⟨Z491,Z3881,Z491,Z491⟩,⟨(R Z1146 u85 85),Z5412,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u121 Z2100 121),(R (R Z7545 u40 40) u104 104),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u57 Z2952 57)⟩,⟨⟨Z681,Z4666,Z681,Z681⟩,⟨Z1329,Z5752,Z1329,Z1329⟩,Z2345,Z3204⟩,⟨⟨Z781,(R Z4835 u8 8),Z781,Z781⟩,⟨Z1505,(R (R Z6620 u40 40) u104 104),Z1505,Z1505⟩,Z2541,Z3317⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3663,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1027,Z5111,Z1027,Z1027⟩,⟨Z1649,(R (R Z7207 u40 40) u104 104),Z1649,Z1649⟩,Z2850⟩,⟨⟨(R u91 Z544 91),(R Z4034 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1196 u85 85),Z5484,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R Z2166 u108 108),(R (R (R Z7771 u35 35) u40 40) u104 104),(R Z2166 u108 108),(R Z2166 u108 108)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z703,(R Z4752 u8 8),Z703,Z703⟩,⟨(R u91 Z1381 91),Z5863,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R Z2381 u102 102),Z3246⟩,⟨⟨Z810,(R Z4898 u8 8),Z810,Z810⟩,⟨Z1521,(R Z6795 u4 4),Z1521,Z1521⟩,(R Z2645 u116 116),Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3471,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u1 Z840 1),Z4953,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1550,Z6920,Z1550,Z1550⟩,(R u52 (R u36 Z2667 36) 52)⟩,⟨⟨Z396,Z3773,Z396,Z396⟩,⟨(R u21 Z1102 21),Z5187,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R (R Z1815 u97 97) u100 100),Z7351,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,Z2894⟩,⟨⟨(R Z613 u108 108),Z4239,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1233,Z5583,Z1233,Z1233⟩,(R u44 (R u36 Z2238 36) 44),(R u121 Z3144 121)⟩,⟨⟨Z724,(R Z4786 u8 8),Z724,Z724⟩,⟨(R u91 Z1422 91),(R (R Z6262 u40 40) u104 104),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2433,Z3275⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3540,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z913,Z5033,Z913,Z913⟩,⟨(R u91 Z1586 91),(R (R Z6984 u40 40) u104 104),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2764⟩,⟨⟨Z455,Z3837,Z455,Z455⟩,⟨Z1134,Z5334,Z1134,Z1134⟩,⟨Z1958,(R (R Z7466 u40 40) u104 104),Z1958,Z1958⟩,(R u121 Z2938 121)⟩,⟨⟨Z669,Z4486,Z669,Z669⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5690,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R u101 Z2310 101),Z3188⟩,⟨⟨Z754,(R Z4810 u8 8),Z754,Z754⟩,⟨Z1477,(R (R (R Z6569 u35 35) u40 40) u104 104),Z1477,Z1477⟩,Z2477,Z3302⟩⟩,⟨⟨⟨Z181,Z3579,Z181,Z181⟩,⟨(R u91 Z964 91),Z5088,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1626,(R (R (R (R Z7137 u35 35) u40 40) u71 71) u104 104),Z1626,Z1626⟩,(R Z2804 u102 102)⟩,⟨⟨Z498,(R Z3974 u8 8),Z498,Z498⟩,⟨(R u21 Z1152 21),Z5432,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2117,(R (R Z7661 u40 40) u104 104),Z2117,Z2117⟩,(R u121 Z2974 121)⟩,⟨⟨Z685,Z4714,Z685,Z685⟩,⟨Z1347,Z5832,Z1347,Z1347⟩,(R Z2354 u38 38),Z3208⟩,⟨⟨Z789,(R Z4850 u8 8),Z789,Z789⟩,⟨Z1509,(R (R Z6628 u40 40) u104 104),Z1509,Z1509⟩,(R u98 Z2573 98),Z3327⟩⟩,⟨⟨⟨Z294,Z3670,Z294,Z294⟩,⟨(R Z1038 u116 116),Z5124,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1653,Z7246,Z1653,Z1653⟩,Z2856⟩,⟨⟨(R u91 Z554 91),(R Z4046 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R (R Z1200 u71 71) u85 85),Z5503,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R Z2217 u108 108),(R (R Z7803 u40 40) u104 104),(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u52 (R u44 Z3069 44) 52)⟩,⟨⟨Z707,(R Z4756 u8 8),Z707,Z707⟩,⟨(R u91 Z1385 91),Z5872,(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2398,Z3258⟩,⟨⟨Z816,(R Z4902 u8 8),Z816,Z816⟩,⟨Z1528,(R (R (R Z6821 u4 4) u40 40) u104 104),Z1528,Z1528⟩,(R u52 Z2651 52),Z3413⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28734 ok28734)
