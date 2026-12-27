import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s41293 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293449) (lf 8707755005684329529380) (lf 57349)) (node (lf 95119098552453) (lf 1135001674298916888) (lf 95119098552453) (lf 95119098552453)) (node (lf 5839118407) (lf 1112518859460280328) (lf 5839118407) (lf 5839118407)) (node (lf 16040943843) (lf 9445624753240890982408) (lf 16040943843) (lf 16040943843))) (node (node (lf 1206980094170578948) (lf 3211601) (lf 9445732868219250393148) (lf 1206980094170578948)) (node (lf 1062952877763625100) (lf 8486511165991677591580) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1098999269653364884) (lf 98417028956192) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 70926084153393) (lf 8117414146134136815628) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 18143619751945) (lf 1080962874132160564) (lf 18143619751945) (lf 18143619751945)) (node (lf 1466519) (lf 1135006073687605300) (lf 1466519) (lf 1466519)) (node (lf 9298167940976811344028) (lf 1153057307581481030) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8121032761) (lf 8117459186528457113620) (lf 8121032761) (lf 8121032761))) (node (node (lf 1302559) (lf 131953475846196) (lf 1302559) (lf 1302559)) (node (lf 7084401006900703232156) (lf 8855446067257749012544) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 9445746397716005126304) (lf 891797397742075912) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 141304358887647) (lf 122056126300254) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 89070240841860) (lf 3211553) (lf 936857579513495594) (lf 89070240841860)) (node (lf 11745435815) (lf 9298122867041077215256) (lf 11745435815) (lf 11745435815)) (node (lf 7047012361) (lf 891811141905858572) (lf 7047012361) (lf 7047012361)) (node (lf 139104396091621) (lf 1062924286098735112) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10403094675) (lf 3391845) (lf 9445723866517553774662) (lf 10403094675)) (node (lf 62125695688745) (lf 9150666011339979096094) (lf 62125695688745) (lf 62125695688745)) (node (lf 8120967255) (lf 1071955128611618852) (lf 8120967255) (lf 8120967255)) (node (lf 1085498367919390896) (lf 8707800028486463782924) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 828750302635262088) (lf 136349643374616) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12416622745) (lf 1117009267364134996) (lf 12416622745) (lf 12416622745)) (node (lf 123710025195735) (lf 1153042462899437660) (lf 123710025195735) (lf 123710025195735)) (node (lf 17114816747) (lf 1071938082557460500) (lf 17114816747) (lf 17114816747))) (node (node (lf 18144022470681) (lf 123159530176596) (lf 18144022470681) (lf 18144022470681)) (node (lf 12953575583) (lf 8486511197877514797142) (lf 12953575583) (lf 12953575583)) (node (lf 13134604255219359170596) (lf 720650714149552136) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 70927023808609) (lf 792721502327144480) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1220741) (lf 3326251) (lf 8191246178216592326704) (lf 1220741)) (node (lf 57727649128457) (lf 7084306414808068325404) (lf 57727649128457) (lf 57727649128457)) (node (lf 6375989319) (lf 1112497969544347668) (lf 6375989319) (lf 6375989319)) (node (lf 110621361578709332567638062) (lf 8781316788803793485836) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 86321931657363) (lf 3457393) (lf 999913473465630800) (lf 86321931657363)) (node (lf 1080961229026328744) (lf 7084387486198430908456) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 6376104027) (lf 1112510066051481648) (lf 6376104027) (lf 6376104027)) (node (lf 2056403) (lf 891797398547382292) (lf 2056403) (lf 2056403))) (node (node (lf 51131384602653) (lf 123155906297886) (lf 51131384602653) (lf 51131384602653)) (node (lf 1126004373065261234) (lf 1080990365949755494) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 53332690051153) (lf 5903588682303826657288) (lf 53332690051153) (lf 53332690051153)) (node (lf 114852675792889672121417788) (lf 108861986488362) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 123705863954585) (lf 138555109113976) (lf 123705863954585) (lf 123705863954585)) (node (lf 70922862469153) (lf 9150666049822886068324) (lf 70922862469153) (lf 70922862469153)) (node (lf 1108012517094375590) (lf 846751500763217928) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 116061638510497148122693696) (lf 8191291205416773091360) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))) (node (node (node (lf 2751668233) (lf 3440955) (lf 8191246184813662093372) (lf 2751668233)) (node (lf 10994736881380318601226) (lf 7084333436405832597532) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 14295916691) (lf 114361223037008) (lf 14295916691) (lf 14295916691)) (node (lf 70926084202605) (lf 8191075021639542636556) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 7822230218758660702340) (lf 3359103) (lf 1062971565098729566) (lf 7822230218758660702340)) (node (lf 103916265447573) (lf 9371972902526925963304) (lf 103916265447573) (lf 103916265447573)) (node (lf 12839366271999406669852) (lf 1071960077420576828) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16980549861) (lf 7674584206371291693076) (lf 16980549861) (lf 16980549861))) (node (node (lf 88521223348365) (lf 11678351406) (lf 88521223348365) (lf 88521223348365)) (node (lf 11658900734477227950108) (lf 8265006135112823734324) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 6510223393) (lf 666607514460258312) (lf 6510223393) (lf 6510223393)) (node (lf 139104127525053) (lf 999907979262935110) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 11208532131) (lf 8264852997332330070040) (lf 11208532131) (lf 11208532131)) (node (lf 141300197695649) (lf 1112479277041090568) (lf 141300197695649) (lf 141300197695649)) (node (lf 8121032805) (lf 8781442887394336833544) (lf 8121032805) (lf 8121032805)) (node (lf 141303956250849) (lf 1153009474127855648) (lf 141303956250849) (lf 141303956250849))))) (node (node (node (node (lf 155655) (lf 3260685) (lf 936838889426518052) (lf 155655)) (node (lf 99517413499013) (lf 7896017195049270280216) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217821735768159698950) (lf 1112519958971924488) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 68727060930661) (lf 8707800026287440527368) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 11544002701) (lf 3359067) (lf 8781713131959281877052) (lf 11544002701)) (node (lf 34637904994347) (lf 9371954881531346681884) (lf 34637904994347) (lf 34637904994347)) (node (lf 118211661586583) (lf 806241101328810020) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303419363565) (lf 8781496932788888633356) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 88520954929301) (lf 1144037459110920203) (lf 88520954929301) (lf 88520954929301)) (node (lf 1368215) (lf 1080966176693944378) (lf 1368215) (lf 1368215)) (node (lf 1826911) (lf 1112511167710609488) (lf 1826911) (lf 1826911)) (node (lf 1153058410315284664) (lf 8781541973183208931348) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 105014166282395) (lf 125356808634426) (lf 105014166282395) (lf 105014166282395)) (node (lf 9298010295745849426076) (lf 9298194946625347829824) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15504023779) (lf 84671522996232) (lf 15504023779) (lf 15504023779)) (node (lf 140203773386943) (lf 129752707727464) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 2483101701) (lf 3195173) (lf 990906273405468714) (lf 2483101701)) (node (lf 15503515811) (lf 9371954879332323426328) (lf 15503515811) (lf 15503515811)) (node (lf 860169) (lf 936825696293617676) (lf 860169) (lf 860169)) (node (lf 1080994218402152620) (lf 9445795890026731372552) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 7748434236364146507923) (lf 3178861) (lf 9445732873716808532038) (lf 7748434236364146507923)) (node (lf 11216124835161333678120) (lf 954857690277511208) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 8120885273) (lf 114361222430762) (lf 8120885273) (lf 8120885273)) (node (lf 1007733) (lf 990868890815528972) (lf 1007733) (lf 1007733))) (node (node (lf 102814874558611) (lf 11544002588) (lf 102814874558611) (lf 102814874558611)) (node (lf 16711688377) (lf 1117010366875762774) (lf 16711688377) (lf 16711688377)) (node (lf 123710025162911) (lf 1153057309192093790) (lf 123710025162911) (lf 123710025162911)) (node (lf 16846119099) (lf 891800697484918816) (lf 16846119099) (lf 16846119099))) (node (node (lf 53328528793625) (lf 136353804124246) (lf 53328528793625) (lf 53328528793625)) (node (lf 17114325179) (lf 9150666042126304673878) (lf 17114325179) (lf 17114325179)) (node (lf 16443613413) (lf 738665108498317320) (lf 16443613413) (lf 16443613413)) (node (lf 70927023611969) (lf 8191201133424225517600) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1122439) (lf 3260721) (lf 936845486496284720) (lf 1122439)) (node (lf 97318121824393) (lf 8855193845887406506012) (lf 97318121824393) (lf 97318121824393)) (node (lf 6510223439) (lf 98416223649812) (lf 6510223439) (lf 6510223439)) (node (lf 132507192058031) (lf 846761401736724492) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117108525670547) (lf 3539315) (lf 1062963868517335120) (lf 117108525670547)) (node (lf 434227) (lf 8855301938875533361192) (lf 434227) (lf 434227)) (node (lf 14832853203) (lf 1153019922709741616) (lf 14832853203) (lf 14832853203)) (node (lf 1728691) (lf 6493974571253223391252) (lf 1728691) (lf 1728691))) (node (node (lf 51131384569869) (lf 95668786282536) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738222026805) (lf 1144046258291196016) (lf 35738222026805) (lf 35738222026805)) (node (lf 8657838175) (lf 6936606350433440595976) (lf 8657838175) (lf 8657838175)) (node (lf 141304224768189) (lf 936845489851727920) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 123708011454621) (lf 774704908015468568) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115691421857) (lf 9372081028500401651824) (lf 106115691421857) (lf 106115691421857)) (node (lf 66527500755045) (lf 999873890375516168) (lf 66527500755045) (lf 66527500755045)) (node (lf 141304359002353) (lf 9445669802431304302624) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 756688309476966532) (lf 3309885) (lf 9445624781828193304636) (lf 756688309476966532)) (node (lf 130304007577765) (lf 9150395794262824747036) (lf 130304007577765) (lf 130304007577765)) (node (lf 981902380739747986) (lf 135804451242076) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 62129856913489) (lf 6493992581253686394892) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10268893331) (lf 3506559) (lf 9445804944504986124382) (lf 10268893331)) (node (lf 9002857885867424759972) (lf 9150666016837537234984) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709890978005) (lf 1112503470458011718) (lf 123709890978005) (lf 123709890978005)) (node (lf 16443547829) (lf 936830091722571796) (lf 16443547829) (lf 16443547829))) (node (node (lf 121506840682637) (lf 14228488276) (lf 121506840682637) (lf 121506840682637)) (node (lf 103916399599773) (lf 8855446060660679245876) (lf 103916399599773) (lf 103916399599773)) (node (lf 141302345490653) (lf 7674512142180183867400) (lf 141302345490653) (lf 141302345490653)) (node (lf 9445872513899808129212) (lf 1153030366593810502) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1351717) (lf 8412471985918548705304) (lf 1351717) (lf 1351717)) (node (lf 9445602264933595545760) (lf 1112485874110955528) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 66528037642281) (lf 8117414143935113560072) (lf 66528037642281) (lf 66528037642281)) (node (lf 9482770506747171700928) (lf 90166933143588) (lf 9482770506747171700928) (lf 9482770506747171700928))))) (node (node (node (node (lf 548899) (lf 3195157) (lf 990882084955062308) (lf 548899)) (node (lf 8412526040113757855906) (lf 8265006119719660945432) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15436669062) (lf 98416626597900) (lf 15436669062) (lf 15436669062)) (node (lf 1639378441399517284) (lf 990866691792273416) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1294470) (lf 3277149) (lf 936857581124190278) (lf 1294470)) (node (lf 12819243183) (lf 9150666010240467468316) (lf 12819243183) (lf 12819243183)) (node (lf 1108003719927611542) (lf 936847139790258212) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141303419363505) (lf 8191246158425383026700) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 101715631349909) (lf 11543969816) (lf 101715631349909) (lf 101715631349909)) (node (lf 4362543157) (lf 1035933478955040832) (lf 4362543157) (lf 4362543157)) (node (lf 69825364451415) (lf 1112518864292118608) (lf 69825364451415) (lf 69825364451415)) (node (lf 8523849851) (lf 936830093333495828) (lf 8523849851) (lf 8523849851))) (node (node (lf 14966595743) (lf 139650460008506) (lf 14966595743) (lf 14966595743)) (node (lf 4362592287) (lf 9298276011418640646208) (lf 4362592287) (lf 4362592287)) (node (lf 15504007331) (lf 6051252706886319079432) (lf 15504007331) (lf 15504007331)) (node (lf 9445881518900173848766) (lf 7674584212968361459744) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 9463472261) (lf 3326245) (lf 1071971067906097194) (lf 9463472261)) (node (lf 1384489) (lf 9150666008041444212760) (lf 1384489) (lf 1384489)) (node (lf 876611) (lf 98415686778892) (lf 876611) (lf 876611)) (node (lf 1957999) (lf 6051198665889813790732) (lf 1957999) (lf 1957999))) (node (node (lf 46732801155093) (lf 3309933) (lf 8781713137456840015942) (lf 46732801155093)) (node (lf 132503030849709) (lf 1080958479844114472) (lf 132503030849709) (lf 132503030849709)) (node (lf 696345) (lf 12013338666) (lf 696345) (lf 696345)) (node (lf 2007267) (lf 8781650055176219508748) (lf 2007267) (lf 2007267))) (node (node (lf 981886983818403986) (lf 123155772080156) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 9150449853405299277976) (lf 1117015864433901664) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 140202699579551) (lf 135805658841192) (lf 140202699579551) (lf 140202699579551)) (node (lf 70926889492573) (lf 87971265839136) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10625612834976808796184) (lf 131956428636256) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 9371810785588751483038) (lf 9150666047623862812768) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1892455) (lf 7674584199774221926408) (lf 1892455) (lf 1892455)) (node (lf 70926889525345) (lf 7674737335355692335136) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 1237127) (lf 3391797) (lf 8191345257408394657840) (lf 1237127)) (node (lf 101716705222793) (lf 864785696924631068) (lf 101716705222793) (lf 101716705222793)) (node (lf 1835217) (lf 1071955127537877012) (lf 1835217) (lf 1835217)) (node (lf 140203773452463) (lf 999883789067599884) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117108525703317) (lf 3449251) (lf 9445795929609149972560) (lf 117108525703317)) (node (lf 1532083) (lf 8855401018067335692328) (lf 1532083) (lf 1532083)) (node (lf 16846151899) (lf 936852088599216188) (lf 16846151899) (lf 16846151899)) (node (lf 8121131061) (lf 8117288049742616723476) (lf 8121131061) (lf 8121131061))) (node (node (lf 103914654638235) (lf 117659019165736) (lf 103914654638235) (lf 103914654638235)) (node (lf 68723570860085) (lf 8412580084404233699374) (lf 68723570860085) (lf 68723570860085)) (node (lf 70925010329633) (lf 8190984947447971807240) (lf 70925010329633) (lf 70925010329633)) (node (lf 141304224719085) (lf 936852086921494588) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8265006124671624773784) (lf 7895909108658213191704) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 141300197744801) (lf 806225706286743560) (lf 141300197744801) (lf 141300197744801)) (node (lf 7584161895) (lf 1152996279987814408) (lf 7584161895) (lf 7584161895)) (node (lf 141304358904001) (lf 8781641058972081029152) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 92369178402950) (lf 3547567) (lf 9445669817824467091516) (lf 92369178402950)) (node (lf 103915460010125) (lf 8265006121918684200988) (lf 103915460010125) (lf 103915460010125)) (node (lf 6241820693) (lf 130853897453678) (lf 6241820693) (lf 6241820693)) (node (lf 62129856716849) (lf 891789696731267084) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10671546515) (lf 16107044875) (lf 10671546515) (lf 10671546515)) (node (lf 93696104730989123072213014) (lf 9372080988917983051816) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 121510733455517) (lf 1112511167039520838) (lf 121510733455517) (lf 121510733455517)) (node (lf 974951) (lf 7674638249566820237332) (lf 974951) (lf 974951))) (node (node (lf 121508719730837) (lf 16644407416) (lf 121508719730837) (lf 121508719730837)) (node (lf 106115557138589) (lf 9372026952319524274228) (lf 106115557138589) (lf 106115557138589)) (node (lf 141302345490593) (lf 8707529810309797806088) (lf 141302345490593) (lf 141302345490593)) (node (lf 70927023726687) (lf 1062963871604375632) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 10773348921001831055364) (lf 810742501127651352) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 581699) (lf 936847137911209992) (lf 581699) (lf 581699)) (node (lf 7449976939) (lf 8781496930589865377800) (lf 7449976939) (lf 7449976939)) (node (lf 9482761497348356702400) (lf 8191147092427720228900) (lf 9482761497348356702400) (lf 9482761497348356702400))))) (node (node (node (node (lf 1335429) (lf 3490077) (lf 1153011673151111204) (lf 1335429)) (node (lf 8412526040113757855876) (lf 9150539907251877609496) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7047094343) (lf 98415686270988) (lf 7047094343) (lf 7047094343)) (node (lf 132507057873069) (lf 999873891047030792) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1204243) (lf 3211615) (lf 8191345269503022563398) (lf 1204243)) (node (lf 16040583343) (lf 9372062967922403770396) (lf 16040583343) (lf 16040583343)) (node (lf 712789) (lf 999897534573559844) (lf 712789) (lf 712789)) (node (lf 132507057660081) (lf 9445624755439914237964) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 720660063086346376) (lf 105563317338136) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 8120705081) (lf 1144019870012129344) (lf 8120705081) (lf 8120705081)) (node (lf 105785658228184424664186958) (lf 1153057308252569680) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 17114833147) (lf 990873288862040084) (lf 17114833147) (lf 17114833147))) (node (node (lf 14966579351) (lf 131954281152576) (lf 14966579351) (lf 14966579351)) (node (lf 8523341871) (lf 9150548947436481200212) (lf 8523341871) (lf 8523341871)) (node (lf 59930430972003) (lf 7305631303900850290696) (lf 59930430972003) (lf 59930430972003)) (node (lf 70927023841393) (lf 999887084515049504) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 10000375941) (lf 3195179) (lf 846773493948710960) (lf 10000375941)) (node (lf 57727649128485) (lf 7084261378811794538524) (lf 57727649128485) (lf 57727649128485)) (node (lf 1917146) (lf 1071955127001006092) (lf 1917146) (lf 1917146)) (node (lf 69826438291503) (lf 7674512144379207122956) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 83418980732527781374738436) (lf 3285391) (lf 990906274210873424) (lf 83418980732527781374738436)) (node (lf 132503030833321) (lf 6862999535715749363752) (lf 132503030833321) (lf 132503030833321)) (node (lf 8120967193) (lf 846775148047990832) (lf 8120967193) (lf 8120967193)) (node (lf 2023651) (lf 1152998479011577868) (lf 2023651) (lf 2023651))) (node (node (lf 33537319477269) (lf 136349911810076) (lf 33537319477269) (lf 33537319477269)) (node (lf 105016045559963) (lf 1080989266438127716) (lf 105016045559963) (lf 105016045559963)) (node (lf 1144037465621446814) (lf 1153051258992459884) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 68726792364093) (lf 891802896508174372) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10625756967207516209176) (lf 138553766936676) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 35738221944865) (lf 9372063005305799114848) (lf 35738221944865) (lf 35738221944865)) (node (lf 131407143526599) (lf 8707601867903835865096) (lf 131407143526599) (lf 131407143526599)) (node (lf 70926621089857) (lf 8707755003485306273824) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 13356032135) (lf 3408183) (lf 1071953475720249392) (lf 13356032135)) (node (lf 828755251310133384) (lf 1080958479038808092) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 6107603027) (lf 98418103107632) (lf 6107603027) (lf 6107603027)) (node (lf 1144046262788341934) (lf 6936696424625011425292) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 117110136348821) (lf 3391869) (lf 9445732885811436437596) (lf 117110136348821)) (node (lf 33538661720085) (lf 9371954888128416448552) (lf 33538661720085) (lf 33538661720085)) (node (lf 9224371956933029675162) (lf 1112511166368432188) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980582645) (lf 8781370836397368541204) (lf 16980582645) (lf 16980582645))) (node (node (lf 121506572230805) (lf 131952670539816) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723839311901) (lf 9371972905825460846638) (lf 68723839311901) (lf 68723839311901)) (node (lf 70925010313297) (lf 9445363544462503018504) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304224522429) (lf 1071960075742855228) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1335331) (lf 8855139800492854706200) (lf 1335331) (lf 1335331)) (node (lf 141300197728433) (lf 84671523119112) (lf 141300197728433) (lf 141300197728433)) (node (lf 7047274537) (lf 8117360100739585015816) (lf 7047274537) (lf 7047274537)) (node (lf 141304224751809) (lf 8781650066171335786528) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1155085) (lf 3260747) (lf 9445723861019995635772) (lf 1155085)) (node (lf 846773498580074636) (lf 9298023790048298139676) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16443482325) (lf 936847139521822752) (lf 16443482325) (lf 16443482325)) (node (lf 70926084186193) (lf 7674638245168773726220) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 14429642887) (lf 1008892084880957468) (lf 14429642887) (lf 14429642887)) (node (lf 1515671) (lf 864790096044884020) (lf 1515671) (lf 1515671)) (node (lf 139103322218653) (lf 1112518863621029958) (lf 139103322218653) (lf 139103322218653)) (node (lf 2023639) (lf 8191201126827155750932) (lf 2023639) (lf 2023639))) (node (node (lf 8117414157133615939732) (lf 131953073193006) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 103915996946589) (lf 9298239979323086733370) (lf 103915996946589) (lf 103915996946589)) (node (lf 141302345375905) (lf 738675010411200520) (lf 141302345375905) (lf 141302345375905)) (node (lf 115457138711701987074490430) (lf 120956614672476) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 99517413499043) (lf 1008900884732313624) (lf 99517413499043) (lf 99517413499043)) (node (lf 1867908) (lf 1112511162878771208) (lf 1867908) (lf 1867908)) (node (lf 7449960491) (lf 8191246156226359771144) (lf 7449960491) (lf 7449960491)) (node (lf 3547567) (lf 7674737337554715590692) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155653) (lf 3178765) (lf 8781541981979301953572) (lf 155653)) (node (lf 125905692598437) (lf 1144008873553674264) (lf 125905692598437) (lf 125905692598437)) (node (lf 6912860231) (lf 1071931485487259656) (lf 6912860231) (lf 6912860231)) (node (lf 16846282987) (lf 8117504215927661133832) (lf 16846282987) (lf 16846282987))) (node (node (lf 94568470126724) (lf 3293521) (lf 1062952873401057340) (lf 94568470126724)) (node (lf 8707709976289488437388) (lf 8855446047466539712540) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1761367) (lf 1062947929088426016) (lf 1761367) (lf 1761367)) (node (lf 62129454063665) (lf 8191201122429109239820) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2214797333) (lf 1080987063388209219) (lf 2214797333) (lf 2214797333)) (node (lf 1564839) (lf 1144013272942362676) (lf 1564839) (lf 1564839)) (node (lf 1135030266232520860) (lf 990906279244038224) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 113643749955258445950943288) (lf 8191246162823429537812) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1288081174635470870) (lf 138550545711156) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 9298023808194401697964) (lf 9150593972437638709312) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1153045214564843680) (lf 936833394015862792) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 141304358887615) (lf 1062971568185770078) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1089541) (lf 3277089) (lf 990900775847247914) (lf 1089541)) (node (lf 11342766215) (lf 9371909843336049639448) (lf 11342766215) (lf 11342766215)) (node (lf 860241) (lf 1112497969007476748) (lf 860241) (lf 860241)) (node (lf 132507057823917) (lf 1071931485487693832) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14161191059) (lf 3424613) (lf 999907975907491910) (lf 14161191059)) (node (lf 62126769446959) (lf 783720904437121064) (lf 62126769446959) (lf 62126769446959)) (node (lf 6510272537) (lf 1153019921904435236) (lf 6510272537) (lf 6510272537)) (node (lf 9445818464107209818288) (lf 8781587004781436207116) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 87421711769747) (lf 138548666662936) (lf 87421711769747) (lf 87421711769747)) (node (lf 16711622837) (lf 1008923975818674262) (lf 16711622837) (lf 16711622837)) (node (lf 140202833862875) (lf 122057804021854) (lf 140202833862875) (lf 140202833862875)) (node (lf 17114816731) (lf 1153002877058088980) (lf 17114816731) (lf 17114816731))) (node (node (lf 35736342749213) (lf 123159664394326) (lf 35736342749213) (lf 35736342749213)) (node (lf 17114341567) (lf 8855446079352376918102) (lf 17114341567) (lf 17114341567)) (node (lf 15906676963) (lf 8707583853505326350344) (lf 15906676963) (lf 15906676963)) (node (lf 70927023808577) (lf 8707655924293503942688) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1351813) (lf 3178801) (lf 891809490222497840) (lf 1351813)) (node (lf 89464347826474012186542088) (lf 8264898035527627112476) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 7449731143) (lf 936847138716516372) (lf 7449731143) (lf 7449731143)) (node (lf 132507192090855) (lf 9445399575458545303564) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 99516071190675) (lf 3482023) (lf 8707863116264642429008) (lf 99516071190675)) (node (lf 1080969475564880044) (lf 8264979106917989695528) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 8255152219) (lf 98418102698032) (lf 8255152219) (lf 8255152219)) (node (lf 2056371) (lf 936833394821169172) (lf 2056371) (lf 2056371))) (node (node (lf 33537050976269) (lf 131951999451166) (lf 33537050976269) (lf 33537050976269)) (node (lf 1126003273486450842) (lf 1117019162968784998) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 70925010329693) (lf 6051162634893771505672) (lf 70925010329693) (lf 70925010329693)) (node (lf 114852565098911132447113276) (lf 114359544709162) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 123708011454623) (lf 139654620758136) (lf 123708011454623) (lf 123708011454623)) (node (lf 96718788228421268288241696) (lf 9150666050922397696102) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1108016365720617126) (lf 891787497708011528) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 116061638510494949099438144) (lf 936836690403262496) (lf 116061638510494949099438144) (lf 116061638510494949099438144)))) (node (node (node (lf 9740061028098481635332) (lf 3506491) (lf 891816087292264508) (lf 9740061028098481635332)) (node (lf 10994736881380117200906) (lf 8855220867485170778140) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14698602707) (lf 114359545028688) (lf 14698602707) (lf 14698602707)) (node (lf 62129856946257) (lf 720652913172807692) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7822230220957683957892) (lf 3383707) (lf 1153043558988316766) (lf 7822230220957683957892)) (node (lf 101716973625493) (lf 8855473075661373751336) (lf 101716973625493) (lf 101716973625493)) (node (lf 12839492374438441861148) (lf 1153024870713393212) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16980549845) (lf 8117306064141126238228) (lf 16980549845) (lf 16980549845))) (node (node (lf 103914654638229) (lf 12081004596) (lf 103914654638229) (lf 103914654638229)) (node (lf 11658900736126696718364) (lf 8855301945472603127860) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 8657838113) (lf 6493920521460625080328) (lf 8657838113) (lf 8657838113)) (node (lf 9445872513900345131228) (lf 108861986766918) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 15235063971) (lf 774711505085333528) (lf 15235063971) (lf 15235063971)) (node (lf 141300197630113) (lf 98415417835528) (lf 141300197630113) (lf 141300197630113)) (node (lf 66527500738601) (lf 9445525674049088651272) (lf 66527500738601) (lf 66527500738601)) (node (lf 141303956119745) (lf 9445795903220870905888) (lf 141303956119745) (lf 141303956119745))))) (node (node (node (node (lf 286727) (lf 3293453) (lf 8707800041680603316260) (lf 286727)) (node (lf 125906229502117) (lf 9297969744653746339864) (lf 125906229502117) (lf 125906229502117)) (node (lf 127008023044231) (lf 1153019920025387016) (lf 127008023044231) (lf 127008023044231)) (node (lf 13429788193594314408036) (lf 8781587002582412951560) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 94568470126724) (lf 3178845) (lf 9445804925813288452156) (lf 94568470126724)) (node (lf 61026184060971) (lf 8855464061865049227292) (lf 61026184060971) (lf 61026184060971)) (node (lf 122609976533143) (lf 891811143516471332) (lf 122609976533143) (lf 122609976533143)) (node (lf 132507192107217) (lf 9445579719443640451084) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 84122774184073) (lf 1144037459110920259) (lf 84122774184073) (lf 84122774184073)) (node (lf 2023591) (lf 1135009372222488634) (lf 2023591) (lf 2023591)) (node (lf 69825498701911) (lf 114361222627408) (lf 69825498701911) (lf 69825498701911)) (node (lf 136905708437688) (lf 9445624759837960749076) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 122606352326811) (lf 126456320278586) (lf 122606352326811) (lf 122606352326811)) (node (lf 9298023808193998979228) (lf 9150666030031676768320) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15772459235) (lf 1062934183582466056) (lf 15772459235) (lf 15772459235)) (node (lf 9445881521099734106334) (lf 130852219371624) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1409392645) (lf 3227941) (lf 999913472794427434) (lf 1409392645)) (node (lf 11745419399) (lf 8486529178191163850776) (lf 11745419399) (lf 11745419399)) (node (lf 745551) (lf 1112503466565697548) (lf 745551) (lf 745551)) (node (lf 1135039063399415980) (lf 9445804897225986129928) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 1220629) (lf 3195245) (lf 1062958370959196230) (lf 1220629)) (node (lf 1369155862660497448) (lf 1008900885806055464) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 8120967253) (lf 135803645329450) (lf 8120967253) (lf 8120967253)) (node (lf 111830139851395718072385586) (lf 8781641047976964751372) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 837756402579759250) (lf 98966515908636) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12416524441) (lf 1144031964640034902) (lf 12416524441) (lf 12416524441)) (node (lf 140202833862815) (lf 129754385449064) (lf 140202833862815) (lf 140202833862815)) (node (lf 9372081034554964132026) (lf 936836693758705696) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 53330676293663) (lf 139652339056726) (lf 53330676293663) (lf 53330676293663)) (node (lf 12819226783) (lf 9298239994716249522262) (lf 12819226783) (lf 12819226783)) (node (lf 15906676901) (lf 6493992579054663139336) (lf 15906676901) (lf 15906676901)) (node (lf 70926889590897) (lf 8707709967489032486944) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 10134560903) (lf 3309873) (lf 8707800048277673082928) (lf 10134560903)) (node (lf 101716705222821) (lf 9150341751067296202780) (lf 101716705222821) (lf 101716705222821)) (node (lf 7583965263) (lf 135799618994196) (lf 7583965263) (lf 7583965263)) (node (lf 140203907735727) (lf 891797398010511372) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 117110136283283) (lf 3252619) (lf 1071971067906293840) (lf 117110136283283)) (node (lf 483379) (lf 9150449844055423057960) (lf 483379) (lf 483379)) (node (lf 16846135515) (lf 1153057306105086000) (lf 16846135515) (lf 16846135515)) (node (lf 9224480056518695862450) (lf 6936696429023057936404) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10478164998020239958036) (lf 98967321215016) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 35738222026781) (lf 1135043457082949752) (lf 35738222026781) (lf 35738222026781)) (node (lf 6510338081) (lf 7305541231908302716936) (lf 6510338081) (lf 6510338081)) (node (lf 139105067180253) (lf 990888685380272176) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 123708011454617) (lf 6641530511643681980440) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197744829) (lf 9372081032898448162936) (lf 141300197744829) (lf 141300197744829)) (node (lf 7047274597) (lf 74773770354696) (lf 7047274597) (lf 7047274597)) (node (lf 141304359002337) (lf 8191345248612301635616) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 83572078723204) (lf 3350935) (lf 8191291220809935880252) (lf 83572078723204)) (node (lf 103915728511117) (lf 9297969746852769595420) (lf 103915728511117) (lf 103915728511117)) (node (lf 1744981) (lf 12013748328) (lf 1744981) (lf 1744981)) (node (lf 62129856913457) (lf 7305649320498383061004) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10671562903) (lf 3211649) (lf 1071986461069115496) (lf 10671562903)) (node (lf 9002857885867424759956) (lf 9298239969427482083368) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 139103322218715) (lf 990900781685899334) (lf 139103322218715) (lf 139103322218715)) (node (lf 16443416757) (lf 990873288056324116) (lf 16443416757) (lf 16443416757))) (node (node (lf 121508719763613) (lf 14362706006) (lf 121508719763613) (lf 121508719763613)) (node (lf 139100906021037) (lf 9298167918430513791028) (lf 139100906021037) (lf 139100906021037)) (node (lf 123710025212065) (lf 8117233999950018412552) (lf 123710025212065) (lf 123710025212065)) (node (lf 9335178535360133824700) (lf 990906277566316624) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 29139809902627) (lf 8486258962213521129496) (lf 29139809902627) (lf 29139809902627)) (node (lf 9445602264933595480224) (lf 846775145363636232) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 7584161833) (lf 8191201120230085984264) (lf 7584161833) (lf 7584161833)) (node (lf 9482770506747171569856) (lf 7305703376888051138596) (lf 9482770506747171569856) (lf 9482770506747171569856))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227925) (lf 999889284209819684) (lf 77978150488493595035746308)) (node (lf 8412490009117514285188) (lf 7896161310237346398232) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 126458200121478) (lf 135800021942284) (lf 126458200121478) (lf 126458200121478)) (node (lf 1639378441600868452) (lf 8707854069482969071624) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 1425542) (lf 3293533) (lf 8707800060372300988486) (lf 1425542)) (node (lf 131404458762415) (lf 9298239962830412316700) (lf 131404458762415) (lf 131404458762415)) (node (lf 1108007568553853078) (lf 936838890433151012) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 132507191877809) (lf 891789699013197836) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 101715094446217) (lf 95667712540696) (lf 101715094446217) (lf 101715094446217)) (node (lf 3825639465) (lf 1080969475228827712) (lf 3825639465) (lf 3825639465)) (node (lf 52232909938719) (lf 1071971072536854608) (lf 52232909938719) (lf 52232909938719)) (node (lf 8389615707) (lf 8707800032884510294036) (lf 8389615707) (lf 8389615707))) (node (node (lf 10671579287) (lf 116561118134336) (lf 10671579287) (lf 10671579287)) (node (lf 8523358271) (lf 9372062987713613070400) (lf 8523358271) (lf 8523358271)) (node (lf 15772442787) (lf 720650709988802568) (lf 15772442787) (lf 15772442787)) (node (lf 9408965512754617893054) (lf 8191093047033168429088) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 10000343173) (lf 3375401) (lf 1153035862406725674) (lf 10000343173)) (node (lf 22542605918217) (lf 9298239960631389061144) (lf 22542605918217) (lf 22542605918217)) (node (lf 876635) (lf 135799082123276) (lf 876635) (lf 876635)) (node (lf 69826572574823) (lf 6493920523659648335884) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 46732801187861) (lf 3342701) (lf 9445795924111591833670) (lf 46732801187861)) (node (lf 132503030849705) (lf 1116987276863143976) (lf 132503030849705) (lf 132503030849705)) (node (lf 8120868889) (lf 16576741418) (lf 8120868889) (lf 8120868889)) (node (lf 2007251) (lf 9445732841830971326476) (lf 2007251) (lf 2007251))) (node (node (lf 981886983952621714) (lf 125354795368476) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1531963) (lf 1135030262943416416) (lf 1531963) (lf 1531963)) (node (lf 1144037465621479638) (lf 140749501890664) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 70926889492541) (lf 1062937483325308960) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10625756950164884652056) (lf 136354475212896) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1581121) (lf 9298240000213807661152) (lf 1581121) (lf 1581121)) (node (lf 61029942616135) (lf 8117306057544056471560) (lf 61029942616135) (lf 61029942616135)) (node (lf 70926889525313) (lf 8117459193125526880288) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 1368199) (lf 3424565) (lf 990888682024828976) (lf 1368199)) (node (lf 6789194545579406164104) (lf 954857689472204828) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1966289) (lf 98417029365792) (lf 1966289) (lf 1966289)) (node (lf 1144046262788374758) (lf 84671791431692) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 99516071190661) (lf 3187075) (lf 9445804936808404729936) (lf 99516071190661)) (node (lf 1466531) (lf 8855446054063609479208) (lf 1466531) (lf 1466531)) (node (lf 14967070875) (lf 990895284127760444) (lf 14967070875) (lf 14967070875)) (node (lf 8389566565) (lf 8191075026037589147668) (lf 8389566565) (lf 8389566565))) (node (node (lf 121506840682651) (lf 123156577386536) (lf 121506840682651) (lf 121506840682651)) (node (lf 68723570860061) (lf 8855301942174068244526) (lf 68723570860061) (lf 68723570860061)) (node (lf 6510321745) (lf 630578721601978376) (lf 6510321745) (lf 6510321745)) (node (lf 141304224719069) (lf 990895282450038844) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1008911880453079196) (lf 8264843990133075312664) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 106115557171377) (lf 1112470480947937288) (lf 106115557171377) (lf 106115557171377)) (node (lf 62129454243881) (lf 6936768480020026228744) (lf 62129454243881) (lf 62129454243881)) (node (lf 141304358772929) (lf 9445723845626832846880) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 92369178402948) (lf 3211591) (lf 8191345264005464424508) (lf 92369178402948)) (node (lf 130304812884133) (lf 8486367050803601473564) (lf 130304812884133) (lf 130304812884133)) (node (lf 14832804051) (lf 806234503990509600) (lf 14832804051) (lf 14832804051)) (node (lf 70926084186217) (lf 936825693676060684) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 14429642899) (lf 16107044931) (lf 14429642899) (lf 14429642899)) (node (lf 1515699) (lf 864786797510000686) (lf 1515699) (lf 1515699)) (node (lf 139103053766813) (lf 108863664488518) (lf 139103053766813) (lf 139103053766813)) (node (lf 2040055) (lf 792714905257377812) (lf 2040055) (lf 2040055))) (node (node (lf 121508719730829) (lf 16912842876) (lf 121508719730829) (lf 121508719730829)) (node (lf 106115557073053) (lf 8265006138411358617658) (lf 106115557073053) (lf 106115557073053)) (node (lf 141302345474257) (lf 8781316786604770230280) (lf 141302345474257) (lf 141302345474257)) (node (lf 115457138711704186634747998) (lf 1071971070859133008) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 10773348927598900822020) (lf 864785696656195608) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15369674885) (lf 1112503466297262088) (lf 15369674885) (lf 15369674885)) (node (lf 7315742819) (lf 9445579717244617195528) (lf 7315742819) (lf 7315742819)) (node (lf 3162371) (lf 792723701350400036) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204359) (lf 3440927) (lf 936845484885409834) (lf 1204359)) (node (lf 3154452519) (lf 8265105198911463276568) (lf 3154452519) (lf 3154452519)) (node (lf 5436399625) (lf 135799081615372) (lf 5436399625) (lf 5436399625)) (node (lf 139104127639781) (lf 8707863076682223829000) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1543675923) (lf 3318163) (lf 990900776652734534) (lf 1543675923)) (node (lf 1071961176731410598) (lf 9372080982320913285148) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 8120885333) (lf 98417297391652) (lf 8120885333) (lf 8120885333)) (node (lf 141303419117745) (lf 8117504218126684389388) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 828750302635278484) (lf 117657945423896) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 8120639529) (lf 963886880033259604) (lf 8120639529) (lf 8120639529)) (node (lf 105784551419033653416149022) (lf 999920075568562268) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 16980599019) (lf 8707863083279293595668) (lf 16980599019) (lf 16980599019))) (node (node (lf 14966841503) (lf 136352327729216) (lf 14966841503) (lf 14966841503)) (node (lf 8523341855) (lf 8855446078252865290324) (lf 8523341855) (lf 8523341855)) (node (lf 59930162520101) (lf 7674566185375712411656) (lf 59930162520101) (lf 59930162520101)) (node (lf 70927023841377) (lf 87967909888032) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 11074117765) (lf 3244331) (lf 8707709976285125509168) (lf 11074117765)) (node (lf 31338833158153) (lf 8264852999531353325596) (lf 31338833158153) (lf 31338833158153)) (node (lf 5436465223) (lf 1153019920293822476) (lf 5436465223) (lf 5436465223)) (node (lf 110621361578709332567834702) (lf 8117234002149041668108) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 83418980840616371656237074) (lf 3309935) (lf 8707854109065387671632) (lf 83418980840616371656237074)) (node (lf 132504104607917) (lf 7084360464600666636328) (lf 132504104607917) (lf 132504104607917)) (node (lf 991257) (lf 891811144321777712) (lf 991257) (lf 991257)) (node (lf 2023635) (lf 720660612706992148) (lf 2023635) (lf 2023635))) (node (node (lf 51129505521685) (lf 138548935098396) (lf 51129505521685) (lf 51129505521685)) (node (lf 138001528627387) (lf 1117018063457157220) (lf 138001528627387) (lf 138001528627387)) (node (lf 1144036915530088606) (lf 1153052358504087662) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 114852675792889672658419804) (lf 936838892781961252) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 88521357631641) (lf 136355548954736) (lf 88521357631641) (lf 88521357631641)) (node (lf 70922862567473) (lf 9372081019704308629600) (lf 70922862567473) (lf 70922862567473)) (node (lf 131407143297191) (lf 8781388844198808289288) (lf 131407143297191) (lf 131407143297191)) (node (lf 70926620958785) (lf 8781541979780278698016) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1122313) (lf 3424567) (lf 1153018270220877872) (lf 1122313)) (node (lf 828759099802173576) (lf 1116987276057837596) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 6107586579) (lf 108863664898118) (lf 6107586579) (lf 6107586579)) (node (lf 1144045712696983726) (lf 7305631306099873546252) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 6641530511650192507012) (lf 3416479) (lf 1062970465587101788) (lf 6641530511650192507012)) (node (lf 93091568025198314593337380) (lf 8486529186987256873000) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1810525) (lf 103366106349628) (lf 1810525) (lf 1810525)) (node (lf 16712114405) (lf 9445453623052120358932) (lf 16712114405) (lf 16712114405))) (node (node (lf 103914386186381) (lf 136350717116456) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723570810909) (lf 9372026949020989390894) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332555735073) (lf 693635715602481160) (lf 53332555735073) (lf 53332555735073)) (node (lf 139104664527069) (lf 1153024869035671612) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 2885984291) (lf 9297861658262689251352) (lf 2885984291) (lf 2885984291)) (node (lf 141300197728417) (lf 135800021909512) (lf 141300197728417) (lf 141300197728417)) (node (lf 66528037642341) (lf 8191147077034557440008) (lf 66528037642341) (lf 66528037642341)) (node (lf 141304224686305) (lf 9445732852826087604256) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 1206980094170578948) (lf 3293515) (lf 999902478349353020) (lf 1206980094170578948)) (node (lf 1062952877965025444) (lf 8265105201110486532124) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14832803989) (lf 1112503467907874848) (lf 14832803989) (lf 14832803989)) (node (lf 70926084186161) (lf 8117360102938608271372) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 7895918115861830975622) (lf 1080956277062393896) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2023609) (lf 1008905284121002036) (lf 2023609) (lf 2023609)) (node (lf 139103053717661) (lf 1071965574978715718) (lf 139103053717661) (lf 139103053717661)) (node (lf 2039929) (lf 846758100785922068) (lf 2039929) (lf 2039929))) (node (node (lf 8117414157133615939724) (lf 102266661453876) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 139100905971885) (lf 9298122889031309770816) (lf 139100905971885) (lf 139100905971885)) (node (lf 1153045214564942032) (lf 84671522488328) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 141304358985967) (lf 1062970468674142300) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 125905692565667) (lf 1026915283241828376) (lf 125905692565667) (lf 125905692565667)) (node (lf 15302557828) (lf 98415418343432) (lf 15302557828) (lf 15302557828)) (node (lf 16040960235) (lf 891787499989942280) (lf 16040960235) (lf 16040960235)) (node (lf 3211529) (lf 8117459195324550135844) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 286725) (lf 3195149) (lf 8117504231320823922724) (lf 286725)) (node (lf 125906229469349) (lf 6862999526919656341528) (lf 125906229469349) (lf 125906229469349)) (node (lf 6912925767) (lf 1071955126732570632) (lf 6912925767) (lf 6912925767)) (node (lf 1126030764565946594) (lf 8191291192222633558024) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 10470137988) (lf 3342673) (lf 1071960072790016060) (lf 10470137988)) (node (lf 1433647) (lf 9150593952646429409308) (lf 1433647) (lf 1433647)) (node (lf 6376054855) (lf 1153019921635999776) (lf 6376054855) (lf 6376054855)) (node (lf 70926083956785) (lf 846753702739410956) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 1677893641) (lf 1135030259721961483) (lf 1677893641) (lf 1677893641)) (node (lf 1564823) (lf 864793394579767354) (lf 1564823) (lf 1564823)) (node (lf 1135028616763703452) (lf 1112510068198965328) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 140754200477940) (lf 891794097059708948) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 88521357615255) (lf 105565599039546) (lf 88521357615255) (lf 88521357615255)) (node (lf 9298023808194401697948) (lf 9298167925027583557696) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1153045214430625952) (lf 990876589544407048) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 141304358756543) (lf 1071978767440527454) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 872488965) (lf 3293473) (lf 108858631045162) (lf 872488965)) (node (lf 15503532199) (lf 8855446045267516456984) (lf 15503532199) (lf 15503532199)) (node (lf 663561) (lf 936825693676134412) (lf 663561) (lf 663561)) (node (lf 139104127590573) (lf 1152996279988322312) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10403111059) (lf 3408231) (lf 8707863110767084290118) (lf 10403111059)) (node (lf 62126769446953) (lf 810742502201393192) (lf 62126769446953) (lf 62126769446953)) (node (lf 991319) (lf 98418102239274) (lf 991319) (lf 991319)) (node (lf 1153054011731607728) (lf 9445669791436188024844) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 102815008792731) (lf 139648178307096) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953526441) (lf 1035945573582946390) (lf 12953526441) (lf 12953526441)) (node (lf 123710025195679) (lf 1071978769118249054) (lf 123710025195679) (lf 123710025195679)) (node (lf 17114816699) (lf 9445795896623801139220) (lf 17114816699) (lf 17114816699))) (node (node (lf 53328528793629) (lf 126458199326806) (lf 53328528793629) (lf 53328528793629)) (node (lf 12819325103) (lf 9150593984532266614870) (lf 12819325103) (lf 12819325103)) (node (lf 130307497681061) (lf 8781370829800298774536) (lf 130307497681061) (lf 130307497681061)) (node (lf 70927023743073) (lf 7305757417884556427296) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 1105927) (lf 3211569) (lf 8117504237917893689392) (lf 1105927)) (node (lf 97318121824421) (lf 8412471988117571960860) (lf 97318121824421) (lf 97318121824421)) (node (lf 7449862223) (lf 1112503467102568468) (lf 7449862223) (lf 7449862223)) (node (lf 140203907735787) (lf 720660612170121228) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 117108257235091) (lf 3391859) (lf 8781650092559614853200) (lf 117108257235091)) (node (lf 1080969475564880040) (lf 9297996775047603634216) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 12765696389844770185298) (lf 135801498042416) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 1859795) (lf 990876590349713428) (lf 1859795) (lf 1859795))) (node (node (lf 51129237020685) (lf 139648580960286) (lf 51129237020685) (lf 51129237020685)) (node (lf 1126004372998078618) (lf 1117024660526923888) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332690051105) (lf 630578717441228808) (lf 53332690051105) (lf 53332690051105)) (node (lf 114852675792886373586534460) (lf 122056126218282) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 106113677893785) (lf 139654889193596) (lf 106113677893785) (lf 106113677893785)) (node (lf 96718788228421268019740704) (lf 9298276037806919712880) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 9076870067985174806694) (lf 936823494652805128) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 116061638501487749844697152) (lf 8707800039481580060704) (lf 116061638501487749844697152) (lf 116061638501487749844697152)))) (node (node (node (lf 92919001325703) (lf 3195197) (lf 8707755018878469062716) (lf 92919001325703)) (node (lf 103915728511141) (lf 7896017197248293535772) (lf 103915728511141) (lf 103915728511141)) (node (lf 14430134419) (lf 135803645935696) (lf 14430134419) (lf 14430134419)) (node (lf 62129856946225) (lf 8781370831999322030092) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 7822230220957885309060) (lf 3441023) (lf 8781713150650979549278) (lf 7822230220957885309060)) (node (lf 103915996881045) (lf 9150620980841263448104) (lf 103915996881045) (lf 103915996881045)) (node (lf 12839492372788973043740) (lf 1153057306910392380) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16980549813) (lf 738671709728833556) (lf 16980549813) (lf 16980549813))) (node (node (lf 121506840682645) (lf 12483657786) (lf 121506840682645) (lf 121506840682645)) (node (lf 106115557187757) (lf 8855392017465150701620) (lf 106115557187757) (lf 106115557187757)) (node (lf 70925010214945) (lf 6936642379230459625480) (lf 70925010214945) (lf 70925010214945)) (node (lf 9445872513900345131196) (lf 1062958374046236742) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 15235080355) (lf 7822176175558769311768) (lf 15235080355) (lf 15235080355)) (node (lf 7121298999747529801888) (lf 135798813179912) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7047258153) (lf 7305757404690416893960) (lf 7047258153) (lf 7047258153)) (node (lf 141303419248833) (lf 891802890870800420) (lf 141303419248833) (lf 141303419248833))))) (node (node (node (node (lf 286739) (lf 3326221) (lf 8781587017975575740452) (lf 286739)) (node (lf 125906229436549) (lf 7896044216647034552344) (lf 125906229436549) (lf 125906229436549)) (node (lf 15436792007) (lf 1153057303420731400) (lf 15436792007) (lf 15436792007)) (node (lf 1639371844329750628) (lf 9445669789237164769288) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 11745353863) (lf 3195229) (lf 8117504250012521594950) (lf 11745353863)) (node (lf 61027123585067) (lf 8855473069064303984668) (lf 61027123585067) (lf 61027123585067)) (node (lf 1108007568553951430) (lf 1112497970618089508) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 132507192107185) (lf 7674737324360576057356) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 88520954929289) (lf 85772107743256) (lf 88520954929289) (lf 88520954929289)) (node (lf 2023575) (lf 1008911881190768704) (lf 2023575) (lf 2023575)) (node (lf 53332690001951) (lf 135803645526096) (lf 53332690001951) (lf 53332690001951)) (node (lf 140754200477880) (lf 8117504222524730900500) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 10805829783) (lf 131953878499386) (lf 10805829783) (lf 10805829783)) (node (lf 4362592315) (lf 9298239982621621616704) (lf 4362592315) (lf 4362592315)) (node (lf 15369789603) (lf 1071941382837223432) (lf 15369789603) (lf 15369789603)) (node (lf 9445881521099734106302) (lf 140747824169064) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 2483134469) (lf 3260709) (lf 114356189265962) (lf 2483134469)) (node (lf 15503581351) (lf 8855464059666025971736) (lf 15503581351) (lf 15503581351)) (node (lf 876623) (lf 990890333708189708) (lf 876623) (lf 876623)) (node (lf 1135037413930598572) (lf 693635715870916620) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 29138736029715) (lf 3244397) (lf 1071965570348154950) (lf 29138736029715)) (node (lf 1369155863667154990) (lf 1026915284315570216) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 6510256153) (lf 120958292295722) (lf 6510256153) (lf 6510256153)) (node (lf 2023669) (lf 999876090070286348) (lf 2023669) (lf 2023669))) (node (node (lf 981871590655615122) (lf 105563585773596) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 16711622825) (lf 1026943871886327904) (lf 16711622825) (lf 16711622825)) (node (lf 140202699612375) (lf 135805524607080) (lf 140202699612375) (lf 140202699612375)) (node (lf 2072701) (lf 990879889287249952) (lf 2072701) (lf 2072701))) (node (node (lf 35736342732825) (lf 125359358771296) (lf 35736342732825) (lf 35736342732825)) (node (lf 17114325167) (lf 9372026971011221946454) (lf 17114325167) (lf 17114325167)) (node (lf 16443547813) (lf 6936714436824497684488) (lf 16443547813) (lf 16443547813)) (node (lf 70926889590881) (lf 8781496943784004911136) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 11208302727) (lf 3326257) (lf 8781587024572645507120) (lf 11208302727)) (node (lf 97318121808009) (lf 810742501396086812) (lf 97318121808009) (lf 97318121808009)) (node (lf 1513271053890756686) (lf 1062947928283119636) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 131407411994799) (lf 936833394284298252) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 86321931657349) (lf 3408249) (lf 1153035862406922320) (lf 86321931657349)) (node (lf 417811) (lf 9298023796645367906344) (lf 417811) (lf 417811)) (node (lf 14832853147) (lf 891816092325429308) (lf 14832853147) (lf 14832853147)) (node (lf 8389599349) (lf 7305631310497920057364) (lf 8389599349) (lf 8389599349))) (node (node (lf 88521223397525) (lf 102265856147496) (lf 88521223397525) (lf 88521223397525)) (node (lf 68723839311931) (lf 1144050656337707128) (lf 68723839311931) (lf 68723839311931)) (node (lf 70925010329681) (lf 7674476113383164837896) (lf 70925010329681) (lf 70925010329681)) (node (lf 139105067180221) (lf 96767358861360) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 864779649745649816) (lf 7084252369413516525592) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 106115691323553) (lf 806221308240166920) (lf 106115691323553) (lf 106115691323553)) (node (lf 57731273498665) (lf 1062924286098227208) (lf 57731273498665) (lf 57731273498665)) (node (lf 141304358969585) (lf 990879885931806752) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 92368171745412) (lf 3375425) (lf 936852083566051388) (lf 92368171745412)) (node (lf 130304812916909) (lf 7822284264148849655836) (lf 130304812916909) (lf 130304812916909)) (node (lf 6241820755) (lf 16577151080) (lf 6241820755) (lf 6241820755)) (node (lf 70926084202577) (lf 7674584201973245181964) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 10268893319) (lf 3277185) (lf 10268893319) (lf 10268893319)) (node (lf 9002839869819446395028) (lf 9372026945722454507560) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709890977949) (lf 1112510067527876678) (lf 123709890977949) (lf 123709890977949)) (node (lf 991351) (lf 81370840121364) (lf 991351) (lf 991351))) (node (node (lf 103914386137229) (lf 15033794656) (lf 103914386137229) (lf 103914386137229)) (node (lf 139100906021021) (lf 9150666023434607001652) (lf 139100906021021) (lf 139100906021021)) (node (lf 141302345490641) (lf 8191020976244990836744) (lf 141302345490641) (lf 141302345490641)) (node (lf 9445872510601273245884) (lf 999913476821074000) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 55528894308389) (lf 8855193843688383250456) (lf 55528894308389) (lf 55528894308389)) (node (lf 9445602264933327044768) (lf 891811141637423112) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 8121032745) (lf 846751503716155400) (lf 8121032745) (lf 8121032745)) (node (lf 9482770506746634698944) (lf 7674638258362913259556) (lf 9482770506746634698944) (lf 9482770506746634698944))))) (node (node (node (node (lf 1106053) (lf 3277077) (lf 1062939679261524004) (lf 1106053)) (node (lf 8412526037914533249156) (lf 8265096191712208519192) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 126458200121478) (lf 806232303625043980) (lf 126458200121478) (lf 126458200121478)) (node (lf 132507057873125) (lf 8781641045777941495816) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 1425566) (lf 3342685) (lf 8781587036667273412678) (lf 1425566)) (node (lf 16040468655) (lf 9372026939125384740892) (lf 16040468655) (lf 16040468655)) (node (lf 9076798001593970114710) (lf 1112503468176310308) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303419347153) (lf 8707754992490189996044) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 101715631349897) (lf 98966247473176) (lf 101715631349897) (lf 101715631349897)) (node (lf 8120639541) (lf 1116998272247857216) (lf 8120639541) (lf 8120639541)) (node (lf 69825364418591) (lf 1112519963803762768) (lf 69825364418591) (lf 69825364418591)) (node (lf 8389615675) (lf 8781587009179482718228) (lf 8389615675) (lf 8389615675))) (node (node (lf 12819095707) (lf 117660629778496) (lf 12819095707) (lf 12819095707)) (node (lf 4228341807) (lf 9372081002112122585152) (lf 4228341807) (lf 4228341807)) (node (lf 1053968771944571042) (lf 6493974564656153624584) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 2105473) (lf 738678306798600224) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11074084997) (lf 3408169) (lf 120953259130922) (lf 11074084997)) (node (lf 26940786663433) (lf 9372062965723380514840) (lf 26940786663433) (lf 26940786663433)) (node (lf 12175328519692063621130) (lf 1062947927746248716) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 69826572574767) (lf 6936642381429482881036) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 46732801122309) (lf 3162479) (lf 9445804931310846591046) (lf 46732801122309)) (node (lf 132504104607919) (lf 1144008874627416104) (lf 132504104607919) (lf 132504104607919)) (node (lf 991329) (lf 130853897093162) (lf 991329) (lf 991329)) (node (lf 2007219) (lf 1062926485121990668) (lf 2007219) (lf 2007219))) (node (node (lf 1286173) (lf 126454307012636) (lf 1286173) (lf 1286173)) (node (lf 67624059232299) (lf 1144037462198173792) (lf 67624059232299) (lf 67624059232299)) (node (lf 1008928926708973726) (lf 1071986465699643500) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 70926889361469) (lf 1071944682580066336) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 10625756967207516225564) (lf 138553498501216) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 35738356260913) (lf 9372026976508780085344) (lf 35738356260913) (lf 35738356260913)) (node (lf 108203214782563847118798886) (lf 8191093033839028895752) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 70926889394241) (lf 8191246169420499304480) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1630343) (lf 3522869) (lf 999895881279586352) (lf 1630343)) (node (lf 828759099802173604) (lf 963864888726962204) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 16107962577) (lf 135800424710176) (lf 16107962577) (lf 16107962577)) (node (lf 1080995317913796782) (lf 1071941383105658892) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 117108257235077) (lf 3219847) (lf 8707863122861712195676) (lf 117108257235077)) (node (lf 1466515) (lf 9150593959243499175976) (lf 1466515) (lf 1466515)) (node (lf 14698569883) (lf 1112510066856788028) (lf 14698569883) (lf 14698569883)) (node (lf 8389566517) (lf 720657311219318804) (lf 8389566517) (lf 8389566517))) (node (node (lf 86322065875085) (lf 125355600674856) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738221977629) (lf 8486529190285791756334) (lf 35738221977629) (lf 35738221977629)) (node (lf 8657838173) (lf 8707493781512778776584) (lf 8657838173) (lf 8657838173)) (node (lf 141304224653533) (lf 999902481704796220) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1008911880453079192) (lf 8412417942723020161048) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 106115557171361) (lf 84671522562056) (lf 106115557171361) (lf 106115557171361)) (node (lf 8121032807) (lf 7305703361494888349704) (lf 8121032807) (lf 8121032807)) (node (lf 141304224751857) (lf 999887085186564128) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 106507) (lf 3162443) (lf 990895279094595644) (lf 106507)) (node (lf 130303739076749) (lf 8855301932278463594524) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510330785941) (lf 891811143248035872) (lf 121510330785941) (lf 121510330785941)) (node (lf 62129722695761) (lf 76972793610252) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10671546503) (lf 1008889885857349643) (lf 10671546503) (lf 10671546503)) (node (lf 1564857) (lf 1080959579624177710) (lf 1564857) (lf 1564857)) (node (lf 139103322218709) (lf 135802974437446) (lf 139103322218709) (lf 139103322218709)) (node (lf 2089207) (lf 7305757411287486660628) (lf 2089207) (lf 2089207))) (node (node (lf 6936696433977169445004) (lf 17047060606) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 139101174472877) (lf 8855446063959214129210) (lf 139101174472877) (lf 139101174472877)) (node (lf 123709890896033) (lf 9445399573259522048008) (lf 123709890896033) (lf 123709890896033)) (node (lf 115457138711704186634747966) (lf 1153035864151949392) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 95119098552483) (lf 954857689203769368) (lf 95119098552483) (lf 95119098552483)) (node (lf 1867988) (lf 990890333439754248) (lf 1867988) (lf 1867988)) (node (lf 8255283307) (lf 7674737322161552801800) (lf 8255283307) (lf 8255283307)) (node (lf 3227907) (lf 8707655926492527198244) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1335431) (lf 3490079) (lf 891816085010481194) (lf 1335431)) (node (lf 6912548903) (lf 8855401009271242670104) (lf 6912548903) (lf 6912548903)) (node (lf 860231) (lf 806241099718197260) (lf 860231) (lf 860231)) (node (lf 130307900350637) (lf 8781650052977196253192) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 5570207763) (lf 3342687) (lf 8707854103567829532742) (lf 5570207763)) (node (lf 1450033) (lf 864785697058848798) (lf 1450033) (lf 1450033)) (node (lf 5839167513) (lf 135800692736036) (lf 5839167513) (lf 5839167513)) (node (lf 1153054011731837136) (lf 8191291194421656813580) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 828746454143238280) (lf 123155503644696) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953526453) (lf 1008922876307046484) (lf 12953526453) (lf 12953526453)) (node (lf 105785658228184424664186910) (lf 120958292394076) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 16980599003) (lf 8781650059574266019860) (lf 16980599003) (lf 16980599003))) (node (node (lf 8191210140627843104918) (lf 138551351017536) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953575611) (lf 9150593983432754987092) (lf 12953575611) (lf 12953575611)) (node (lf 59930430971941) (lf 8117288043145546956808) (lf 59930430971941) (lf 59930430971941)) (node (lf 70927023841345) (lf 7674638256163890004000) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1155205) (lf 3260715) (lf 7674737344151785357360) (lf 1155205)) (node (lf 57727112224777) (lf 774711505353768988) (lf 57727112224777) (lf 57727112224777)) (node (lf 6376005711) (lf 806232304161914900) (lf 6376005711) (lf 6376005711)) (node (lf 110621361578709332567834670) (lf 8191020978444014092300) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 83418980840616371454885892) (lf 3342703) (lf 8781641085360360095824) (lf 83418980840616371454885892)) (node (lf 132504104607913) (lf 8855247895680004816936) (lf 132504104607913) (lf 132504104607913)) (node (lf 12691900407449786155032) (lf 936847140595564592) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 2023603) (lf 792718206745051156) (lf 2023603) (lf 2023603))) (node (node (lf 33537319477261) (lf 139648446742556) (lf 33537319477261) (lf 33537319477261)) (node (lf 138001394393243) (lf 1135032461966671972) (lf 138001394393243) (lf 138001394393243)) (node (lf 1843297) (lf 5460866824533992112136) (lf 1843297) (lf 1843297)) (node (lf 114852675792889672658419772) (lf 999889287565262884) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 106113677910173) (lf 138554572243056) (lf 106113677910173) (lf 106113677910173)) (node (lf 70922862567457) (lf 8855473108646722584676) (lf 70922862567457) (lf 70922862567457)) (node (lf 1108016365720846534) (lf 9445471630853560107016) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 70926084087873) (lf 9445624766435030515744) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 22541666164743) (lf 3359035) (lf 7674737350748855124028) (lf 22541666164743)) (node (lf 828759099802157192) (lf 1135001674567352348) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 14430150867) (lf 135802974847046) (lf 14430150867) (lf 14430150867)) (node (lf 1974385) (lf 7674566187574735667212) (lf 1974385) (lf 1974385))) (node (node (lf 7822122132367603810436) (lf 3441021) (lf 1071977664976060508) (lf 7822122132367603810436)) (node (lf 93091568025198314593337364) (lf 8855464068462118993960) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 68725718605853) (lf 1062952878165819452) (lf 68725718605853) (lf 68725718605853)) (node (lf 16712114389) (lf 6493992585651732906004) (lf 16712114389) (lf 16712114389))) (node (node (lf 121506572230797) (lf 138549740404776) (lf 121506572230797) (lf 121506572230797)) (node (lf 11658900736126696767540) (lf 8264979113515059462196) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 70925010313249) (lf 5903624711100845686792) (lf 70925010313249) (lf 70925010313249)) (node (lf 139104664527037) (lf 936857584479633478) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 2886000675) (lf 9371648634557661675544) (lf 2886000675) (lf 2886000675)) (node (lf 106115288670369) (lf 806232303356608520) (lf 106115288670369) (lf 106115288670369)) (node (lf 7584161893) (lf 792708308187611144) (lf 7584161893) (lf 7584161893)) (node (lf 141304224686273) (lf 1062937480238268448) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 147335430619140) (lf 3342667) (lf 8707863105269526151228) (lf 147335430619140)) (node (lf 1062946280693858444) (lf 8855401011470265925660) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 134705007206549) (lf 990890335050367008) (lf 134705007206549) (lf 134705007206549)) (node (lf 62129722499121) (lf 792710507210866700) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1253401) (lf 95669054890030) (lf 1253401) (lf 1253401)) (node (lf 1564851) (lf 1080962878159061044) (lf 1564851) (lf 1564851)) (node (lf 1135030266232520916) (lf 1112519963132674118) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 8121131113) (lf 9445579723841686962196) (lf 8121131113) (lf 8121131113))) (node (node (lf 8117414155484147122316) (lf 105565196386356) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 139100905971869) (lf 8412724209487914467392) (lf 139100905971869) (lf 139100905971869)) (node (lf 1013431976714698912) (lf 792718205939744776) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 141304358985951) (lf 1071977667928899676) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 125906229436579) (lf 1080958478770372632) (lf 125906229436579) (lf 125906229436579)) (node (lf 15302557828) (lf 135798813687816) (lf 15302557828) (lf 15302557828)) (node (lf 15906726115) (lf 8707754990291166740488) (lf 15906726115) (lf 15906726115)) (node (lf 3227913) (lf 8191246171619522560036) (lf 3227913) (lf 3227913)))))) (node (node (node (node (node (lf 548869) (lf 3244301) (lf 8191291207615796346916) (lf 548869)) (node (lf 125905424130181) (lf 7084360455804573614104) (lf 125905424130181) (lf 125905424130181)) (node (lf 56630687948871) (lf 1071931486091722760) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941613) (lf 936823496263729160) (lf 1941613) (lf 1941613))) (node (node (lf 11543879812) (lf 3227993) (lf 1153024867290644540) (lf 11543879812)) (node (lf 26941189349415) (lf 9298167905236374257692) (lf 26941189349415) (lf 26941189349415)) (node (lf 122609976631495) (lf 1153057305031344160) (lf 122609976631495) (lf 122609976631495)) (node (lf 111225898279995991730552880) (lf 8707709956493916209164) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 2214797321) (lf 1135030259721961539) (lf 2214797321) (lf 2214797321)) (node (lf 2023615) (lf 1008908582655885370) (lf 2023615) (lf 2023615)) (node (lf 1135030266232471708) (lf 999913478498795600) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 1153058410315284664) (lf 8707754996888236507156) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10805829787) (lf 123157785346106) (lf 10805829787) (lf 10805829787)) (node (lf 9298023808194401632412) (lf 9371954901322555981888) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 6913040483) (lf 999883788799164424) (lf 6913040483) (lf 6913040483)) (node (lf 140204578824415) (lf 1153043560733343838) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1409359877) (lf 3326241) (lf 1071965570347876394) (lf 1409359877)) (node (lf 11745419427) (lf 9150593950447406153752) (lf 11745419427) (lf 11745419427)) (node (lf 7047094281) (lf 936847138179645452) (lf 7047094281) (lf 7047094281)) (node (lf 1135039063399416036) (lf 8781713103371979554824) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 14161240211) (lf 3424615) (lf 8781650087062056714310) (lf 14161240211)) (node (lf 1369129474381430824) (lf 864785697729937448) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 712729) (lf 108863664209962) (lf 712729) (lf 712729)) (node (lf 1153054011597390000) (lf 8191345237617185357836) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 120407194837147) (lf 92369446043676) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953526425) (lf 1080981569856733270) (lf 12953526425) (lf 12953526425)) (node (lf 140202833862871) (lf 1153043562411065438) (lf 140202833862871) (lf 140202833862871)) (node (lf 16846250171) (lf 846764701211131936) (lf 16846250171) (lf 16846250171))) (node (node (lf 35736342749209) (lf 131955757547606) (lf 35736342749209) (lf 35736342749209)) (node (lf 12819325087) (lf 9371954913417183887446) (lf 12819325087) (lf 12819325087)) (node (lf 15369789605) (lf 9445453616455050592264) (lf 15369789605) (lf 15369789605)) (node (lf 70927023743041) (lf 8117414157129253093408) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 4764803079) (lf 3244337) (lf 8191291214212866113584) (lf 4764803079)) (node (lf 92919941079177) (lf 8486258964412544385052) (lf 92919941079177) (lf 92919941079177)) (node (lf 1712209) (lf 1112510064172433428) (lf 1712209) (lf 1712209)) (node (lf 132507192090799) (lf 792718206208180236) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 99516339626131) (lf 3424627) (lf 9445732879214366670928) (lf 99516339626131)) (node (lf 1080969475564863656) (lf 8265006128515753967656) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 14967087323) (lf 1062947930162167856) (lf 14967087323) (lf 14967087323)) (node (lf 1859763) (lf 1071941383642529812) (lf 1859763) (lf 1859763))) (node (node (lf 51131384569877) (lf 11544100904) (lf 51131384569877) (lf 51131384569877)) (node (lf 1548349) (lf 1135039059036438640) (lf 1548349) (lf 1548349)) (node (lf 6510338129) (lf 6493884492663606050824) (lf 6510338129) (lf 6510338129)) (node (lf 141304224768221) (lf 891809493577941040) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 123705863938201) (lf 5829873772398985314328) (lf 123705863938201) (lf 123705863938201)) (node (lf 106115691421873) (lf 9372063014101892137072) (lf 106115691421873) (lf 106115691421873)) (node (lf 62129454243941) (lf 990866690986557448) (lf 62129454243941) (lf 62129454243941)) (node (lf 141304359002361) (lf 8781587015776552484896) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 92919001325701) (lf 3277117) (lf 8781541995173441486908) (lf 92919001325701)) (node (lf 97318390243469) (lf 8855247889082935050268) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569875) (lf 120958292803676) (lf 14698569875) (lf 14698569875)) (node (lf 70926084202601) (lf 9445453618654073847820) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 1237015) (lf 3473791) (lf 9445795937305731367006) (lf 1237015)) (node (lf 6936804533563976614036) (lf 9298194933431208296488) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12839492374438441811996) (lf 936857586157355078) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16443547861) (lf 891794094777778196) (lf 16443547861) (lf 16443547861))) (node (node (lf 103914654638221) (lf 12886310976) (lf 103914654638221) (lf 103914654638221)) (node (lf 139100906021045) (lf 8855401024664405458996) (lf 139100906021045) (lf 139100906021045)) (node (lf 123710025212113) (lf 7305577260705321746440) (lf 123710025212113) (lf 123710025212113)) (node (lf 9445872513900345000124) (lf 1071965573300994118) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1017911383462019235) (lf 8264898033328603856920) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 9445602264933595545776) (lf 806241099449761800) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8121098345) (lf 7674692286165279014920) (lf 8121098345) (lf 8121098345)) (node (lf 9482770506747171700960) (lf 936838887815594020) (lf 9482770506747171700960) (lf 9482770506747171700960))))) (node (node (node (node (lf 548883) (lf 3178773) (lf 9445669804630327558180) (lf 548883)) (node (lf 6641602578041397330052) (lf 7896071238244798824472) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14362927238) (lf 806225706555179020) (lf 14362927238) (lf 14362927238)) (node (lf 1639378441600868458) (lf 8191345235418162102280) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 11678236806) (lf 3244381) (lf 8191291226307494019142) (lf 11678236806)) (node (lf 11879702695) (lf 9150620974244193681436) (lf 11879702695) (lf 11879702695)) (node (lf 1108007568553951382) (lf 936838887815667748) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141303419363537) (lf 8117459182130410602508) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 88520954912905) (lf 92369177608216) (lf 88520954912905) (lf 88520954912905)) (node (lf 9076653869361316282518) (lf 1026926279700283456) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 69825498701855) (lf 1062963873282097232) (lf 69825498701855) (lf 69825498701855)) (node (lf 2056315) (lf 8191291198819703324692) (lf 2056315) (lf 2056315))) (node (node (lf 12819112095) (lf 138550948364346) (lf 12819112095) (lf 12819112095)) (node (lf 4362592303) (lf 9372026958916594040896) (lf 4362592303) (lf 4362592303)) (node (lf 15772475619) (lf 1153006176130039816) (lf 15772475619) (lf 15772475619)) (node (lf 9445881521099733975230) (lf 1153051257314738284) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 2483200005) (lf 3309861) (lf 1062963868517138474) (lf 2483200005)) (node (lf 15503515783) (lf 8855473066865280729112) (lf 15503515783) (lf 15503515783)) (node (lf 647179) (lf 999897532962947084) (lf 647179) (lf 647179)) (node (lf 1135039063399366828) (lf 5903624713299868942348) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 46732801122323) (lf 3260781) (lf 1153030364848783430) (lf 46732801122323)) (node (lf 1369155863667154984) (lf 1035922483570327592) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 991317) (lf 122057803939882) (lf 991317) (lf 991317)) (node (lf 2056437) (lf 8707863078881247084556) (lf 2056437) (lf 2056437))) (node (node (lf 981886983952629915) (lf 117658213859356) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16711622809) (lf 1080987067414872160) (lf 16711622809) (lf 16711622809)) (node (lf 122610245099679) (lf 130853897093224) (lf 122610245099679) (lf 122610245099679)) (node (lf 68727732019293) (lf 999887088542007328) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 53330676293657) (lf 126458870415456) (lf 53330676293657) (lf 53330676293657)) (node (lf 17114325151) (lf 9372062999808240975958) (lf 17114325151) (lf 17114325151)) (node (lf 1099008066820260004) (lf 7305649318299359805448) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 70926889590849) (lf 9445579730438756728864) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 13355786375) (lf 3375413) (lf 9445669811227397324848) (lf 13355786375)) (node (lf 101716168319113) (lf 837764099160358940) (lf 101716168319113) (lf 101716168319113)) (node (lf 16107962577) (lf 1112518860265586708) (lf 16107962577) (lf 16107962577)) (node (lf 140203773485231) (lf 990876589812842508) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 99516339658901) (lf 3424633) (lf 8781713142954398154832) (lf 99516339658901)) (node (lf 1482931) (lf 9371810772940340330536) (lf 1482931) (lf 1482931)) (node (lf 14967070931) (lf 1112497972228702268) (lf 14967070931) (lf 14967070931)) (node (lf 8121131109) (lf 7674566191972782178324) (lf 8121131109) (lf 8121131109))) (node (node (lf 88521223397517) (lf 105564391079976) (lf 88521223397517) (lf 88521223397517)) (node (lf 33539064504349) (lf 1144052855360962684) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332689952801) (lf 8117197971152999383048) (lf 53332689952801) (lf 53332689952801)) (node (lf 139105067049149) (lf 891816090647707708) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1008894837821505688) (lf 7822122132363240767512) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 141300197744817) (lf 1112466082901360648) (lf 141300197744817) (lf 141300197744817)) (node (lf 66528037642343) (lf 1071931485487185928) (lf 66528037642343) (lf 66528037642343)) (node (lf 141304358969569) (lf 8707854082677108604960) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 756688309476966532) (lf 3522881) (lf 8707800054874742849596) (lf 756688309476966532)) (node (lf 130304007577741) (lf 7896071240443822080028) (lf 130304007577741) (lf 130304007577741)) (node (lf 7852499029) (lf 135805524983916) (lf 7852499029) (lf 7852499029)) (node (lf 70926084202545) (lf 738667311682322444) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 14429659287) (lf 3309953) (lf 14429659287) (lf 14429659287)) (node (lf 9002857884217955877012) (lf 9298275998224501112872) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 139103053766869) (lf 999907980940656710) (lf 139103053766869) (lf 139103053766869)) (node (lf 1040503) (lf 7305703368091958116372) (lf 1040503) (lf 1040503))) (node (node (lf 121506572181645) (lf 16107536496) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115557138605) (lf 9298239976024551850036) (lf 106115557138605) (lf 106115557138605)) (node (lf 123710025113761) (lf 666607518621007880) (lf 123710025113761) (lf 123710025113761)) (node (lf 2089087) (lf 114359544905808) (lf 2089087) (lf 2089087))) (node (node (lf 10773132748219717271556) (lf 9150341748868272947224) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 9445602263833815416992) (lf 1112497968739041288) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1925227) (lf 8707709954294892953608) (lf 1925227) (lf 1925227)) (node (lf 9482770504547611443392) (lf 8117360116132747804708) (lf 9482770504547611443392) (lf 9482770504547611443392))))) (node (node (node (node (lf 1204357) (lf 3293461) (lf 1071946878650482724) (lf 1204357)) (node (lf 8412526040113556504708) (lf 8855392002071987912728) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 663623) (lf 806234502648332300) (lf 663623) (lf 663623)) (node (lf 139104396091627) (lf 9445723832432693313544) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11678236806) (lf 3162463) (lf 9445669823322025230406) (lf 11678236806)) (node (lf 16040452263) (lf 9298275991627431346204) (lf 16040452263) (lf 16040452263)) (node (lf 6510272597) (lf 990890335318802468) (lf 6510272597) (lf 6510272597)) (node (lf 141303419347121) (lf 8781541968785162420236) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 6789122479188201341064) (lf 102264782405656) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4362543145) (lf 1135012670757371968) (lf 4362543145) (lf 4362543145)) (node (lf 69825364353055) (lf 1153035865829670992) (lf 69825364353055) (lf 69825364353055)) (node (lf 8523833403) (lf 9445669795834234535956) (lf 8523833403) (lf 8523833403))) (node (node (lf 14966579355) (lf 123158187999296) (lf 14966579355) (lf 14966579355)) (node (lf 8523341883) (lf 8265105231896812109908) (lf 8523341883) (lf 8523341883)) (node (lf 1876069) (lf 6936696422425988169736) (lf 1876069) (lf 1876069)) (node (lf 70927023841401) (lf 936836688792338464) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1122437) (lf 3162411) (lf 7305757426680649449520) (lf 1122437)) (node (lf 26940786647049) (lf 774706007795548188) (lf 26940786647049) (lf 26940786647049)) (node (lf 1925339) (lf 1112518859728715788) (lf 1925339) (lf 1925339)) (node (lf 61030076833839) (lf 7305577262904345001996) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 83417800140907063963435012) (lf 3211631) (lf 8191345275000580702288) (lf 83417800140907063963435012)) (node (lf 106114751766697) (lf 8412499016312405999656) (lf 106114751766697) (lf 106114751766697)) (node (lf 794649) (lf 140749501890602) (lf 794649) (lf 794649)) (node (lf 2056439) (lf 1071933684510949388) (lf 2056439) (lf 2056439))) (node (node (lf 18143888187405) (lf 131951865233436) (lf 18143888187405) (lf 18143888187405)) (node (lf 11585104751533025091634) (lf 1035953270164340836) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1144037465621479582) (lf 1112519965682810988) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 68727329366109) (lf 1153009475872882720) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10625756967207516225560) (lf 139653010145376) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 35738356162593) (lf 9298276029010826690656) (lf 35738356162593) (lf 35738356162593)) (node (lf 108203214755541699262988326) (lf 738665112659066888) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 70926621089889) (lf 891800694129475616) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 13355901063) (lf 3359031) (lf 1062946276331290672) (lf 13355901063)) (node (lf 792726454291169416) (lf 1008900885000749084) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 16107962577) (lf 98417297801252) (lf 16107962577) (lf 16107962577)) (node (lf 1144046262788374702) (lf 6493974566855176880140) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 117110136316053) (lf 3375485) (lf 8781650099156684619868) (lf 117110136316053)) (node (lf 1482805) (lf 9298167911833444024360) (lf 1482805) (lf 1482805)) (node (lf 16846119067) (lf 999902483382517820) (lf 16846119067) (lf 16846119067)) (node (lf 7852433461) (lf 8707583860102396117012) (lf 7852433461) (lf 7852433461))) (node (node (lf 103914386186389) (lf 126455112319016) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723839311925) (lf 9150611976940543574062) (lf 68723839311925) (lf 68723839311925)) (node (lf 6510321697) (lf 8781280757807751200776) (lf 6510321697) (lf 6510321697)) (node (lf 141304224653501) (lf 103364428628028) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1008911880453062808) (lf 8486204919017992585240) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 106115557105825) (lf 98416626565128) (lf 106115557105825) (lf 106115557105825)) (node (lf 66527500754985) (lf 7674638242969750470664) (lf 66527500754985) (lf 66527500754985)) (node (lf 141304224751841) (lf 8707863089876363362336) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 352267) (lf 3195211) (lf 8781641074365243818044) (lf 352267)) (node (lf 130304812884109) (lf 9150449837458353291292) (lf 130304812884109) (lf 130304812884109)) (node (lf 14295916693) (lf 1112497970349654048) (lf 14295916693) (lf 14295916693)) (node (lf 62129722695729) (lf 7305703363693911605260) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14429708439) (lf 1008889885857701912) (lf 14429708439) (lf 14429708439)) (node (lf 1515687) (lf 837768498280611892) (lf 1515687) (lf 1515687)) (node (lf 123709890928797) (lf 1062958375723958342) (lf 123709890928797) (lf 123709890928797)) (node (lf 2023655) (lf 8117414150532183326740) (lf 2023655) (lf 2023655))) (node (node (lf 8117288054694580748428) (lf 123156980039726) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 139101174472861) (lf 9298167921729048674362) (lf 139101174472861) (lf 139101174472861)) (node (lf 141302345474209) (lf 720660611901685768) (lf 141302345474209) (lf 141302345474209)) (node (lf 115457138711704186634616894) (lf 999920073890840668) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 125905424130211) (lf 963864888458526744) (lf 125905424130211) (lf 125905424130211)) (node (lf 1736836) (lf 1112510063367127048) (lf 1736836) (lf 1736836)) (node (lf 7315742763) (lf 8117459179931387346952) (lf 7315742763) (lf 7315742763)) (node (lf 3318163) (lf 846766896878944292) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335443) (lf 3178785) (lf 103361072824362) (lf 1335443)) (node (lf 11342766243) (lf 9150548914451132366872) (lf 11342766243) (lf 11342766243)) (node (lf 581641) (lf 846775145632071692) (lf 581641) (lf 581641)) (node (lf 139104127639725) (lf 9445732839631948070920) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10134659219) (lf 3514795) (lf 8781641079862801956934) (lf 10134659219)) (node (lf 35737416622121) (lf 8265006123018195828766) (lf 35737416622121) (lf 35737416622121)) (node (lf 794711) (lf 1062947929356861476) (lf 794711) (lf 794711)) (node (lf 1153054011731837104) (lf 936825695286984716) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 828750302635278472) (lf 131951596797976) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12416622761) (lf 1080980470345105492) (lf 12416622761) (lf 12416622761)) (node (lf 105785658228184424664121374) (lf 1071977669606621276) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 16980598971) (lf 1062930883168501780) (lf 16980598971) (lf 16980598971))) (node (node (lf 1318945) (lf 139650862661696) (lf 1318945) (lf 1318945)) (node (lf 12953575599) (lf 9150666041026793046100) (lf 12953575599) (lf 12953575599)) (node (lf 64328745918501) (lf 8191075019440519381000) (lf 64328745918501) (lf 64328745918501)) (node (lf 70927023808625) (lf 8117360113933724549152) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 11074183301) (lf 3309867) (lf 8117459201921619902512) (lf 11074183301)) (node (lf 57728186064937) (lf 6420223628153316507676) (lf 57728186064937) (lf 57728186064937)) (node (lf 7449747535) (lf 891811142442729492) (lf 7449747535) (lf 7449747535)) (node (lf 110620845065368920025317422) (lf 666609717644263436) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 83418980840616371656237060) (lf 3441009) (lf 9445723872015111913552) (lf 83418980840616371656237060)) (node (lf 8855301943827497320616) (lf 9297969753449839362088) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1794139) (lf 1112503468981616688) (lf 1794139) (lf 1794139)) (node (lf 2056419) (lf 846761402273595412) (lf 2056419) (lf 2056419))) (node (node (lf 51129505521677) (lf 117658348077086) (lf 51129505521677) (lf 51129505521677)) (node (lf 855787295844221082) (lf 1144039661221429348) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6510338141) (lf 693631317555904520) (lf 6510338141) (lf 6510338141)) (node (lf 114852675792889672658288700) (lf 90170289094692) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 123705863954589) (lf 139654083887216) (lf 123705863954589) (lf 123705863954589)) (node (lf 35737953509409) (lf 9150621013826612281444) (lf 35737953509409) (lf 35737953509409)) (node (lf 1108016365720846502) (lf 792708304429465608) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 116061638510497148659695712) (lf 8117504229121800667168) (lf 116061638510497148659695712) (lf 116061638510497148659695712)))) (node (node (node (lf 2751537159) (lf 3391803) (lf 8117459208518689669180) (lf 2751537159)) (node (lf 10994736874783047434250) (lf 1144008873822109724) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14698586323) (lf 114359544709171) (lf 14698586323) (lf 14698586323)) (node (lf 62129856946281) (lf 8117288045344570212364) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7822230220957885309074) (lf 3539325) (lf 1153042459476688988) (lf 7822230220957885309074)) (node (lf 93091568007182266614972436) (lf 9150611973642008690728) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12839492374438441861204) (lf 1112518862949941308) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16712114357) (lf 7305649324896429572116) (lf 16712114357) (lf 16712114357))) (node (node (lf 121508719730843) (lf 139649252048936) (lf 121508719730843) (lf 121508719730843)) (node (lf 11658900736126696767516) (lf 8855274923874838855732) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 8657838161) (lf 6051198663690790535176) (lf 8657838161) (lf 8657838161)) (node (lf 139104664395965) (lf 990900780008177734) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 6644129827) (lf 774706007527112728) (lf 6644129827) (lf 6644129827)) (node (lf 141300197695665) (lf 806234502379896840) (lf 141300197695665) (lf 141300197695665)) (node (lf 62129454227497) (lf 8707655911099364409352) (lf 62129454227497) (lf 62129454227497)) (node (lf 141304224555201) (lf 1071944679627227168) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 147336437276682) (lf 3178833) (lf 8781650081564498575420) (lf 147336437276682)) (node (lf 1062952877965025420) (lf 8412724189696705167388) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 16443416725) (lf 999897534305124384) (lf 16443416725) (lf 16443416725)) (node (lf 70926084153425) (lf 7305757406889440149516) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 18143619768329) (lf 123156845822019) (lf 18143619768329) (lf 18143619768329)) (node (lf 1466535) (lf 1116991675178090548) (lf 1466535) (lf 1466535)) (node (lf 1008927827197329564) (lf 1153030368271532102) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 8658034793) (lf 7674737328758622568468) (lf 8658034793) (lf 8658034793))) (node (node (lf 8117414157133615890572) (lf 123157382692916) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 139100905906333) (lf 8486511185782886891584) (lf 139100905906333) (lf 139100905906333)) (node (lf 1153045214564941984) (lf 846761401468289032) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304358985919) (lf 1153042461221716060) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 99517413531813) (lf 1116987275789402136) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630279) (lf 1062947927477813256) (lf 1630279) (lf 1630279)) (node (lf 16846266603) (lf 8781541966586139164680) (lf 16846266603) (lf 16846266603)) (node (lf 3260681) (lf 891802893152731172) (lf 3260681) (lf 3260681)))))))
set_option maxRecDepth 524288 in
private def p41293 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c1c30788ab11aa211421292391bca0eec91f524b8282138a91bc0a10ed948a6012921e9e0f41941dd92492452024400a922d213a15647835229a0ca0eec91b843d214a1e54223829d07d63ee42b28f07213a131c9145249a0ca0a7474a922511aa211415682af050a08c404b801b002a00740248dfd004a08dc03e90011016226c4349247026a052484e876d1ec9491e1b182d704fe083a912d225247301240485237a0ca0eec21e90a50f2a0a74217853d1e0e42742b5923907d63ee4458923711363a544059241827a01fa783d065087a42949208135028e3d9478392458142490e269812ca48310ac27188931136212c91fc2ad247b0a1404a523b885e10ac0a4912aa47314f4216860f20ca0eec3ca843d245e0a74217856b24560fac91b8e95027a01fc40588051136235447788210f8a12ec0dc52378776458c91ac4f9133948ce2128dfca46341a43c09066a45f10b430790a4a45b05a4042522b885a183c7dc52298a6e2e04913c6450d45489640288ab085a183c6fe8e952447009403e5221a3de220a90fc42d2415487637c86f50a75486e37c86f50a65486617f86c70b7d485e127806ea42b3ee49038e5aa42706440cb8f28a42315847d9520f8f0214da906c239227146ee0b191baa41747ec03e520988d60fea903c739029248163079203a20201fa900c60f23ff476444943d187a20f8418751fd85aa0b4c01051fba202183a8fcc89b1162183a8fbc5530ac23f2a8fac11500d544de0128241226d47ce11882aea3e31fc432587eaa3df226c42551ed832214d28f5d1eb23da151c2a990d8a3db47ac85f853f218d47ae2a4855f0aaa42da8f4c0170115479e87d8410a3cb010423d83f680f701d4015813700f5478e036806b0656046a8f0c18d031e0c3a8efc03707f14776015808123b7440430651d9913622c28ebc04307f54756195811ea3a710dc29a46458c8a10e28e8c0f3091d230e37a83a911851e3e37a878ea39f0dac38f8764a39b028401051cb8e221bbc3cc86350ee9033e16780cf06420baa8e4c623041609ea19fc2d1067d471e3478454a38b37642149052a38711dc36551c183b643fa385c6f30e1546fe2b58502a37b165c1fe487d90fa10d28ddc2e5070946e6406886b11090cfe1d3833e8ffb232c3fe51b7864a01ba8dac8d5115546ce2dc8410a3630e8c3e883ec9e970bdc1f64337827e3d2a165c2cb066d1c36379870c90db21b4470c8e311c146be18283eca35b07241f551ab8ec2140a8d4c42920b5469e22e849090e3165c1fc486f90de21c446f485391a2214a42ec8e310b9469611285c08e0f1bcc38351a38d0a19ec33790ce8e131bcc38451158de644528d0c3ad0ca9462637091889df7052477d4855828e393a3fcc7f910a90b7616482dca33f1bd438c878aa33b0b443928344a3370c741f348cf91a2233a8ccc6e10ecd0bbe16782eea32f1c643b25195859e0c7417551898c421d92466d1891199464e0d99191900a463e46a8820a31b1bcc36f83230e0d462e2c485c0a313236c42848c38e4a1e3a460c8c311813aee09f8ebaa30f1ba417650f985a243e2174c2cf05d10bb616782eca1f31c9487c51858bee183a8c1c7190f194606074811ca2ff27fc25589f4a2fb03bc08e4815917220523b6c4cd02590b9e16782e68ed31db43578768a2f7290455d834f158145e6168871f068545de37c80ef08ba123a50cc6f30db628628bac6e10ed645ce35f85aea2e30b4419f48578de645c21e2c6e30ed50e3e1c783c505e2215c43651438de6450a1f7c6f7045216442df41218d5e1b04240411982420be408c43eb87de0bd41f54acb959e2b1c3d08acaa2e30cb436e870aa2df2e1c5da87b9177145b65c58bc50f3a2f1a8b5c16522d311ec27f5167814204b28b2c16922c700f404251618656096a8afc16122b54576068915b807202121e7c3df079e0c3a8acc27522af00ec0435155864a096c8a9c30307cd454601c816f0109453e194870ca29b00f41fc51498de645228a5c03d010d4526196870ca28f0c9419581d4a283099c043425d81de047a12bc25705ee097250cc32d0e15125e8a08a19143e125c5135145865e1c328a1c32f0e1545062508a1b09362852250c4a10956284a89fc56f0a7144f611685890b7d44ee36d8704a27300b489bc07d226b0aac899c80511aa2112898c091012601b403580f707560cac87d512f80ee097a896c8d3106d44ae03f912989c6449e404912591722242891c5fb224600640f385c10b56194c1fe86270e461b8c22f86caa24708a41138654907f1b8436547f78fee20fa890c5fb0871447e34c8454905f226c417511d899e1b2a88dc68b0bf618a241cc8d5107144662698438a1ff00b487f807d80ea01f288bc5f90516097a88ac32d0e131b64384511380da01ac888c32b04a9231646d88c4a21f20a446a87faa21b1994306510b8bee183242bc8e310ad0936126806ca21304040d95107906e234c40151058d16114a066c3af0e320332881c10d061d4406458889b101543fe0f890fd900e20ae465882a8f97167430640cd8dea14ac3e5878e818303040668020a1f71bdc112830ea1f30ea41a2420783ee081c01050f7865603bc248811d21eb013c20850f3a1e62f0c2ef8ae4a1e7171c2e68ae8a1e308942df50ef81de123a2dac5870b6943b60fa82010041) (ReplayFast.packedGroup 6 0x211493181d2a493492493ad239030e3d72937c191244a48e446a8845249215bc04a81d3050a498e1d982aca493424c74692291be947e628b842d23f2061c924924d8c1e3d92924c42f1162226c725880b00fd47e69378517199e493414e9249247249ec1dd92750aea111422a91f90d1e498c700528b8d1e4a2613f896ea4f748e493a844523f209fc4b789730d1e1da293ad0a51d2248a46fc526f8a2e333c92692618ade11428fcd2611bfd396e392834090cb044418786c90921145e667829d085a47e472d886520c241947d2905d0c1e22ac45788d5117220844758891245e1114833926f20d20f042a887c10a2e06d2937c42b0d1e115429e857309c6417a432ce5b053a2194917c13524570214794c089007609ea432cccf1cb647e4216842b1e520ee4915818124de49d446a88ab10ca2234917860f06be11147b28333216249ec271909d02ba13340428017026149d64108845036206d4156853d050a115404980150092021493a84450aa21514942815d21421a3c84f52859ece1a3c7b452759bf23d8408081551e0549be1dc842d211e424c30788ab11aa20842a581b4a4573ca41dc8e5b23f210b42158091012a00541428085055a211446a88ab111a48bc3078f6502ba42742a284e2a40710b494290929e53333c72d91f9053a3ec49158fb5115e111445c8fbb11223ca490183eb1f7a0eec496899d02ba1da2901c42b0d1e115429e857309c63eca766c53d08a9396e217842d1cb6419473f9229243e183c6f28005115201244698093106e0a1412f901c9cb747e42169203026a396c1dc926f027a04e40a08e911d2a38dc747860f01421db426688ab115e060409888d511720ccc410884510ce0d7415782d71d9a00cc01f8d4b046e39aa766c0db01fa152c0db4e5b885e10b472d921502863ecc8f28ecca40747e4667842f085a480c1dc92490302493493a922f0c1e111474a90b100fe201446a8821036a49ee29e8551238e42ca93ac3b9115623544108845036206d415682af050a49e407e83b9085e22bc45888b91136219c405836300fe0b5c7488e4b1a96151411b81011d1e39ac71b803f0142056406d524d885e10b484992051d194926216922511aa211415682af050a025c00a801d00924924118829d085e22bc45888b91136219c405807f1a9608dc9238e6aa493183c92451f9a3f2493409a9275010a005493d8090a4eb493409a91f924ea065c8ad921302723b0293ad24d026a47e492bc091002a0212926d24d20ca10bc216860f1152234c41b8f4f032e134c048809500360a14099833304c24072926c42d249a06040cb9257077249d47b2860f115623544109276a50f11ac2725257a426493692683b9085a495c3078cf71eca134c0488095003604cc21c83a50e4e0d02942c60f24af495c455524da4564934455809511aa0a1442282ab04823eda8fcd1f9026a4a047d28e7f026e04fc7a78ef520be4a0e0cb9236a5034a040cb926f1e514a0609a92811cb649bc09c84d322ce38da940c135027a05240a18fb31e5248dc76651f9885e10b48fc9065240a39fa8fcc42d24060ee48fc818125023a5430788ab11aa208442281b1055a0a1408392791a954a0690183b9085e10b403f880b100a226c46a88b11096208430782ad03620a1408392791bf947e690183b9085a489446a8845055a0a1404b801b23f2392c74a84d30266183c19988af06be49fe45c8866a3f3489446a8845055a0a1404b8049085e10b403f927f101647e46fe527fa4524922901c42f2456480c72d480d90d62032920c56b098e45aa91dc18124753c1e2179240999f333c21e8f070322061c7b0527da2a23c0a783cccf087a3c1c830927b832e3d3a936c781098e05bc2b484ff24aa14ca783c43d24da3ed491783b91156235442282ad050a3c1c6fc92798092024a783d26d087a3ed491788af117222447839099077222ac46a882119de333c0c09277026a04e47b08f03032a0284266813106821c9c21c5277820e06c2411c8b9104549b62128ccf032e49b41dc9275885a3d946c0860f009222ac04988d5050a49ce42282aca4e320dc4698842a4df04f4725526da426333a933c8d51119495623a8490a497005400e9246a47715840da5231846201a2783c42b2495333e21f8f07087a10b491d906120d241948338ccf2462183c92788af20be22e444892551f4a15c49335255887a4184215855b09c604d409d8f4f248a3bd291dc43f1e0e10f492a9239247637e46ff8bef1c0215c43c092678a6e14e4267809124cb0144248523ba4aa10f4932923b245e22ac46a8845012a0a1415582412145499621f843d1e0e4994223829d0ed21a9c4de48a7914e2344472523b887e10f4783925524ca15c491d809100a6014493387810a6e49ae29c84cf24d31be4248526799fa33ec1e881d3029e3d9a91dc43f24c21e0429b84d324ce3a5484e84492475499e9148e4aa4cb497c9309263249e42949148e90a4c742cc9148e98a4c342c49148e96a4bf48b492ec0150121495621f8f07087a10b42159239084a49346fe92550c1e49746fb524b8ab6492a92ec55b0282496e457912509c549662638536a4af2354422923ea4ab37e46ff8e01249f131c3c0924ea4a710f421f842f085a3ef47da8fbb242a1e047d99251898e493e2b48536a49b48e46cc4f07885a)) (q (ReplayFast.packedGroup 6 0x4bda972ccf9258a3e9473f92f30a7a15cc83483c123ca3bd403d813725c94bce67c8fa5258a4b44830829d25e64bde83483eb078215444cb420184024bd610183f8a5e711148e39066a5e3152c977c10703654bb6081802701714bae27092e9a4ce2202962ccf920ba108c83152c1832e4912919c8ab11aa22027b4c7ed0fce0ca41f2819b053214dc21b86569d23493c0cc92c099f3145c67c92c51ed23a4497490b30ada48cc22292df21614ba67b4851719f23a449628739214215b484c8445213e4b7e34784529023235440852d3832e05ea948c30507c933e667c8e91249b00f404284f707ed3a462288f6899f34b4c7b4842f1d223a548528cf90a7a15d47dc83b9027a01fc40288d510424a049488181247237f267cce9125a6429422290b119ee33e428b872d215213347b250a9a5be13f27dac47908e64a82748d2d31ed2145c21787331d2214f42ba85731f7a3a6485483b9027a01fc40288d5104206d4948818124723802748c5171ed24b4c39992a31f6a0a741dc8e9104fe115434783eb2152152c5864e918e5a1ccc9518fb507723a442668f67088a3d82853c47b25c13a46217842d0a0613f409a847b249a429c2228e91214647742cb859d1ffa4b9e02183f8a14f10bc74b90a700fe152c972c10325c7202441181b89f6b3ed47de8445238e3eea970c04107f94b7e23c92dd88e64b2a96dc10301714b663f687e706520f9296bc5330df203dc24852d59196204a969cf6925a3159c22852cf84420a6a93ec4c70ace0644932d21d0a6a024422e9264a42b01240355213803604cc901c2d106813da628b829d24263da484992530e66425c794872d1f620ee47ae815d099a140c90189370fca24b27b4c517087a3da490a9233a1321ce485252158a2e3da490a81971eca1ce47af52158a2e3da491c92330e7210946fb4f69a4260a747b48f2982d23ca491651bf898e46fa7b4d213087a145c3968f691f6a0ee490a81811ec2057426685030a7a4b3c940813924f94b3e412889b10960abc11884251bf24afe024803100d9485621e92392429209e4358826a42b10946fc4f69887e145c3969215032e066495f8f6725823da2966c16f0a0a11f423a92cba54210e2960c4c70ad21e0427e92a58a66469e37c91a6a543180c30086caa42b131c909921502ba04b400b8084a42b145c3969213257e131c14e9215249e0fac7de83b9254204d409c8f6922ce3c2a950cf6902ba04b453a801b0872191c04b5215887e131c85a85690a0605747b352138a2e10bc21692132582494c21e9215254a064491c92a12596481c21390aaa597109c84d52a5885e10b495252c983224aa2962c7330e6a4272929d0930e72423290ac51724264b0490a83b9027a3c1c4058805113623544258821055a0a1492980950302065c940855b1ebd4b0674a87391d1d4856217842d242a3eca940c3b90369484e28b921325024b048498733212e15dc96284cd1eb94b1e00a83f8a58b1cb428181531eb94b0621e90a50e6642a42bb92c1099a3d82961c16508f6141a960c72d0a06054c7b052818e5a131c2b5850302a63d7421f9281257f1ccc7b2528183223d9c9278f68a4ef005400e827f0425484e90992531d1a3ec48478f07027a0ee44058805113623544258821055a0a140498049252237d2929c43d1f6a3a441dc8f07027a202c402889b11aa212c41082ad050a024c04a8049030249dc6fc5213a4263a347d88f07027a0ee44058805113623544258821055a0a147d88093012a01240c092771be9484e14e843f2502494c7dc8e9521620ee4783880511aa208490992bb0aca4af60c081b4a4a7145c3999213a50210fc28b872d2426494c1dc8f071016201444d88d510962084156828524760252929c4c718463a6474b8569249e1e0428184fd032e0664299925502e9484e9099252a577493c1f5827f12cd4ae610a92b785c60c3a95ac3eb256709fc52852b1a55e4254222908ea55f10fc21e90a6a55b192c955c27f1625465e263924f232e14da954c571241d4a9e3c48536a54b42949039098a54715d422852a1885e10b46a58dfd240e37da94fc27f22e22c2294ec7810cad4a6e347929984fe2962279c4f308714a5e36c876aa52b0e9c949c71f06814a462a5810703714a3e0808062a4073ec409c814124052b160a78084957f2b141a48abea51b191c21c522f864e0f928fcc54309c5333e89688a88a2f0a748fc922f199e145c8fc9065251a061c7a7528da2be3bd4216842b24be417c912c60f115e22e44489224999f47e414e922f199d493678484451e05480e84691511dfd333e28b842d2406061c667924ca4df15e48e34ccf8a2e47e466792030322061c7ae88ab11aa211493792858f2a0eec15682850126005491680850ed206f44ce526fa4de11149428f6924f715e422a526fa15249262bc8450a407333c8fc8517085a497c0488095002a0a149018085029e493421588ab115e235445c884511220ab41dd84510a7a15e427190a0a44b11c42725203a4be10b421590932406423430783b3115e22e444884e30a7a074c0a78f5ca3f3145c8fc90651cfe48a490f8de5004600ac02492491de947e628b91f9244a061c7258f652452487c0a18d8100463b04931c0492493043c03552258a2e333c8fc9249026a49bc14e922524f6025446a8575050a) (q (ReplayFast.packedGroup 6 0x49147864a77877210b478384d314ee183c45588af11aa22e44228867055a0d7c8b4c2850666025c00d81329e0f48e421d842d14ee183c45588d5108a0ee46c182af153b09047b74a77887648e439c8a37883e380a474c01d04251d1e21090b88e1f0d7428b843b085a3efc39c860f115e22e443388912602145c21d835d1f7e1d1c387835f06663cac269881d82661dce00d80908e8f04d40a38f2b248a3b3a387c5170876110c7e383bb1f921e041ae8fbf0856138c29e853709a610ec795440786ba145c220843b085e10b420390b71d3a481c86144078a2e10ec1ae840707724bf428b843b06ba101c216870f032e3dac39c92828e1f145c21d844306ba101c3a38a770772110414e8095053209fc51b870f07d61da458b87330e7242fa387c7950f02039c52887e514b1039e0bd817f09a6028490e853b02660b441a086c10e1e124407382f907ca2a7458c839b0dde1dcc0c188e9113e207251bc29d0876110c2038747012a09fc14c8a77077228dc0bd84d3241e49f253bc13d02823a6a51bca51146e295c1f281a9064e27223a3c42f085a42f49038ea2880f10bc2168fc51f7e481c72e435d8e8e29dc2c1851706ba10ec20f8e091dea48e21aec5170e8e3c1c53b829d07d6495429e843b080e0d740cb915126150d7609c81350772131c28b843b085a487491387330c1e22ac45788d51172211447588670f821dbc29d835d26161db41d8c0a7014a12421aec29d007245a404582cf05ae0ab41ae82850666025c1d8805300a24adc13d52279e2e48dc7ba4b899ee648dc78a44078a2e1d1c7838a77053a0fac92a83b9098e110c21d92c5244e065c2948b8914ea29bc21c84070c8629ca5c4c43b09f23dd43998b8d16f610e420386431711489e1dc84c7053a0fac91c921d246a29d421c92270c8e180c29d809700a21244359845d0eca141291ac3b902de0464956873324694ab6706926d820e246292ac43b260248e48e7c41f1b3545a601c82ad050a025c00d805124aa038a53bc5170e8e3c1c220843b0ad23f0453b813922a23c3a53bc43b088215a47e083b91a12110c862829d25e6473c8b484c909da13a42468a7514da29bc3f0849b14ed473e2b487e50fc60e841f282f9064e0674249815d14fa27642548a90a2d315a46848d0722d205bc96687db14e945a67e08f0f02063db40ae8a75139a10e408c864724f13c1e29e91cf0ad210ec93683b9255a3a8409e91691e0d4ab621d84430a7a473c2b4926d0772131c14e842d255a0fac04a92ff026a04f409c8e4d246e38e297fd2c504fe4a3458952c5a1a61a8c3998a7509f22e328e7c44108763a747e0813d07724bfc8b4c80b100a226c46a884b10420ab40da82851ed3060404a47478a2e1d1c983829d07d6110421d842d22d2431c8618fc10e660eec30788af1172219c7b4813502724b147b68f0f099a00e405084ff011604c437191ce9ed31104221843b218a0d7c7b483331a12341c7b6815d14f204c427f8439014e1b8c9505169a2d210ec22190cf098e3bd498653118876110c8678d111a1e42a2986c5372613025491fc64f087145a62639307053a0fac21d842d261a0ee468c860f115623544108845247e06040cb9309026a45a4985530988760ee414e89990d464c240b78a7909fe10e437186030ec93466221843b0e5a1ccc68c90d3261f345c854530d887610b47e487330776183c45588d5108a4c0491c8d9b055e09047e15307a60e110421d842d218e430c39991fb25fd4c1e21d84c724da0ee493e92fd9d423c1c405889b10960ab41428ef5012949f621d842d24fa4ab60cb8f750e664a0e30788b11136202c97e527d87720a74221843b085a025429b828524fa1ccc30788ab11aa49ca93ec3eb255a434a936c42d1f8a3f2472e87330c1e22c444d880b20c204d40a18f2b25063b3a830c42f00fd1d1e28b8443088210ec3a390c3219e493c77ac1971ee11d1e28b8ef524fa10b430788ab11aa21144108441087649b46838fc120c21d1c983813502723db478784cd014204c43b683a706814c1e1dc930703020ab40d8828524f2041c7025307877248fa936c42d0c1e22ac46a88451042110c21d84c726064c1c3c0924f0a6606040cb81990df249b4984d30b07720ab4142927926114c2e09c8ec2a61306c476181011b054c1e1dc82ad050a0254982c1971ee54c0e221843b1f8e493c980c1971e5549f62168ef50c1e22c444d880b0a2e49f497fc44108763a747838fc0a4fb145c2168ef50c1e22c444d880b24fa10ec92781971e564bf67838e4ca4fb110c21d8fc71e0e3a8a77acef50e5a145c93e9061887611046848d070886418486252f38876110491c8e0508424302972c5970c194b1609a8f690a0549f6221843b098e3a44281815d1ee53bd628b872d0886110421d8ef5218a341c6849061a1523da62668f6c9deb131c2818e911d4604d47e383b91e0e202c402889b11aa212c41082ad050a02540c081b1096e06d267cc7811ed1145e28b8cf920ca4b1477a906120be1cc49249068a0c33bd495192c49f4b15d4263927d09f93bd69628cf920ca145c77a905f0e6241a4228856d20c2111496f90669deb4b1467c8fa5053a4b4483092e522a23bd4979857320d20fac97dc10307824be648c8119009248e401892f781d6478a979c44520ce3e9414e84550d1e) (ReplayFast.packedGroup 6 0x3fc2b384c70e1e29dc14e924f0a6e0fac58783b9053a2dea587c29d07d632147f1470f94ee03fc28b870f161e48d490252458aba2e1291ac3b9053a065c0bd929b07d61da453c92278e661ce47bf520587720a7491c92270ada0fac9024a6f89a614840bd840114dd48163b483b9053a48146435227a4723c1c1f587692392134c0bd8a79240b1ccc39c90df9c2e108486f51c996f614da587d1c901fe159c263870f077229dc14e842d032e066490283eb2556489c396860f1162226c405906104fe2c3421c86450c06190c58c876523122c4436c8b0f162a1e842e48eb8a44f131c28184fd02ea11d432292690a6548162b391c6a39303fc2b384c70e1e0ee453b829d249e14dc1f58b7a9deb117423e849106024b2a387ca7701fe0a743878ef5032e05ec94d83eb0ed22a7453c906b87763cda77ac29d24723bd47a8c56d1e0d3bd6217842d1dea36749038d409e0f1e04347853709a605ec94c4ef5853a0fac3b48a9d2452399c1dd8c8784fe2c5a54ec7330e723f4a387ca7701fe1c3c2b384c7032e2a7422a8d7700924a340494a9d953a48a47224a9d898e1cb43998e91190e2a72387c567098e493c29b921d085e10b491c8ef51a821c3c6d34ef5853a0fac54e92291cce32161dd8b7b84fe19145894a9d8e5a1ccc64290a894ef03fc14e845108a615b434f499188022dea4c5d2d101fd262612082ae8e8f15b4228450187720ab21cac4c7243a159c29b8455012a49941d684fd06bb1f248c140ff8a2e0e541ae80fe876b06443bc435d88761104835819106b90e5607f8517088210ec28080ff072a145c220843b2472024400a8ac51eda360c28b843b01fe0e542218747076a262a453c98921761cd4453498b8a2e10ec1ca80ff012200545628095050a497c21682ad108a23544558f710c1e262639987390ef242fa1dac39501fe024400a8ac5012a0a6428b843b088611041dd83b5114d1de604880510b6b15c43c0926b25910ed61da83bb22e20a1414e842d0b6a1de430748a78122014468890d10ae21e049648539099e12423bcc8ab11aa211454e82aa8b6b0d341ab8965131a25ec13d864b0c9207fc8e48991131625344c486ef0ef2173410e88a70b691d1e0488015158a3dca1cac0ff0a2e110421d83950a0306440c38f6c872b145c07f8395088210ec91c8501026a29dc3a38d4d0286360c91b8d6894ef204c85b81491d39204e09a88131d36051c72692451c71204e09a814302923c1a3a3c747026a204c74e81431eda48dc78748139dea131c9278a7710253bd609a8ea102863dc491b8f1294ef10b4399860f245222cc53b884d90d621325c4c1d3039e0c9c1f34a77826a0ab41428097003604b47264813826a3a940a192268e8f48e41dd87471a9a38147068149249e380a3a3c3590776204c3a38a772452052485d4a779d4a4b242698e4c90273a7491490c28e8f493c752922921a1140607f92390a2e10ec1ca8441085e10b42808d4d1c0a38243a392071c051d1e91c842f085a493c706870f8e664812280c5010a2e10ec07f84410e1e1d1c85b8e9d21861ce491447478a2e03fc280870f08760a7421788131d4201fc405889b109621a415682af050a08c411b80972016005400e8747248d204e28b80ff0a021c3c21d8395053a10b45c4843b0e661ce485f92c909a63daa387c43b088210bc4098e9d00fe202c44d884b0e1d204e21d8395053a10bc2b584c7249e48744098d0f1d4201fc405889b109621a415682af050a08c411b80972016005400e8a77248d204e21d829d085a204c5c4d2290c1e22ac45788d51172211443382ad055e0a141188237012e492c736481388761cb4399930e8a0303fc91c851708760e54217842d0a02204c6a68e03240e3822409c51701fe0e5421d92390a021d1c4098517087648a42108e9e8e8f10ec3a3873910271084864474788761d1a280c3bb088210ec2808e05249e3832280c3bb0766110421d842f17123a7486190c7245200942bb807f0e5a201c46588131eda054c26685010eda07442358099014203f405c8f0e97130eec21d856b098e493c90e90d11d4a345c9148a778e5a42a21cac443088210ec217842d219e3a8c8628191240e42f41ca813502862e221cac42d0876110c8678ea3088243140c892391c16009403e880b113622c43068597100e232c409884b245210bc90390bd053a0e5415682af050a08c411b809724ee4032428c45d0d950e562208443087643142b583b306ae3dcc0a9876d03a22e2404c80fd016d0b7e127811300d103fe07f85170876110483582df0a2e03fc1ca4407a4b6183a1cac43b06bb48e420f8de685bf065c7a840ff8a2e110421d842d08560d7420382df216e430c7e0873902820ee430788ab115e235445c8821108a219c448836309ca0b5c2358851030203fc18983951e1d21461dc92391c0a1c3e157824121810b7e28b843b05be3bd421d92390daf107c70442df86ba145c16f870e872b02c40d843138072055405080e285bf29dc21d819705be05047b542df94ee065c0c0843b085a10ac91a860f115622bc46a88b91042211443388911ed6139407fc3b906c61b5c1af843b055a0abc0d88285016249e46c18313072a086c16480ff046e0b7c42888db10b2318c17852358e723daa907c231055129de21d8a77026a04e40a08f079ed6)))) (q (q (ReplayFast.packedGroup 6 0x110c44892a3053a10b4599922b029e49bc587860f1156235442282a9009248e4018927903760a147c380690776483a154d26f053a48ac0a782a9012a4a147c34e558e461e3a154c2851f0e0eec1548f810482361a599c44108862244951829d1caa012491c8093031e061c13f926f0ed239843258f870e662ccc0df8a5c9cc309fc94f8a59168e06f41a68b129cb71ce43074e558882110c44892a31caa396c7078e611c3d396e2208e5b1d4e3acc730c5551f9d396e217842d2452481c39990d89cab1a3c14e9288990b01f489982ae96670a741dd8733162e2d3c59983e70f420ca45a54891885e10b421590e52546435c39c860f115e22c445c889b1122202c272846b190a3ac40408e3d80460fda642d15f08e23c72578c4cf24d244fa577caef15ae1e84578499188e202e21aec56f0322025414c840317120d74048805100a6005400d8a6f0c96134c89f817d0df2469c43281d523360382425d13305590e5607f926104bd0d8e2b7845686bb064404a856f098e3e9422a8537243a29bc1d6835c84bf097c1b1851708820a741ca8135109604f40a0922b1d4d212e09a8fcb029248ac730439584be0d8c07f85170886110414e83950772212c872899118ff4b7c2bf4991a1aa115434783eb0ed22644873484b81fe145c220844306c6097c1ca829d109614f47e790d725be0fac3b48c7e90970e5414e884b07d61da41dc8e9118ff0ee479b90d890971154347884b21ad2c3e399873921b129de024803300d11e0e3c182990cad212e2ab8fce872b3f2c7ec8fd71f9e14f422a868f0aaa3f6a12fc517088203fc1b1825f026a0a74216922b072a0ee409e8139185e3abc7288e3d099a0284098812d074e13b429e85731d661ccc3078ead11561bfc46a88eb0f8913b69498502872b0a7407f825f026a145c2208363245631fc7eb8e6108a2050c2b98f2f1da60fac7ed84cd01420eec3998131025a4a54643425f86c603fc28b89890882110c14e857307d629dc12f922b02de057427683951fae3c6c1dc884a872b14f42208f2f1e662c440c0928d24f20e5444d88252501097e220825f083a438212fc4410ae614f4216825f07722c3c399860f115622c446a889b11d6202c3e290610dfe3ab2587c41d21c520de64284ed2565097e217842d1cc23f6c399860f245222a44588d9f11a6226c02488371016024c0408285000a097c7cc4a778ae610b47ec90e521d20ee4399860f1162226c40590611d62454478e884b82064be21cac3b9085a22c4425860f0e660e524c4c45101fd0e5670f898921c50d8e07f851708860a741b18135072a159c53b922b026a2c3c2698197243a04b4097801b05aa029c052809709220a6429d878706810e5614e839514ee04d472a922b161f2c3c09e81411c9d39562698197025a04bc29b92a705aa396a587cf2d0292391253bc13514ee2c3c720c19724ad2c3e79a81411ef929de53b8fd10292399253bc13d02823aaa1cac135098e140c27f86e3072a465c0cc8a770eca2a763c392a494ef1e049524395826a2a7409e8139098e29dc1ca9151032e3b1a53bce5514ee390254ec395032e3cd253bc19722cd264639a924486c70d8c07f8a770a2e0a7420183eb0ed22c3c7bf81970a522a741dc8991244e3d447c74fcf885a10ac39c8406953b100c3b4829d07d62a747f18fcf07762dee39a899c953b3dfc0cb84030ed20a741f58a9d16f649e483591c89eff100c3b4829d07d648e404a8b7b077247247bf91f30e6a107c70951f3883e38a27bfc7331efd47265c6928d0a4226427bfc3b908063ccc323843909a614847bf873913213cce1dc899896f72dec20f8da296f714f4216842b153a183c45788b91122138c20f8d9c961f0d8c07f8a7708060a741f58b0f16f6065c79983b908061da47c7899d1ea31cd47bd4f33853a03fc53b836316f62c3c201876907d6065c1dc84031e663cde399899c9e670ee47bf8e918e7226725bdcb7b08a92c3e07f8a7706c6100c3b4829d07d62c3c1dd8e911f9e1cd42aa8b849d230eec14e840307d62a744ce4b7b812a29bc048864b099e01449348538961f11542018b0f032e3cda587ca6f09a63cda201c56d238d0d8e07f8567098e29dc14e84550d1e0fac537819703320d8c20183b9087219143018533234e13f43b286d91f1e29e64cf89970f42266a201c4c70ace11545bd8a6e86c729dc20184c701fe159c22a8a6f03320a74347842d06c60ee49468093002a007404384390c8a180c299827b234e13f439687652312183c3728215115608c446a8867908a0aba1b1ca770806131c07f856708aa29bc0cc8197053a1a3c2168f3707761ccc30788ab115e235445c884510ce0d8c16b928d0126005400e80870872191413d86030a66469c27e918923e60852537c0950c9614da387c55d09c5100e201870f14ee03fc53c83b901fe145c14e8a6f032e05ec94d92b494df0a747a883eb161e29bc642d2ab16234a3404a4b0f853a3d441f591c909a605ec9594a79853a3f3c587819702f64a6c1f587691fc60eec39a8a78961f3f3c14e8f5107d61da47f183bb0e6a321a201c29d0a2e03fc53b8b0f190a3a441f583b9098e4aac1dc829d04fe10e4321840316213a460cd83b9053a3a4413f868f0ace4aac94d8b2f07ca13ec1938b1f095a27f2642cb0f0e1e2dee0cb8f32961f) (q (ReplayFast.packedGroup 6 0x100421d84430e8e145c1dc829d07d60ec4225851707720a7441b81971122057495d444b8ed226721d8c25f01ce100421d84430e8e145c14e83eb161e2bc426383b10896065c04a80910a76487414c805109221b04909444b88760ee44cf87991ee90ec621d8b0f15e2131c2218747076214ac3968d1926210ec6263930881cf13b422580e7026a224452940e7889613b421580e70302065c1d8853d1e560ee44098a371ed5204e7b587391ee10ec6276844b01ce065c14e8f2b07723dac0cd83b10aae265c49883e5064e0c9453b81788763097c22588ab0cba039c0cb829d19f21cb42768f2b07720ec47b5442fa3fe18421d8c9891b05039e073825f0cba22ac3c0844b09da0a74217853d24720ec41dc8813153a2232409d253211a26246fa43b1a4723ec452d83b0885f024400a801b012a0a643c08cf90a6e134c268808516660f140bc83e5064e0c7407040e789da0a7413f80e7032e05ec49440e791561e0431884ed0f2a0a7421783b901cd10be4558781053a09fc22584ed14b625cc217853d102522ae22584ed04be0d042219305217a433c39c8fc70772050491c8a6e81cf142413f892902f6065c04a829901cd13b612f865d053a131c2b48b8919a61e049278cf90a66065c3a988ab09da10e24b4cf2b027a3932455cb8919a6493c0c0829d04be19742b48cf90e5a065c3c08c87033633547288f2b22a2131c29986f9033225a413d803b010a13ec455804924f20a5c630830f049e01a4193832f0fdd22ae2168f711b063b0c08081b11042235445591bd0c2139461dc930299ab0a7413f8cd512d324a44b3896d09f60f941938969095a244266ac3b91e55334e64384431712097c867844306b9321e5c4825f0682493c0cb8f5c9713097c21d867d0682493c0cb8f6496671fb494b87ee961f1cd439c90d095e342ec33d90be946f06d44c584e287632bc421d83b1111b10ec2158a3709c6224c446889b11aa21a4410835f037226241998d830206134c09980a11ad10ec62158c7b1f7e138c449889b10d20d7c1998f2b09a604cc1d8853a95e310ec1dc91ce953b10ec51b87390dad28de21d8a36885f10bc2158fbf2256397252dcfc50e723efa529cf6b02823caa409c5371026134c268827f02f61dac1e28a5714a61b642558a5a94df382c4c4c42b0aae26224cac1b91317463c446498989c6223408388d5116320840dc444b8896097a41bcf750cf63dc23a3d1a321a5145e7e2867b1f9113b637c813509fe117477a92a1261631e2203c59723bd100620090930d0a42ca200c67b0cfa425a1cac443219e0d7633b90ca86830d04849843f21610d06332867d2129097e12f80ff0a2e110c220829d06ba04d41ca8cd720fe48ac7418401254641cc0a28f551df2061c0508095025a04ac14c83408803110466b8cd9026a0a747d48137027e3be47aa9073014213343b68131032a064c2768573092642041f583c1080226521cac35d026a097c07f851708860a741ca922b026a224420388370e8d22462698197161d20de263856709fe100c28184550dc62c443b281991539101e09a8407098e159c27f8f59032e49923a3ce491e4e04fc7a944079d1241dc09f8fac86bb097c07f851708861104216842b06ba41f483f8747106e41cc203915f24de3be484087312449101e839907d085a10ac448853d25be101a448cfa920e641f414e84550d1e1da484083eb190d20de2208747053a48ac8a88f291df23ea42288573235a4bec84047478886110483f8747106d101e8408731080d20de839907d1d060a7421690611016226c458860f0e624a2c8404747a5461d1a402c8d510091d1e2208e83088641fc14e8fa920c2201446a882108a214f42b9908107d60f0495e883686bb097c07f851713162ccc1ae856f0322115404a809114de192c0288af086bb03fc1ae851704be262c4c48b890a7a2ccc14e840307d61da44488747009248e4018927900da01ac0cd8199052e0cac6698cd507821cc48e44cd599c633941874cd399a6335418747479ca21d1c20e90869cc3080c12b4e519bd2108483a4c87878215743988b84912310b4215889096674984221907721120a747d684510ada0fac84587690e8f0f04398899c86bb097c07f8517053a1d1c0c89239012a0a14599835d25112cce2218e891be244dc84247479316097c07f8517053a1d1c5998e591d023a1c72883eb0ed23a2c1e08731190d39462b68e509667145c12f8b33171310748414b338a2e03fc12f898b0e8e100c59948919f4e22442034b33885e10b403f880b113622c4307860d1666165c2ce842123be2e22728d29b25a63c1a5c4d2e71b592cce843873120e922467d787311f4d1d1e221842d21123a2483b90611016226c458860f0e621d1c8454865898e13fa154c46b1c79097e12f80ff0a2e110c220829d055204d41ca924910ca48ac599818725462242599c135012a024414c801b171215d4448812b025a0b441a0c4d70681219609a88651d62021400a8091030e3e12587c7730259224672881491eed219609a814302923e1478e90d70fa3061c91b43958ade064491c80950122073c0e9839f00a601441938b8908aa1f4489f86f910ca45f2154c0ff04be145c2218441053a0e5444892a305522c3c915814f1f052c3e22090d5053a49bc3b490e70e6a09fc4b942a98882) (ReplayFast.packedGroup 6 0x334401b88b9881e22e420852ad8cca22d2955c03308f6429c06e80e30dd2044c17452a9891a121459152a7861e044c53b52a581ee124a886c5f122194a7e37085aea537111442c498981222624049529989ae4a5e1d29202a52b025c1d7865aa5270a5c14c830ea51b11d48e4498987562622126c03500920932945c46524d141f62a2907ca513002405c528582b202840985283887204c493ec727240549de26384fca4cb028c2438468a4b7197c30641fd83fa008292bc2f5033907ae0f587f2a4ab17e4897525380a2014c187524b8086135c26a8ef907f90d060ca8340a493472421c524791a604ca922c585136948d600e8214a20f17dc131910700fd48ae3c08584a45311c496d522782322432912c099026548762fd9118a43314140989213874e228a844c5ab2111483e2d590a6815b150c26f401383b607bc0568012a40b09d401d808aa3e709bc04451ed902a20228f3c32504a90a4e06d86eb01b909261498248a3bb064491c51d18922478491c51cf8aee140a8e5c31f05d147262ff91a58bfa1b2a8cdc0db01ba1bac174518f8dd20bba8c5c0750bf2488c406887ca307100436585ff087145f62fc8874a29f01041fc514590ea226289fc6290c5a1d5435247bf8cce1bfc3df513d814611a2446c01f0425039644682ea81bf039400b80dea277061c04b513189aa1b2a895c75b080210e279bc1871e6d445e1d288a2a11317ec1349088a2072014040505d806e4182039c07320b943de3aa8626a1e316ac8ef4789805a076c0408777a20e1c0a149c68d0bf6013c01b906107ee01b42078115021a45dc8f387890526195a124c04f006e41848ef83f700da043c2d182490b7e1dda877c31f0dd60baa874c26f2295439e02185ab07f9439683f8278a1af0ea43928792a1ab16242df50b181220144187507f808641fa852c45d091d422e2fd90898d1a18a283fc5ab07f141f626084e0a0ef04548814f8789823e1a839c80d010141be40180808eef1ddc209506d8b5218b437183fca0d700e4071506588c202a2830c04f00d53f66002912e9faf1e042994fd180aa024c142912e9f9f03c407a80209f5b1cb43084fa98e6219ec3094fa583b644ba7c3c53f09c13e161fb8f838dce16ba7bfc04f00413df6398867b0c1d3dde1fb806b22ee103a7b2c48514113d662cb914c9eab3d548974837906e01a27aac84110f93d463c987e89e6f05348b34a5b8092296a79ac29124053cce02a8285012d3cbe0f080209e530f8c34882c49e4f051478ec02b01013c6e3078f078866138a46dc14d11b53be62d385ad0d953bd626992a89d8f1b6c2c485ae84a304341284eb184a201c25c4c03f17113abe01b804f00d90bc617888e49d5b11ac2704eab80aa3a9e14a809291df0424088830e91db0a5404a48e380aa025a46dc0a101b9236626484cb0b4e1b2a46ac53711a71c941d4920291a309fc49448cb8ad64962128c24904a20c3a464c0550121231e02182129173012489848b580ea47723bbc45d21ed128625c84a084c701dc13145b78de216da130c07704c11c0e03b91168ddb1bb438147758dde1dda204c6ef0ee90b6e1f8840885930b2416d407f80ea01fa040c07501011f460a687d091470b449494395872a227e21d92ae90ef234443b42f191a20bc2435c8d1114521064358840906321ac418487591aa21d2414c8d51051206644f88189143236c46c489b91b6228242fc8db10bd131647184c4912f226c4774869913621a2444c8b911d9004e4658012910f232c443485991a621623f9c8d30fe521ee46988b490f3234c44b46ab91921aaa43bc8c70d55131644484c4886b21e421a487590ee10d242dc87b0869216643a843485e3216c17847f590b20bc2009c7f500251fce3f9801287330e648e54e918dee4692744c46523a13a1e37a91829d071bdc8c54e658de64512728c6f32275379e379914e9a331bdc89e478b8dea1e2a1a2c2d106890d0e16883428f271bd43c9478d8dea1e32382c6f30e091e4637a879081530b5405442eb859e0baa2e0c6f70b81171637b85c48b7b1bdc2de4cf98dee43c22dfc6f70b7d170e37b85c283cf0b4c0f34cd58df243ba246c6f90919125637c8494891f1be424744938df2124a669c6bd2431321e027803504992e26187811105c6036a587c04308f22bc62d683fc953b1dc45e3440189961002537c6ff1375296e087803300d528de6f3842920d90f360c3876d03a6006c05283cd07ba023c4c4c28f061d22ee44d88ba918b01d42fb91dc91571dc432048a7898e15ac8f641eb83d602da446c03f042520de025804d061d204e2f886408ef305a43a3c031010901ce20e906c80e301c400a80728a2f15cc22a425f8e72138a10cc1070aae06e2073c0e7043241bc12f867720d913b617886ab118a216210cc25f087619f4832421184320064108449180a60a5c04943b58dc21daa1d8c45f09b10d060c9830e81cf097c073834107620ed2200c4c90d950ed612f80e70682424c33b909087631104861867721810e569588441088643121a0c43b087a19f485240e784be039c0c88341080210ec2218747072a1da44538091002a0a744b9827f158a20da1cac25f01ce06441a08401087602542218747098e15ac91f85368683039c0c883b10ef2097c1ca83408763039c12f843b076a0d02073c25f01ce))) (q (ReplayFast.packedGroup 6 0x159c29b547382aa456aa34c03b28d151c6950937aa8df156c226546d87660e0aa35c03b04e2021a10cc3b902820862a34c27101154e362fc938ca8cf1f740eb401380ee004a92fc19124bd519619082e6a8c7015407b840ea8c3040c0d942df806a0b7aa2fc1e70041517607e81b8a5d34ba4271545b890a268aa2cc015010523a600a88e8a8af00741f78410a8ab1dc45dc54538c7e22f642088bca8a316242de544f802a021aa26c031010d44d689a807e94cb1214532544b82ba1d1a0c2c0a5030a04b2a24c31f05cd511e0a09280a88b0b94107544382ae4b02a20c16307b60e2aa1fc09f02160382a1ed12700fd50ee9d28f26a87306fc46454378a8250d621e844ca8671ce42f891fa843b08742dbc5870b6d50c61ba8768a36701548d9542f887e198c226542d84ee0222a15c3b9055d50a60a08545284f130412f5425827a0202a11c67d0bee1134a10d2330c19507e21b86170a09507607b848f0d8a4e6aa0dc3c1207550662d185a9080213f2a0bc42d0c190f4604881d500a2014c1e8541588ba504e07b848ea823076c981540f80d6103c07791e2a81b138c839d0731129502e269848708d3029c23454098ada1a5422754078dc61202a02c1911191500e3ab862ea78b04fc7d5d3c500fd3e8e7d18faa89db065c0994335866a13b2a00c03d07f92c7659884b316394ffe85381749f470ef47d1503b8ac606e21f4c3a1033a0be41f44fa387763e8a7d5cfab078240ea4e5c2d913954ff602a840ea7f70c1417a811ea46b005491a53f9803e08529fbc03707f94fd625289a2a7e713d43718762a7e30ebc3c853ef82e6022a9f6c41124d1035606a80c50041125e247849695ef3be48eb434b95ee0d2c526834914a10d2e57b834b069e2be2582c48f08292bde5278af706aa2c129f1c2d1059e4f8a9f5c16b070d2c2e9f58b1716020d2458553eba7d62c141a88af8a7d70d341ab8af6a62b01dc98a46ab81ae1aaa074c0ed01d200829f4c16508f6010407153e78c921042835c2cf05aa41aa9f2c16b0eb2141a9f1c16b07b61d641c253e18846410a9efc68926fd2e960798020943f16e420a46ab8dd60bb225bc6ab096e286c25a8a1e896f12ec25b8ba48d57127c25284a7144d0e3e3fc86aa84370a7c10d838ea7bb28044fe860913f54f6e21b86890c4d4be636892f8a7b31fe446f48bf919e22fa2f3c85d11ad17462e885e70bd62b925cec43717331bdc37a865280af015c2084b97807e036a251c09f01b5128620e8423085237d224bc49709422e5c251849d17392e5e5cc84ad1749128625984a109522e5a991c03f01be03741679322a7af4f5c9ec85eb0bba2b7a9ecd3d715d217945e053d78bce17b42f08adca7ab01fc4058809224a13849e9d1d908d646f29e8c471278d4f3e2f8843f10b14f3633e844ca37b46f430653cb884a36da9e4c6650c1d4f1e0a28f27278b449c27053c3809e103a9e0c4c1087a21d2986c07726194efe1d5829aa77b03d4075806aa77701ac036822122214ee601892cca76f1dc428f53b582e64ece1358088a3f747ec04053b182a61db29d7cfff117300dc45c4f77806e3dda9d6c4711f0d4eae08883dd03ad4ea63b88a88a74f061c04853a5a37211329d1c11305c2036a9d0c5f704c54e7e10e85cd04854e763c8878b05ea1abc383539b8c924e6611685bea72f134c0975395804247f4113830e8e371c6c38e8438a7270cbc08f5391802a007410b538f8532063c04a538d851609829c5ca1910ae0fea99ac02d0b3a4cd29c4c57508a94e1e02a8092a70b1c4420453838f3a0e4c1e153818c8a1e329bfc5fb0c554df638c878ea3f313048fc537b898e10e242fc02d00f919563468654906b217c41a53798ee22ed29bbc3af0f254dd61998260a28300ec8a05373a3a614cc1d7878ca6e317ec31343a7874e459a9b7d21902590f360a983cca6db131c29a536b886e18a29b4c153099a13fa9b3c051079d4d962b48fd6a6c702643b65361807205bc045535f88fe470a9aec15522cd4d6e0129359827e02029abc4cd026110d621a9355a24a137a9a9c14d0316459a8d2c62f0c521c6c8d248a385ea228a9a8c19101214d3e7c384c125614d363628604a69713f49a4c5ff0bfa4d1e23c84730d954d1608280b8a68719d49a0c5f70b3a183499d8831906222ca99fc7810a714cf63aa84fca677076c0f85339a27a4a8299bc025266b1834999d10100f94cc60c888eca65f00ac03e532d8b121042995c5690a054ca610580dea64f17ec32b5325849e091c8769323813e0c3a990c28504c14c7e8a2851aa63b121428d517d888645f20ccc19901214c6e0048062a6331624365531789a2133c95953158bee18348ec885aa627089c0f3531189a210e2987c5f710b14c362fb8874a61745741fb5307a4720eac93c5305833648e2981c5f7225d4c06098921302594bfe006912ea5fb057404252fb8e62157427352f9862a1bb297bc309053527763b889dca5e7140c27f86e30e361b2a392c72507521e321d3c3a702613dde0248f76a5b7268c20289aea5a7065c91c52cd84de021a962c18103654af622e8480a577048430252b589ae1354959527d832e134c04880950872006c148927d02654ace2d185a90d954ac689284349173013c45c52af809248e4668d2f700d528de114859103cd01ce0398a370092) (q (ReplayFast.packedGroup 6 0x20ce419939eaaf31fdc417933b05423e92abbc285270d55d62fb933b2ae720c4308498b8372262c273557185161902a70d1d91f51526e41792198ffa5382189c31302aa13349b0949b243155be00680bcaadb0a640cd8096aad7536c4459428a90f17c444088b7285e521c32040a5814a04caa43c76f290d55a60ae9567899a1412ab2c15b04f5558e09c81b8a40350a439c9200aac346d4422555f8ee22e3a5cbc0a102ae2e5aaaec4cd025d4c7e2608545263d478626991e0a77f23249df9386aab70a2c31f555987820abaa10d4212869555e09e81b4a50b13349425555827a050c7674f2d809200d48fe4ebb852202541d082c2841b083409b81451e59083675d8ec483fb08340fe488d802e2232aa9c2cf05a6085aaa8c13d02923efaaa7c17f23c205ea0ccc0510331553680290bd24aa40a2aa5c6f50df2064429d554985ca058caa3c3d70715551621b862a9313014c4c4554380aa23240c68988aa831bdc37c941f80aa10527d3c187025d3b46317941f0c593b2e7688149028a3b2a768cfa702863b42a9fc1431ab554f6148818f011d54ee2608d86aa7310fc21d8dfeaa6f043c53b5535887610f46fc40f5852a52ac9c785fb0d1a195c07a82c30d860f8c3c74fdb8a8215647ed4fcd9f9a051476a55338dee1052a98c26d235549560ed9254aa5f04fc83e552d8c4e10dc27e42b384224e441598092a53713042fc929aaa5713047b6552985aa0b4409850d98a9e159486c5527832e0242a92c153030e1dce3b9876caa4302840ab9520aa470284a90c03f05ca038a898c4d7226150d62a79434aa3f10dc316551da74a0202a55c19101294786050813285d31ba417450fbaa321052858d1e1216103d614a85fb29563a9c32b82c10586025407a83af064a43eaa8dc5830a05546637c80f7061d545e3ab937caa2b53bc0f7551382c623bc0e6551185820b0c1928258aa1f1d840b591be91571114455550d821629daa5fc0eb02350c5e8dc946e84370c5c10d5207a33e52fa18cc7af063145f603b917c8da301d49034315862a1b421e1c7ab078550960129424a74700cc9d154ab852a1952a1fc033287d1c5e1c994aa872f0e5c38b421d8b9a08729f2c57727c94e4e07793929deb062c77a437183360eb404b40d986e20362a85c03d07ed1aae19086aaaa1303bc8d34e898df23a22a83c5f904c527164e1899f0f5e2712072c0e5042154162668438aa0713340a98502aa030f0415654f38ec23ac2a22c6650c7d503ea2b8020a76f130428d5237830204ca8d0c543276d41c601f907091b700cc08788daa10f468432950818b1233e283cc4c70ad613fa83bc03f288941c61728f2f11de2e5a834c03d01153ebe0ac923690df1fdc4374f5b89964aca77ec6770c193ac6266815f0a093a2e0a88339031204aa128ce8b00d609440364e8b809a012c83b8eb09be7062c26981510259339613b808699c7338c67294d31be600dc7458049247249e49a881129d17534c6f9803707ee11aca078e8b210241c483c8f5b1dfa3ebc83e8895101a5222830c4c1278d3bf68308efd20e241e47ad9081275a503c745907120f222544068f26a0c3534c6f98037210e043c83090689eb7534c6f991df006e0fdc373940f1d1604d409f81451f5e3bf47ad810f014201c406d8205239541c6a79907125465402834c41d20d15406a698df323ca00dc95754ff8d32114aa7ec32f0e0d53ee33e94f9a8de46e4a4454f782f2458aa7ac27b2295503ea698df30062503c7d794f320e20214843841d20d211440e3905ca81f067ca698df300621d1c843841d20d2503c1fb80d120b953ce2119086a81f00c4027940ea9e3158422654ef905620ea061c0c300414ade79792b6a9db130427154eb91ae1cfa9aed2f7033948660b780a1099a48649ae54e984ea18b2a73c15525814d0e0149342a9cb1b7438254e388661832a70c063001607c2a6fc47309d24b2aa6ec59725cd536e1f884c108822162a6cc4d7012a3cd4a6154d78b2e0fd29a1c23d26854d4e2699352a9ab00dc1fb54d38852421aa68c0390115533e2b3844ea99b117424654cb809248e401b84512993070403554c789824a6a92dc5f124b553163498452a5f3012475348cd86d6445a368c6d1119a4be2a13c541279e222ca1354c3814204aa797c0591e5d53060a281431bd152fe3c888c307460e1aa5ec7150e7d52ee18d86eca973440403f486f901601f21e1c6cd0bd21bb218cc3190d9a0d3438a83c310de1cf2368c6d1059152de37282e88fb31f641948708a96b05aca5154b38db21c12a58c6751cf952be38a82caa95b0eb43c854ab8f3a52a63888774a94f0e14a52c3a5068943f687e81f2a9471d6428147178e2e1dd2a50c31f0dd20814176549f8dbe0c8c385549d86461b7c174549b86f61412a4cc1db03dd465687e81ee81b31bac06c9194a92f1a5c3ab862a9067238441954958ffa018a887c1ef221e018a9dec3a522e146ae3b0862a99a305ac8d54113875601ac03693bd19a2044c110830ea9270ab48998080a9230abc899807ea91f1b748a1548d86e60faaa45c54708991f061dd87350f814c76260931ca91304fc03f54878a7a14daa42c2ab062e0ab2a41c17328d152060a4807ea8ff076c381547d8ebe1b2aa3ac4c728e951ee095809506720a6aa3cc055082151de02a8020a8eb) (ReplayFast.packedGroup 6 0x4724b1f52f98eb23ac263bc639225d21beb49886f25f25a9c62ecd152a8233f420c8d3090df5a4caa096a710de477462e8c7719eb108c67a4c77ad265504b53886f23ba105c62ec6f70df233a468696951a1121be62e96932a825a944378c23083230ca62ec03700925a4c35d86b90d5a0c2c18693b922c616bc0f3940100420324240944b015121beb5280492d2655044378c8d19ea31dc33496a919e2549c62e56a9805a32cea1a8881100a01f2437d6a52d265aa4b528419005a5a4c93c8cb3050a21bab54c41919395a96b4995412d4e5a9467456a7ad261ae435691df29fe16bab52d693083a3432b51c42321592276040880d11395a06a659680983705147938c1b10115a4e02496932d4300dc8fe569fa2c600cc03580d12a155a768518423211d5a6e2118fb6ad33108c7b15697805a0202b4ac5b3090a2692ae4c0772b915a4e02496812a7a00dc128569191521832b47cbb91cca28a2b46c6ff17615a2e20b9689883a3a7ab43c41d1d1952fe03482f7297d21be2fc886f1f49514e2fc945324a95a162ef81eead0717742f5933aad0300dc089567f88d64fdab3ec59d166d59ee5458a4903da299ab3cc6c10ec959962ce9664aceb00bc09c9674acef2bec55581ed165959d616c80b6ace712145d140ef81de124ab38c1db2a0d48ce2b0942ea38f0b640f950fd82860b6487e8080989f48cc8e3408384d6020a626cc4f189a0c3a60dd1252759304e6098c11061d306660d8c19061d59be3b88bacac531ae40f34b37966e2ab42eb8b3a9a6f187c21c4d359a6a34dc1874ec5830e58a2582c6c919a62c1275fcebf02923b12a86c771136d4a9ea8692a6acdb04fc7b5563b84da58eab35c133025a0544901563b8d2e58eab34c7612c0d599e294848eaccb17c432f88b4a8fb1d64b03474f8e9e51f286cc55b21b1598e2ae90b6acc304fc786565f86ae2972b2ec4cd02e9596e193811aac6f058c17283809b2f58dc6cb8d5cacb311d405180dc992f35dc09f8d8498e731cc09f8c96acaf24dc49687a7127954fea9f8d7eacab0de40705653813237cab28c2f7023909161258245061d4216842866d19c5593e18482f7023508ae9ca822b061d01760f7800900ba02da6cbd6370286365ab26c3332a0d592e0b183d703ad592639a91f8ac8f12145d3c5490ee22e9aa01c26d2805591621b8504ac871cd427348658ace2192b20c8ef172d0d9e1b380e2ac7f1d84316563d95a62b643d38ac69da31d847685555aaaa01ca8b3c15722cd58ee1ec82c6ac730b3c169820eac6f04dc09e8d64ac6b1a6c28b5633827e04dc6b55631827a04fc6f4562f847a4ceab16c7090e0e1b7428252b9807e563400e80512571484e1e782c49f5f3ebc94292132acd58ae3eb918c94f31dbc53c87a30f5226caa77d4ef2675564635686b70dea5642b14c1510399589e0a48f6aac4b136421c5623a53605248374b89829a2e22b10c7952c3619cc865561f8e66565ab0ec7312b2d4cce9998612ac37197c33090ccac334494272561797fa2fec187460b8be219843055075828641d277dcefb1e31585637a8658ac27007c00c80e2ac230b3c1688380971302845c4560f8cc217c4b06c733028647eaacbc6612b2d582e0a18080ac130a14a08902c8fdf1bcc37a87eeaa93141ca4787f0a8670994aa451c78be2198c306470f829250ca378c573238d1bbe09f87310e1d18ee37786f10c75581e266815f0a0558160198112972f0b945cb4113809249e40899238aacf0564ab352778ace49daa76c54529d9580e1429138ac03012490b91d0abff056496055a3813e568aafec153099a3e9aafdc1452bf31cc48fd55f78bee3712afac34111c50d76332835ca61f4c3c81655f3878206e2af8c1e3004157be2fb902cabdb55e477455eb845a170aaf4c4cd0265577e21f95deabcf015420895e5a70e08b49df4ac5abae2b12af1c3330e5a0e12af0c191012d577e2f8863eabbb47fc30955db83022322aecc48303024edaaebc015274d5756048801b01b60c740e655d385c6037aae8d2690a7537362fc8dccab9f1be437a8538ab9b1ce430955cb851657262fc81db1ea921d643a88b6ab8f01dc987524f8322493aae2c1872761570e8c28d44ab83151c4d855bf9d12105290bc035022a485aadec39f053556ee1dd8fc8ab73429412e55b78e72262aadac45d19aa036aad9c6652b2926562a2942902822652ad8c139017156be2f8844310b1558e08195629093208c42455ad87461e4295bc03f256d56ae33d855d2b4156a621c95a78e4e0d0aad2c5bb0829568e050819cab430f0439887c484bb3a2407180dd06420972a15c67d2855567e0f18594a53701dc94d559d87725652acdc231042955eeabd9446ab3315046cf532b898e4caaacbc5f10c1d3c6e2b484fc8f0f1ce40a08f1a8e571e1c395559585160ab2ac9c651082956463b587e8ab1f0de410a52f7860a4bdaa13c4c1284d563616782d30429562e0b9827aab1316ccaad5587a4420aaa041c16d0105540634295008feb093c123830e850f0a1c14487f4ab0b055c09840fb8216027c07d558382e213faac0c6750cc64162875c6710d0643aa940c135250155fe797957d874a0a6aaadc5f92ab555ee1568f3383023cca95bc1591f5e02840718193032a4adaabcd1d90bee55e4885481d832e20729cfce890041))))) (q (q (q (ReplayFast.packedGroup 6 0xd444914c5bacda5b7c62d4cef8836333262dc44705a60b4416a8c5b103a5ae4b738cee98b70b4c16a96e7088e316ab6fd66d2dbe5b92b76c48f27f95b96126842517ad5b862128bec98b75ae462d56dfacda5b94b7096de8cab0a542fd8654adc31094b70824d2dda0b4c16a80552dd7010401056e1849a0bcc169830105aa045cb7096eb2dce5bbe12696ed882e2fb2b75c2cf08365ba461f81012282452c48a8c8b04d60b6466656e985a60b54b73c055007a0082b70c24d2dc20934260854f084a4f445e856e5849a0b4416a9285099a48cc099815d03025b8cb72842517a15b9609a854f00560204404882328c15b8e12696e1884a2f32b6fd66d049a10945fa4f7f85a60b547bf56dd82ba48cab6ac2d305aa00cc7bf506b82de41aa40ec4d310395b3602496a0ad93057c919566dacda10945f3566dad42013c20b8cbaaa531b54a5e53c1823e036a962c277011548ce26695289967037419080e289175ae424592c5246632ccb36824d278159b633185f1049a10948f28df70da23794a218d80996748cc962848b2d72093465993c1884a352a659c6630be2093403a8cb31bf250d4440880523ca37dc09f96cd278132ce331843f062e00948f28cb3213148ce962824d246659b4b695233a58a122c2129233110220148f2804100aa18c412694570042028464b807ead5b01049cfc05527fa515c9cf566d884a4b16b5c824d258a4e4e2509090a4134824a074fad8b2e3eb427e52c5891609349c98d4d2cda4b14a218d82a58b59b403a85f10c620934702844500824b14701813f0afa360c2a280550142055c01088f907de232420a818109064c7ab36d5410be20934039966d1c0e197cb5686d11c055ab65f8847b214e131c9328597087218342c588af2d5a22247068563077a1ccc3e2c6ff0f895a562ab940eacdb0934702966d23ca380ab36c13d00ea17c4a14888b112a531c40696cca7274e4cb6752c58082015423d90a702e2097420a83ef25895616050833d2b09503e0a09694a727122c02091e5281e5b249c9853d004a59b404096c59012208cb6e5393808200948f296e32dca01ccb3680811012208c40591d90be218c4b6e8055049a5b5499a96c504ca0b94b6f9392ad8b155c8025393ad8a0f641329393082a0fbcb705393ad8a155c8148107230a27f439693930fe15b96012870f085242e2b71c0252cda020440488230cbe5b54b6ec1072da3576c0d956c980aa17c40509443032e4b048f0802100e604d419981d9220e40a4816865f0da15b162b196c8a81f122c01291e5008217c42be96d1281e59b47b780810cbe4cd4405880323b25b14b6e56e184ca0b9483b9081042d5b16b6896c51e7617c413282e52dbf4b9415956c580ea17c448196c504ca2cbab6ec17b1261503e02a86310142503ab56c4c70ad213f43a996aca6f3531c40152c5a1aa346401083032b46238a245d6b9049a122c9bc92c51ace5b746a54317862e4d6a9bcc48b258a4de4b6f824d1192065c69f56df80aa0934b6e95271ab55b7603d8805110248cab6cd34d08714de612692c509164de4b69c4231aa54de62f8824d00ea48cc440887f100a01ec6b693791ad658cca6396cd800e02029bcc24d24662204402807b0ac220e433185f10c0e35bc99a8d5f00fe04d46cb82651ac24de41ec875900fa0e1c002964ca6f335b431892071aea1a742c19378a69b123c360934ca58b1094245c48b1e2209342148d6889175ae4126848b1a9a37d4962824d1192065c6c152c5849a5ae46fa824d1c0a040c2a588c900f6202441181372589122e2f896b909163a34848865f266a3fe4848865f026e5b34973448bad9e122c0138101026e01ec40588070fee4b54b6996d911c60a1421490b9205a11c405c96db801a4c0ab6cc24d0232065cb6bc17712195b562ab90b8ada7040412681190afa2474b68c54b0aae42da245c48b2d9f10a474f448b80aa0404318813700f6202441196cf098e10e424581b30302238c14784112c37163c2df448bad9e131c21c853d2c36122c9fe561b8a7a015430386310a6e1c84302858f0821122eb6784870916131c080813700f6202441180552a8206040cb8531036202a41d984390be218c4208945719a6163c01085bf25e6010c17b81750e9e13f423c870b0fd63dbc79d961b26695b3e318860700aa4ff4a2b8e890042010cb67848f01ee2322b67c6b30d8a11742d783f4903f06cc9db8879103d5b36810859711895b2e3b6815f00e55b262ab90bead8f42fc2a290c6ad8b4014a639006a5e306049784991801a2642b61c181069206c2b60d12709cd476e8ed807ea27b120c89e56bf8b56453a041c03901055af6135927cad77107c6a656b9882e107c12696b79c0e0ffc25056b5832e025ab59c7f726055ac626981970a695abe3aa952cad5b1c6c3654f5b89923d6a78dc4c71e355aae3968eb0ad5311ac1fa565d880215a427e87ed08e61df43654507acba141ab53c333026548961998181244945a60ed941122d24e82a83c197272d51962b2866d0899203e19996708fe7134c0cb812c8c170604048459f92c65194488459b86660cd60cb91e0851b1cc4305423385b2076c03b802f102e203c41787f70fe607cc0f794112a0e027404d859b0b3e08cc11d828d06695a960a396958e72139a437c6e505dd0936126886ead27) (q (ReplayFast.packedGroup 6 0x334c63e851f055a0aac1d9838304e651e4677451f8a3e30440d28805110231f46168cd32cda316c629946f087e51e467d451f982206944028881181e28443ab966d286a2024411880b23de30b462d829d05e60b44167851f026a30ec1c183b323620ab432d923b24a130ee60881a5100a2204607966d286a202c3fb8c2d1422316c139861926f634946578c9924aa196e692828b195d147e16882cf070a4cac1d98d252b2a32ba0d2c51f1422316c14e807f10be196c09a96c9034a09cc62b4c0f985a3044607966d18b6201444089791876314ca37843f08764e1c67d4c539a3e0a2c6564c3b98b659b45088c0f1822202c61687f7100a2204a1a8c3b0ad23044b368561136130ee6928caf0516495457a8273193130b6608851f181e2844b3682d1059e17ec61687570d12025462981812d92065c32d8809100a208c44094351a36156c09f81b5076630ec1c24c2d98e63044b36851f18b60a7417e82f307da0b441678a110ec20e1409a807f100a2204a1a8c2d1a4e31d62639120985b147c03f88091046303cb368c5b0aca0f046164c73884659b428f865b1012208c6078c5b1a6634742b283c1027e30b2609c44d28de15946904c1198b61a143418d330cba303c5088c112d92304c2fd8c5385fa0c0404a86570f020672609cc1318b530be3c987e698271a0c3388d2e9823316c34186711a5e17ec32d8809104628443ab865d181e59b417e83011822304c2ad8c2f012a195c3c0819d1877049c21c406780ce01940104c2f85a20b3c1c283b3185b3da40da4c1398b61a0c68e4c1198b61a0c28f966d027e347232dc51f142231cc62d451f8162316c60982fd05e60c0405882ff183259b462d851f1876196c61c843f0516519491095008cb702c42238c5b181e0bf4179829d0a3e0fb4b368c3b0782314c2b285fb0d8e0bfc9c38997012a160429585c10cb5147e0588a11182231d417e82f3060202c417f8c19181e59b462d8c2d0ab625e41458c390bf6195c3b78781185e10f4260943710fe21e47b4851e98eb0bf4179830101620bfc60c966d18b61a2461c8c31087e0a2c6298c2d28de220c8f788bb05561764aad4c53942202c4608d6c91821304e3418c30981f2844b3680b118b60bfc17e82f306020a1463a8c530e5a1d8483585652a0221148f792671072220c8728c19185a51bc215842d09c6137c7d28135027611ac60b8c0f2a46304a872cc5b2cda0a148359501108a20145088c530ec231ce14e807f10be04d46398273034941ae5088c530ec21d5c3968c752cda02c461d8d210ab604fca448809100a449444084e3085651ba629c2ff1422316c14e82fd05360a1405882f305a20b3c629868907da0e0c139906b194630ec61e8d32a0d7314c50882d1059e316c14e82fd05e60bfc14d868907da0e0c3118385026a0a14b3680b12a022114402807f1862109c8ef8bcc98a7314c63a8c5b142202c44e68c31053a0bfc1798255182e08e44ac4c5394220b441678c5300fe217c09a838904e631cc9198c5698a731d45088c5b050a0b44167880b23de20bc15682ab07660e0c1398c7d19de01548fe8023050a314c11c91372d422f7a677ccf30472322a63ec3ff083221da63acc5b0d0631d468e82ff18b60a7417e829b0bf61a0c21c84cd18d531d662d86830d0a34ccb368c5b0d0602c46189489101628443ab8c5b0d061974417887700aa47f40118c5399620bfc14e82fd053617ec1798301139a5a843138c9b2c2e165c11b933a90ef0bfc17e82f3060233cc20d96cd2c2d11b62368876987b1a0c9064bdd824e05ea508cc5b01620a748728c5b2cda284414e82fd05e60f9417f96cd17d6259c1e094d3083633349df868912de1a0c66d4a1198b659b414e82fd05e60f941dc8966939b010c13996f0932716ac13c41a985a25bbc0a48c3d18fa4a1462941a585fa0bcc16882cf07020e243ab83ec816302c4a35970100925c040d481a492fb040448741a9816225f4b8081a917ba106c02a8c7492fb00f41798301059e0b540b693c08353458c18082f3022e316c17f829d04a602c40ad8bd7046e041c48741a580aa2f7c20d8c8a816302c4b7c80b117d6109c66d40b199de316cb73829d05fa0bcc1f2803d0d861ad418082cf07725c248a5916312fa5c2c13d876b09f641ac1fe8993022e080c48c894f01622f441208c48834306940d481a114e1069650881a513995c2e16882cf130b25f44c2835113395bce6028237194133be62d96e7053a0bf417983e52de65be45f5970100aa33bab7cd6f9199a106466d56f3ae0e316c1dc970b2e1a5be4b79570d98b60ee4b83829d05fe0bcc1298bdf129e090464d570b98b65c1c14e82ff05fa0bcc180970904a6253c11c82372c2d5c26024970096bf0d5c1a68b5eae0f00f413a96f0adcf5b9c5ee96f918ea1064640570588661392b81c35127415c0601e91fcadff1204a8556fd83b6471e01791c6adf709ac0bc56f980623dfa835c47b20d55bde43f942eadeb11aca6a56f3882e322ab78c2d3059e16ac10b56e7884e3202b36c4231901316eb368c5b2dcd5bbe09a814518fa48cc62956e7849a10945ee4c5bacda093416982d518b65b9402a80210082010c2128bcd17a22f7c09b807b101620242b081030fee208c0d9818111c60a1414a8be324aa3012b72c4252ddd5b7e0838915122e) (ReplayFast.packedGroup 6 0x40cad4c137232601ea955c0370142056423d92ab06cf0d9c75855a182ba458aac9c15d23e5473e3aa91ceab071334890554f829e1d1a968c59728014066a0090690c4a141280bd2b322993ca614a8f28a02b00dc8ef83f70dce40462c585ae9fe70ccc9c64fe98bfe013ca6a8d2508ba103a7cad54f272d39be9a48438862f0c5c7379009084a36dc01b91df082e3ffc79fc04f082242040364e6f9fd23cfc7378317202e4b44930845108a640447ca856d0cba4064a7d8ff329fe4054a4491012c3953ee14594890782212aa78c5672b05435600a805921aa0fe2a3bc62308a551960ad8890a7bf05b48ad4f3f807a0c5c0438f3f2d7a4ec6a938197103a4c66029957d01294b262f886651cb54af60c593b0a4bf1b743854317862e3cfa772c3d90fd90c5ea3b8316993b065c29b4317a2321804a918db7062e3fcca629592911300541fb4317862e3e54444901124be39bc64e81451e7e4d4c7724c9da4be327414e8f3f223217ec13e8928a4bf458c64ecc9d09a63cfa8c4c5972d51404e21b93170c513fde26784d1086e1e0434493df0c52194c3a89318993b0c5c7ca8889202204d47f48c9d202639bc7fb807f2012202c201845523b2406432e868b202a1cc48c25013829e3cfa7fbc88920220c5c7ca829d00f23fdc2ac92c920313fde4b684390bf609f264ec3171f2a04d414e90130a7a15c42b7901920121a142268881100a327403f8e6e993b059c8a584390bf609ea444c3171f2a497c18b8f95098e0a74737888904f210e463a85ef0c06405464e90191dea3cfa64ecff70f2a1ccc33d8973241625bc0159189214e3b92444c3171f2a15ac263829d193a326c0b591bf09fe1d843ac901504fa406433d896f0872191430092f308ba14ca18bc317202231d418b90111112402464e8c9b202a19f495e8881100a5194737950b28df3ed49bd546580f6479477252bda012404ca7843179112402480994651cde0c5ca7d9014862f51bca328e6f111240248098c9d193617ecad090190d0a0c5c6db92bd23bd56862fd87810d121d5c32b86530c4e08b474193fd119254062978438a8df5194737813f111240242ad90131fee0ee43c39489202a202c40488050bf647bc41188810372113407e865d0d0a40643c08657050a0a9c118806100e236da3c3c55b0cfa51bc4409267236a1e1aa32c8892012327464d8fe928ca17ec21c842509a2133c6928db6a8cb40242ad9013202a3d667ac9422a85b09dc9e5c75727bd2226201910508a2114c80c90150a7a159c32e90110e621bbc7378fe9230a22bcaf98823224a222465684e709665682377d489101620248ec91251efa10cc3775013a796404c2229017087a4024a3293e780aa4e1c9f38452a7975194a169501201210fc80b95a9279557ce09d8ee529ce3cfaad4d1b32a45564e2129008aa47477c7c194d4aa035194a36c8c908a214a49fe54659ffe1104809841f1b6e4b4c79f542da85a51947ff542da8da404c21e8445285951b602a946ca9a714b4ac954778bf6446479f546daa4e3cfaa32c43b088650b68049105202d4af698b8438a50b19c421f844ca4a3327464d9680a4771a5428b4d378ace131c69b8502a4431a2c22a51b184ee452a872c3430e5256a2842c025010141ae0ad9468a0c3012404b4591845216442e04fcd80fe202c40491d9224a3c1e783861086cf05c4050836725093da636e92bc8f7b3da43de8b830f4e2ee23dec7a50f7a2e4a7b4c7b90f6e1e7c5c340ed807e0b9410b40eb81d603b40484e638f2e2672693c3092ca103c6078812301924192692d2b323bd3486671867f2109346e04983ab012133be6778fcd1cc533be6778ea9026e3c62677c13b027e38fa65bc5230871231e2d588c6995f1d549ef416182c21d1a656c55d2be5326623280f30151320e36e8706929325644a782a3129131f62d8955a98b70bfc179825b18b531ce0028702982b134c16882d5182931c611e823917cd316e16982cf007609d41074c5782ce50b255ec2d91579314e16982d528ed31360a99232987709540344c2d89020fda60fc2ff05e65bc460c826904b5304660882d305aa5b3401080550d79306616982cf0b56085260bc481280130560c5813280bb002c02e4c11884a00dc05880151821304e16882d5030e05440954c11a74e2f5a607c75704f12846381828b0cb749c415541a58a824182058c2ff05fa0bcc1808c5b053a06940588c832d9a2ffc32d91fd0086010464f8253189a045c11b897c8cb7069405896cd17fe015420f8cf681635b340588c5b053a196c33e81a50d7a01549c3841123fa0a142d8802300fa202c8f788bb0556577c508864912de010c13e4a1180865bca35ecc7d2dc1196e058865b270e024c610804908362f3232dc0b1034a30d417e82f306020bfc60c85f718b619f414e8c1505a20b3c142865b182e09f47d2912d1152210c8c28501055a1cb4a368c1e8cb702c417e82f30d7a0c0416a8f2d00862f349ca841b00aa308228fc85311c906960d28805110230b46088a112cda316c28f865b181e5b24609844d0aca32dc1458d3a982710fc6384c0f8a3e31ca32dcc5b053a0bf417983ed034a2014440880b0fee47bc6168c11142259b416882cf2a0232dc69d843f24aa304c651876104e60e0a28fc1a5101647bc6168c111422316c16882cf0eae))) (q (ReplayFast.packedGroup 6 0x2a62523ca450bd62a2a2eec5dd0bca29224d5ca47151d25162a391f6928301cc0a38ec2927f374c0a48e468a1f250428789450a1624fa287c50d0a1e26aa54dc7a115352a1e5428a870f2e2a2275fc0592b492a565df87ab0f2e2a52724c69b08a92f0e0f082128e831d045e18ebf028a3d4a5e1c7411c9125064db89a30a2a25025e0c6f30dea1f9a5dfca93152e1e7c54d4ae59eae3cc40a08f788ba32b942e885d50bda2b8a523c5d50bda291a572c5d1178617645744a8f949617645474adf8396047a42ac17f2bd205d23a0c74110aa38b23a0c1431d7d172e3a085cb0bca178457247418e8217542ec8ade8e832b6c2f68bbe8b9f173c8798bc10e822efaba8c95b0baa255aba7c7391f995d361ce9202ae87014c048422380a60a3c04740d380a6023a061c0d30185087e111821ea06f00ec0424dd3ae8640dc45c8dd2a7cf4f9caf3464f886e14ec8e9864f075a15b43c6574b8c0610e29d7d3af11295d2639891f8a0734d24a854dd39ba610a481c5743883a40e2b9ac7051ca21b6431352e3a6b604fc971571790724c34145971580224c0a10fc21f00414a26390878a9da305c476850dfa1be43a466e50dfa512437cb8a8de4a1bf01cc02a8ea71be2198c9c3828521be37048a08dad2e86514a944d7171bca4a248a65717ae6a45046e085f70c0e5c5ca62914d2a1637c42cb86e70b5e18342c588a92e8f10e425f9718ae8b577cba1c5b128f15c5e03b8dc0a1bf10fc21d8df11d5637923c2c785075614da343c8c90d0e02427f7c02900c53dee4dc8fef2e2e36ca4dcc9b920a608dc70849b9847208f46ec4083810626e47bd87390e664544126974308a61a6c86f5743810626e47bd87390e6600e48a8808708a61a6c158938721413dee01c92cd22a251cc4dc80831ef61cd44738f8eae83108486d408380724b340418cdd137251cc8a88f530e62239c671573f88fe50028b9c6af22e55cf62c681e6ae772dac1a48b84ae7314a4952562f8d8a1afc26c4f07a4ce46d47835625805258ba5ded619115d2b763f1857e8b27079c36286bf0b2658923a0c5d315bd173e2e7874115ba172457147418bc6175c5de46ed8e821bb22e7c5e90b9e176c56d49b9937245440418039259a1da4473c69b08a52306ad1802088173a24010840b0d0f03e4249440988121a1c46088e6a617016c08f49b9807226e498589c09373020c8a0949d130626e44ae8a19229926e6229869b2e7239444dc57398bca5cde0f68316a61712ec98589228e8b05b43a257358cba114ab7bc27b010d5a0699d94f19062442a8f0d3172491459e30b843891ab134c8f0916711a914e62b781910332025422a85350a7249a2a68c4c7214e11eca78927708721b8438d861b0ec90e9e1d39282a79f02847459070a3530104827d2b307f1378e9e796f69997057c9134cc9a352378c8278cc919965a0282dc7691369313e627942ea09f413c580c42320b522fe14c80968e8b09dca68464ba2ee3a2410397248a731b04267864b0a6d14d629a853909a2192a1adc745162e0d6c57c474586b20d545804741917e1a1a2f3c5e705951aa63a086a90e895cce3288d18ae631e9c5dd55b1820256c2b97c7d30f215cb63d187a715d15cae28491ea97932e448b68bc9171d5ca617b8309023d5c9e2d19182ae4b00dc027806eaddf5bbcb91c2372e2f090418b56ef9bda08e46d64ef7827e04dc77b4f77a3ba3dda5c8c76f172136de3d18db6983f010c60f552986a254a2b10c6792c410d7633e835ca1d719f487555818cfa56027edc55b1fb5550eaa0954286330e3418c517d87e245f21d3c0a1074d5b8609b96ee9833010c60c41a9827a06a2a01d6cd2d014996267926491735b3445c40fb8d2e500a025c04b01f50f0e00a92fc86370c6c1e1528b81ee5b82079c0f3251531e60588c789a1f304468741eb805e07aa838c16320e13d5603b8f54a5e710dc97954958e4210e2944d38728f25be42294def846e009442f90ff100e002ca4a4cdf900e1ff496a928900c533766f7971700e6337c66e9680a107155c7d54def9bde10a48415721830e2322b8fc8d30a715c7602493a6ae3712449c790b0abbf198caef54458be21114a22571987e256bab8bc42321054f4e7d593d3101547d602491f523a131f663e9478a0f7076c11c8a1099af41ec66b842300e55c5620b8072a6cf3a9c2489366ae271b142d74a118cd62842b88c62322995c3e32990871ca95c361e08ce2a79317c49e456f38d0255626f5c6c50d62120266cce5129ca4b8266bd6f31bd6336466b9680ae1301041fb503b8782041c81d56f98c923462b79c42920f55bc6206805721495b9e0e781d3064e0472b70c5292149285e50b84bb173d532691c804929915b260878163039944a60a291291e4d5af60a49696ab1f121433b8ba28c7f197c2d985f1088618fa928d58f0425192e32583ad0f19402668d829a9fff2f248b68bcb97922f2a5c8cb9122da2f247ff4b918f3e1e9c3cc8b9097971ecc5e54bc98f721e8c5e44fff8f3e1e5c5c64bc98f5e2f226dbc7970f422e1264dc54b28c10c4e23d8312862f49446db8c9b20120c5c20f8fff283b4ff402a841108a62324a0e8092ad4313049e8566d8c9a08b4b0d52519936494480453af901a4d6264dc4251b6e105c64d93aeab0b135cac25651a3be013c9969522abe7) (q (ReplayFast.packedGroup 6 0x2aec399843923f613a40a48d1e913717240e086990d36188436182ff05e60b4416782bd0572096487993f307062c2c67046218b9230140e082f305fa0c0417f86991a6a197416982cf0c420ae412c9141157630e402182170b2e4cda310c5c903821a6c69d82fd06020bfc17986991a6a34bc32e82d3059e0b54310823d1942450461c80250086083c1328ce11576583439991fb18a205240d493e91a3d18862e481c10d3634ec17986b50e0e0bf4361878d1a5e1a6431082bb15562ad43d08ab28c4334ec17e86c30f1a0c0417f82f31a6a1ad45658aef0e5a1d943b193b5187200943108265194232d42ce95748c432aac3dd8ab283830bf42e482ff183a0bf42e482ff18322fac44d8ac105e60bfc12d8abf2ea60bf434a81c107da1ad438385c919a60b4416783f90c4618845578ab307062c2c2ea8cda8383226c2e482ff05fa070414d80948383114495186b50d920b3c16a81bf0382316c06d8c2c98b70bfc17e8c1d802a0a6c0494abf957e5632577cacb15de1e743d787b517712b065608c1d186a2fac32e8c5b19ee34ac2108bff24f20a14796920d193d316e2e48cd328f1307656085c905fe0bf414d9279183a2f346698c3128f25d6260ec2fd0b920bfc14d927915762fac32e82f3183a30145f1828b19a6096c4ab8bfb28f218345f688a910f618fa60ec5c90d861b1c3028beb0cba488c401807519a651e460e8c5b2e8e33ca62dc421226e0a2c6534c5987064b9c13e4c1d99f610846974ac18b921b1c36182ff05fa0c0414d86050126025421c8015010a049c60e922d1581307617e85c905fe0a6c04a8093002a021409386c30d921364292845111352fae2e482ff05fa2fac60cc29b24f12fae5f385c919a6330c210947919752b06263819c957f188cb1c48a5a4464404886489b8b92334c608947919ce5b34ad2421d843a161e2c388a51136168255dc5f70be232d255cc02b23f5255616882cf15760d4456046bd85a20b3c55f82d1059e0d341ab8ab88b935b344aa86070d163044baa8d0b1832255435e966112aa1a2c60886bd2d9a1a3462d8cbd2ea6342c34482f30d6a1c1c17f825b00aa024c32485c892ab5b3435a82ff05e6255468797550d261a3c12d87071a7234ac66382410dfe256a4aac6bd12aa450465449558d7a2fac4aa8d0b0162458c0a78c6a92ab2facb6686bd12aa2fc40589163029e2f5a4aac6bd2d9a2fac60e86a705e60bfc12d82d1059e09044a3894b129a109c4aa827100e60d241a8894f0fba25724aac6c70d6a16bc4aa8c90983b32f40589163029e31625f5d6cd0d7a1a3c60e82f305fe096c36386b517d63294a3585af191231c44aac59d12a9329666486c30d6a0bf417982d1059e0f9c3b28cb90e66260cb854beb85e61ad438382ff04b61b0c17e82cf194a51ac1f3876517d609044ad894b129e25741ab87af19c5329636386b52ea616bc4ad85e112a9307635e868f0d8e1ad46618c1d28d6329260ec6c30d6a3072654c6c70d6a32962d7914c983b1d9460e4beb981652f45f54c1d853a0bcc17e83e71a6652f466d4bdf9952108c6584aa5984e108c618498f880e18324abc59705fe0bf417983012c2e16745568bde8d7b197417f82f305a60b3c4ab86bd088e1a4c3458cc71986307465285f7266a3224b6695e904b6009403e880b0086476497282148d7b5b344ab8aa51a1e580c35e8be7198632944c7934318a6010c64446bd852a4e1c35e5751884e10645f6560392ae2a94687865d2bd2342c6138ca9197a00942fb869100fa4cd49058d171016324439991d9008601cc30682650b2e554a552c68d182232f24abc65d05fe0bcc14e89570c0e1a2c6088d0b2d9a096cbaa8aa500aa30662108ce6954b09046088c2718323244b01809292af1974bab97512d9a1b1c35a8957154a16bc0218c53190b32145f6841917e13216210842719cd2a964ab82f305fe0a7412d8aa5155b010cac64aa585e60bfc14e825b2ea609f4556859d1922109c5ef495785e60bfc14e825b05a20b3c5fd8c311a1632c401285f724161cb420d8cf318a6010c020975304fa0c5c6248c85154a0b641d9838319b517264ad89570b922552ba8c2f3053a0bfcb66825b2ea2010cba9827d128d5d46b66975718a60fe4ba885f717c632c42108ca6aea31b1c17f8c530b820bcc14e96cd04b61ad434787070cba165cba88bfb266e30c2ba8cc532d9a5d42bacc42118415d46ba8841d17d95d461209750aeaf0a7417f82f31a565b3412d8bff2eae010c629842119ed5d5e695824105e61ad4687868f0e0e0a7436385af04fa2ab42f08ab2aeab30445f8868b17fd5d4eb9182ff05fa0bcc180961704722f7ab30c623229557a65f8869317cd13b616882d5097e13b463055a5883e2fc24c7ccbb08362f9a4c1c9830692263aa5ec3bb2e1552ee0b39162a3c316a48f051f79bb2351c0a28d62a023185480851edac8a46aa879c04307ed393e3cc8a989c5b08347168e4e9c8b19ec33c90448d771aec2404247806a091a716ce45027638b23efc02b0fbd3d4e1d0839f20c13ace1cf93949787133426480a8848f091c5e14e699ef2394c09f8f3093130c2c4c44e47acc23b3a547cd471cfa08f47344a8b8aaa14fc75947df828a3c9c8f680be8bcf1c542f394bc8f5b1f7c1f545e3956a178c59f45e98bd252ea3cdc7ad0f36) (ReplayFast.packedGroup 6 0x327c28291cf269246ac8fa86a49913108c7a64c67828a319a634c1451912319e0558c711b0a31a463391df006e0fdc0908deb0dce1b2c22e93c31ebe10747bc4ba18b662e82650c77112bd327e7ad951e98e331c46428c89826e4a8c32c4c85884a31ce2148f6e98e305142148f7898d72ee45dd87af170d316e346937e969716e4acf4b1788024b7230dc61b08712c565a58b170f2e2c525a5c7a30f3a2d2a5a7cb4f16321ebc5a64c558ec247b2628d65501b90d9e020847b06cd30fe98b9120987305b4a3440ad89821cc40564c2d8dca0baa60ec15b2765306618182f504b514be2979412811f57140c3801b011d10d6260844508692fae1a2838497cf131ca5a4ba588460c5a5cac5b3062d2d66a31819c956f17c455b4b578be24cd21e3c0371e7d0cee0c3814d1e6e4a64a6140ed9e6e061c0a694d8813f0b94020961301c603b483b80a3013e3be412283c706760e025aac12128012d462148fdc96873f142118fdc88eb028c23a4b3f890e105223ac03f02e20b9423a80e2967b133c21c4b3b88523e6a570cd1b033919665708f2b18aa500c32c4b3783b243fa2ddc4732e4d016602c85bb08212cb63458656960b16cc145945296071b8c22f84808cb7196ca3f4aff89823ea4398854315cf4d544574ae188463cc256dc0e902352b2e2fb8e5a958313dc27884fb21512afe8a596fb22c52aee23c94de956f197c99a46599aee10a4798458f8cb2195c2c785c0956b31cc03e4aaf9a4a11dca6a4aad80820ff493291e095471ce4a06471d8e3a4c0244dd0e70b5611fc23b80ed2392078c316874d0d950b06049805105823aec1224877a8da50723b2c3ad0e324df4743876718ea1d92383c3290e0d1b7e19487e319051b2636a835705911b1e36e94fc8d87049419f43238dbe0c8c17640f981f22e9235ed289233e18aa31cd2050b56439c9a484fb29d1178e23592d08baf452cac591628b93130429f84e289e701dc2fc844310f9115e107824d09e6115c2e2cc111a15115e10781a90d8e1b0c17f82fd05e6115c14a85c51d4e4cc49c380150b8219643c783e31e520b0c97a82588b8b0a54058841d298a4e1c6734457841e06a422b84530162334cb5c8ab689db13b42608d0688af2aec0d4845319090b4e22b82d3184e13ce0d4845285a71ad4364803d09e6020c04283f705a613dc24044f3add25ae467344578d6a1b2405896e322ca457cb7f42d38352115a107d6cd041d0b465c88fff17290af6a6d8802841f330c2148be68383171c55741a9838209340d482bd1a1e307c15e81a91822070468786971a2e0bcc35a870705fa1b0c2e4878d1a16334c168807304da0934556820f05fe0964648823d155e2ad455986390f462a8c15a8aa6857b172466982d328f20af2169c1c103521a646958c11049a108455642d1838206a4608824d155a0b4415e82d30d32108469542d385a607040d4824d183e343a169c347038206a4608824d155a083c2e486c705fe0bcc16885c5057a13cc34c82d31a56096464f823d0b661af45578ae705762552279c1c1035230441268aad0842342a168c3470352070436186b505a20b3c9c382b505622c2c1a582d31a1e1a5c30b84f30ecd0b4e36186b50d321a6c3b242bd835230440e08ce70d3233da15cc56b032249620d4c607041e07042e486c70d860af415893870bc61a6c15c81a91a6633cc61883f100ea0b4c132860519b610e4b0f84bf2b5e22a2169c607057a1ad436385af03820ac49638092857307042e486c70d861ad436491410106458c2d78605280210e4278848083530bf436185c90382178c34d878d057a0ac49c382b90576334c10785f1049a197416782d505a630845f68cff004a175c1328ccd0e66583438791fb187e33ac9f481a88baf181c36386b50b5e322c2ce823d0bae2b6c31c8ae085a7070415e85e305e61ad434d87070572172466986070d8e0b4c10781c1057a0ac49c38607049a172432e86c70d86226c3028597087212fc2108abe8bc7070415e82b1270e21dc68585e319cd21de0e082bd05624e1cb7242bd8b920af40588abb10ee172415e80b115760704126975095770c0402a940516090af615e85c919a6342c2f18ab7a8f2339a2f1c1c1049a10845f842bda2961724669820f0be2181c0e0824d0cba1b1c36186b50bc6165c2d7804328f258e415e8605087212fc55f8ab718622aec6794abf8be22f345f68abb80ea0fc4ad79690956f5d642f882d1059e009430684211166203404081350696584466645e385e61ad40e0869b0e0e1724669824d05fe0b3c1598259156e178c699967d19452ade59d8ab315fe2d0c2e697368bc7070412682ff05e60b3c159825905fa1b0c2e4869b0f1a2adc59f8b03156a178cb9b4ab78382093417f82f3059e0acc12c86b50d361c1c2e48cd3041e17c4303865d0ee21e5c3d08ab712ae172c16882cf062e30c469180292cee47ec40e856f0ace39a255bc2f30d6a1c1c3618b37167a2cb469185670ec5175e17986b50e0e2adc5a88b5716b22d543d185d71a652ab65f8869917fd226e0218aad0572554a107c5c9041e18866088d12841f0704126820e85a716bc2e5420f8b92070434d8d3b05e61ad438382fd0d860c0417f86991a6a34bc669865d0d8e0b4c1678c050c42226c2e585af2282010c61c820f07ee00941328ce10c0a)))) (q (q (ReplayFast.packedGroup 6 0x55ba0d3cf8523bd068e2fe8438834306840d581a70346274a957c4d7259521463738850a53315f44d8529185b255bc8e3527da87610ac9e340bfa11a14fc84740bb8f3a1e8c4e04003817e000c05d4faf9f5e1d84ab3527b826e1584a8e525384fe27e2117c47309fd08a6114822f00411e3e72a94950f1d48a69eb8e830ba147ee0ce8cc2a3db354c0a28d6ea3a3388c11c8dba866f0cdc32c50d5881e43542064ff1ae464154120823d1fe11cf61ab873ca3730f6c3f851af86ea0f928cec13d00fd45fe17c92908e7b1b5418893d90e79294e5298072a2db056c962516b85f60c1c1f250eba1d641241ae90c8a1d743acac09056a2a738846f687391c21448e37986f50fd143f6a358178a1bf0be4184825aa0ef49a407b8536880b10148485027804e56c27ffc02f21f93f6621b93729f373d6c0894f8d9eb64aba21dc16b08753e06136949689e70fc42794639ae0e18e27bfc24d21bd2b7e1938ade9eb753242284bcb8f4e2f2a7abc02b2c1d3d1660e927c9e7f0e8cb97452f88c614ba79ec663290d2e765ce9122802720ac009405d8002017240fc545103d3cc608895d49e571324a8d4ef78cde53ea765c0772b953a1e015960c9d0300acafd4e5f80a64ae25e5c65d1795396609d92288917067c2454c4d8de6564238cca5b2c090f3662683cc8db31b6438c87628d930bdc8a9431186221b2271dc0fd18a138d637582ee9aef08c407e806884131344ba541f983f208240104a6b85f246ba533ca6914ce1eac5354a4d949a597c5284d3b88c2120269cc1432d2d34d635996789a6705440c59396965b17ec5964d2f91a63272691c69524f532ee88c848e960319fc580471f8e3e32ec09e8141027238ea68fc6571d06194a68bc41f21352cd637b86f30ba117ae68b8d1f166a1e7c59845d98bd617645a04d1f8f4a1edc5a64d17968a2d243d08b2e9a2730fc1fc4cffaa16453423585972bba139238fcecb197638bc0a38e5e89731c7c3b544ada2fe12b425c8b20997733fc77b8cbb1d0133fe7658e58993b134c64e4cfb9fb201f21d0c3a1073e025267bc31704d24322675c6a927b20b22670c0f72ccd336ea858deb1f050ed631283b4865713ec1e240e9865603a4033811c999b07fca2441c5838a48ba15bc325056e0f921b7c31d06de0f92431c4c70a05206621e948a829752bc0a5881910c5331ea4a93809987494c04b4c838652320a65ec35319c5195e329822d0cad32ee09d81411c6932e62fb80771016200c3fb971510b116462c88020996b1574b214ca3877204f4a484c89a9de51fa638c35114992d3e2f885f7204d2c5658a8b4e973f202c42f4b578eae0b941399440953b09cc317409f973e360c22980b31ab62e7c6c18041013e1a6434a8d7d1b12363c66c86ff20fe35e412b82391566188c1fc409f8166356c5cf8d83008204d454e91e51b0a05246bf8b571af20fdc235809f08a115be38d8762813f362c02091e51b0a15e42b78d8f013e361c1fc8d7d0b2e2bfa5abcd8b0cba2e7c6c180b31ab647946c28c710e62363c3478d8916ae3632638c0b31ab600b402083f91b1619742cb933291b3429c8b58b0f11b12a760598a9d192d31a60ec959a98cf09ccb494475a14e11d477c4be789961c6c282489b84e6226a04fcbdb17ae0f5c13294332c6e027c38f847f0ec52e7e2118d88953b47946ad475f97622ecc3d78b80816731c463480b30d5736242118d82887715dca5140b398d210ec5f3814300e6319c09b8659026a02cc7ba93e507b61d642bb875f239e132c54e86ab0fd61b74a4f870b070a0bd41a246aba39e132ca8793e507b61d642bb937721ae07441c293eb04e61aaa54ec68915391d7e1ed857718ca31843af81d7022a474254ec5772a92075a3afc3db0eb215dc35087f10fda5524a4f81d1070a0ebc8ce40b398d210ec5f38f49028601cc6328c6118ce04dc32c802b026a02cc263856b2a1e3dc403e880b23b246fc27f872d0ebe11cc9e494711ee502ce634843b1ede31a421d8f6d0a921e545f38f49028601cc63386810dfe00dc6538a9d0ec21a9c5d88b4509ea0dec5cf80b316d92a766338795087631a409a8be7006e329c37f8f490d0231946308c89153a10747ae8cb129aa2aec2814a9d9eda1e547b986a52b5a2a72644cc67087631a409a814300e62f9c37f8f490d0202ac644841d1eb932263ca8037194e013c658806d23be1e54a50838b070a080c461916d2ca244843524be798d210ec09b865918ca31845f38f5d190f10747b74be784922f9a636c4f529a910ee126843a97cf321cb28498fa74a217a21dcc8918da319c63481370cb200ac0a18135131e15dc6519699087610647ab443b8876319c09b86590aee00ac5f384191f123e042a38ca4994732c42818759194532c6a6a847308f2477c0278037099655047bf932d0d95263e353898e995310f42a68ca4931f00dc6538cb10cfa01f4654880b085a47644c74cb19f123e3c3418a6e995319f403e8ca5101647648ef85970c261cb48df84230a8e3e02653ce5129ca0ff2652c07d23724f32636c14318da328e2118f5698db04d409b865918d2319c0158c892a1e3044651827300fa202c402882f1102477c2cb85a30b52329421e842318da10042a391cf089a1a147c64ca59f023cf47a282392675328e651842318d9328e01b87611822) (q (ReplayFast.packedGroup 6 0x9341bdc4172d750b4e1699105224217ec20b91b120fe0dec2ed914b221e2b149c791711ede095c0398a4b160616a431282ef0b81443e2ed912106f6105c039937f062e4124703902d1e223f0c11b8029008e076c16c8101221d4dfe890837b04ae105c2fd8a4b26fe2c0e5819400a6ff0ffc8a585fb082e01cc2d486251a3e0bbc46985c18b822572525d2211bae08e46d84a45a802189c371894b8e361d9a2edd711229517064a5835112990dee0249279247200c48b18297024e05e48ee818d06c7164c010846701510b4e2fd82d30d164484a88967b223609e42fd868b2cf6189c88d8b9928064484a8882570eba1d5c1ba8363062e39f46a98eb9046e25644a787050f72256a1b1c5fb0d1659ec31387570eba2e64a0191212a22095c1ff837b06c6124438285cf0b8237acb1795d707f90dee34585fb1732500c89095112cf6189c3ae875722360dec1bf85db06ea095ca8d84211a9e04ec6a045db84ae4dfc7c98a451492176c3828a4aa6ff351c6a1937f1ab1546e719951b1c5e390c34083c1159159ee2fd868b1732500c890841d1ca64ad420f8bccaa2316ac8738b039606189a066c27901994dfe340967a85a7105c74f82d3082e00dc1fc85fb0872309c61592b51c990b4e2108d4c8583105c1ff82c105a54886b919049047a3fb27c9d723151d0b4e169914b049a0a5407a8ea10d261244a8840f58caa03d437b8f92858342248a582951d4230d461b8693058103360669238a10f0c0c7419086819b1a2c88d85fb2442347c066937eadcb4cbc6b056e39aca05246b5426581420a7422b804304ca0b9483a95f10b4e4e42b4dc5ab15395a666e081491b8d5a4e04f90750b4e453ab48c22b19855a162be8930acff10647a6567d81ae08521a9c0a12be241d20a5c80500fa001441c91b5230a4e841a9814aacf34b5416b8002acef201441c8ab4accf05ac1e481d0a0eb56149af95209df73bec0a29074acbf0124804d00901254a360878b96953b1d8454e447d88fa4a3299cc47b08024ce421c565d80864ccab2ac7950b0511d623d8be708e94b1626392c50ad21d6437c90a8a27b11ac89e564384e658faa2dd4cd28b558e69af83f6ac2f17ec3448652847f08fc1df82aea9b31a24a6c433d82a20cf4097561588e6439ab09c4c71cdd4fe600b93f8a62317fc988559f8bfa567aab8c5f92ae15846231848ca57b543c0a992bcac1f09346dd51238ec21a5c1ec8f8118aa448c9a4534b8eaa15dcaa28bc1269618aab06c5772cd158162b883d0ac0715ec4d85301802e4c02afdd4db10065222af4c24d1b6957761268db2abab157c71555d388f64f92ae5c2d90286000aad8c485134d56be3758480ab4b0104689545d84620a94a2e806eab371ecc0dc559186664e82ac5c1492c9156062cb967eaaeb057426696690a06187c8f49300a57b4af42b5818b272e03ccb8f52e9898215049749436aae71674b7e47cb8bee1f2aab7c4c7243651baab3c17322c5546e120951aa8570904a1555538bde396aaa4c16728d1547e2ad93548dd31ba4a00551b8472357aa8cd4bb29e953f60188ce502f202126bbd163026a35da902c15524094c8eae99322a9f71ce46714d77910a209c44191ef1aed178e2f1940ea1fb458c96990fca9d309f459754df8b2e5bf2a6cc5fb21ed0f0e1e18ea6a993158462745d7849a175aa61c3b92ac552f6a0e8cc9077a374aa5ac031260a4544024927905364b3c17b822715b601a29aed23924f24c1c9ae54a385ee08aa15bcf53056d528604c8e58a92f107c6aa54918bee521a6bbc031009249e491c828503020aac6bb81b2a52300bc94851c7801a471aa45c5612845521e39c803d2a160fe42358597085e503a1d3c0a1074d4a4609c92908a6f14dca8c8532a3875004b9f91c2a8c70a2c98152d184de4b42a29c41f1aa5513e16c8002996b050465a5433884a353aa0ec3b92e19504e0188049277649e29f7c7570bf65cf4313511d9732447421c53eba8fe371a3a6c68d0e994fa613490e70b5611cc9a4862d0e9621d29ecd1b523091d36136874d26fd4f2695990f6999f17dca088ccf0f950a268da930d2216461425f85970e5a0ff455d90a8829720e48da9185261a4c0c9d084dd0512052a9e3cfdb1fa54ece13c86288f9719d43e55381ad0a5bf2994c5f726514dbe0ae80a726dd4dcea6d88a8a6cb37ac1fe536185160014981532580924c949534c3ba8964c1c0248031247212448ac8c75033a0be40758c3a86871ca41a15355882e5a6a9a1c2d913014cde45b955aa6672c3c1fc83f70b4e2c5a994d5732df94bd644792d500054b7637b9614a5a3513c753522b84d64fba29dd22b0a7511a6264847308d14b162639364a5734d8423d816f2652429a7ccc5ab0c5d3e4e8458c5b052a19548908c3f0e363a0c959830905ee0c0c26a91fa84bf052412f4f858c225c0c0f94ed3832e196232dc28b046e196a43ac2130422078c37586ca8eff0284b75441b829a530a1efc44107e201dc2fc828b10ea22aa112c2251d05094629e8c110d2e1d542d185a91782100427e847325660f7c9a495310a0604d41f9847b0b5615842cb807f101620bc2a38cd704a23e647c996fd1da509465e083e30fe21fb4385877f05f20944852841b0efb108c70c441b884e106c9fe90a287bf2f04b2e83df0efa1c2c3f341aba5aa) (ReplayFast.packedGroup 6 0x10a46a65413ad9e35329f7c52f08714f2e84493c1a64e36ba61ed089084a022c61e9381894237ea61ecc3d26ff3044aa091212366132c2648401256611e41fa4c3d987a2e92993c427062d30f68448c3d264b1094991c4231c214c5e3ab87eca54f039c3134c3da54e447461e84250846422428493fd28f228dc2058c1b25d701046b74c3da54e44748448c3d084a4e1c14285531c3255046088dcb10be202c3fb8fa508664f44ad28d6e987b4a9c88e9089084e3aac2a99387050a30f46df92df805a01f44058805105e1fdc4408fa5085a5a0c22652a7884a4224b6952218e6a4ba28fdc6ff2e6a15ec5d8511da11244728cdcdd5084e410a88ec08b221f12842128dfaa1fb00ac76f4ae195c20242844c0490126093401b93baa1073a7c37f8ea4a0bb00cc8e64fff946e10527fbd63b14321fa27fac2f923353f8e07391de9f8b04e464d4fa3a8ba0a9a7c9c3b92aad3e3e18b84231ff13afe21190248daf1b5c26c84631d7d2c063418b009eb709e43174f29a2ee5c9412a82f9091d3c962a084c125d650da0d2d041034a3bba77dc42321453a4682e8eaf00b24442251c423213504262118e92807f00fc17281630212128a2e0c5c11aa53a0e2fd8ff7087111be0ed82d9005e4e02236c46f08d9397e8148c1b2055395617786eb0b524fda0d5c2d91a723ffc0d588068b9317247014d25805a00ac7704a6589262992687c2ef0dd61d6c28242d585aa0b3c18082f3278130ee3bc8c3a9497105c5254c6f8b56590a61fc0b31d8530de015960a986b02cc53d408b882e30d404591210996132420e8d0d1a16349261ac417083e5ada5cecc4518861b2a598c1870835292e20f8dc4929b082488e408b8116105c4a6495da6b2196238cc4170cab2cc48244467883a412207ac41d2181022e38c85fb0c0e105c1ff808b08ae119c824868d211203d48908655062e09b425f914f0c4e00b477d872d0102202489296a909c9119e233868d0c0e022c20b8a4b00e6052438c84570bf60ffc89084bf00fe202489286550c4e1cb4272846b07fa005475346558d1a0a5499385fb1732448432a8c3f01ce421c1128e831caa0c2417b8f2923f5119e20b8a4b0e3225747788b3100821c6420b9121097e32fc303808b00e6052422b807907fe01fc404912508ce0ff4235894b118209e4b008f9c929717ec83686290c5a1a244a54467997e115c2338c3f0d12411cb248cc892bb1c6420b8a4b16621c6420b9121097e181c04580790bf60ffc9e8895d19921a24233907f2765292e38c845707fe292c13680f496f70104b1c4a4b8e32115c303808b082e0ffc65f9121097e292c778804111363fb4016807d0842200c6eb887916f62e741fe846b11823e748ee9239208e060422084850a7e4eda5cec62308cd2dee2fd93cb20da332438286ff12e1292e38c841714962cc62108dd694971c6420b9121097e181c04585fb07fe4f444ae8cc90d121d5c233862692bb15742a18f9d23ba411a4a6c41d21711c6614e8607082e0ffc04580790e32107483f831710be2024892894d12ab107c703494da24212fc85c85fb08ce4fdc314862708d609e4396875709be15548664467ad9a012401b91210b4625345ce8466929b17ec89096cd1732347c3919317256a136238cc607011601e42fd841703521a2420e90b91a1a433420f85550872381c8ef84bf0e3200dc1fb80e708d639a47d54719882e1c62460c13f21051c66b8e8f6e809b0c2417b804d01524e5236bc4d90b26119e23380208b833e4c11c8d428583028c05084d881cf4ad421c408b882e022c07382c1049a170404186d685830b0438c803922be021c042849127be51cc4608d8b2e824b7ca46876912ba3e3a460d3df0072021c13d9473260e3cb463793248e333ad44608c37186a1c62160c4171d42105c8648d111a1e0b04169d14b24f24c1c9ef8297264a09ea073c08b01ce531416945c1849a525a169c24d05a5039e04580e70b8225344aa94bb28d6095c20e831720ae388478f823714952b3611e8ff494970464082890e92ab452c8b18955158a107c6c5495592aa107c710495592aa10847094955a5be52343b4895d12aa3f8a4aeccdd1f462dea4aac95519ba52f44ce8735023238a4080891892ab337476b8f25297a2dea4a6c0311eb6504c3a3944d009248e4a358179024643b495f45c181ce3ad42e088c1884235522e0cc372805039e20b8ea12192039c16042d3882e1b5a160c4211c11039e20b904b21763c4c6878d1107fe452c91c9163030204d4160827b01ce58047e290fd0206430c242881e8583056c7b8408b85a6022c12694ff058209bc1bd408ba20a022a066d6ef1ba5022e06687452242457c83f85fb082e0ffc039941304ae29148a788c10d121e0c68f88d3011618942e086250e8a0ffc2fd8d1f11a6105c039895d129e0d344a645c186de1702045c7810e4600e4045815509b211dca8548c180e617ec1f580c7154e188c3129087159a255446040c7818e01ca522d2211496381a460d1210bf62e645228d1f187e3952066d07f2d160ffc0668525883a514a066d1210bf61a2c5cc80332472012422a80cd0922346c8fe8525254e2cc469193ef11812cc62bf878f2e3a194cb178e9096071bfc59840c7a97a56ec7ce40c383c600fc72f95f1042a030c06380cb26450b4e16992d129fe))) (q (ReplayFast.packedGroup 6 0x26644c6834d13791e8e3cb8bb48db7024468d86da849f00d4127832100d116562ca87a30f721e9c4e1439d873a01ca3d1c9bb0f4626fa3d7c9bd13761ebc4cc4953a2fe596a2eec5dd148d0d265838afb06922c32150cc9900410a7e1508a7514920a7c53142a192a60a8c1508a4092a728fc1528a608ebf1d7c4a98bb70f722e124a9c7b30f621eac5c1494f8f321ec45c340bb938a02ec731899a92970ebc3c7479b950e1e6c54d8a968e57134439546d7899e1b5a45fc195117d1d366358db7176e1e745c146e18df254ca36bc6d719c51b6e0d493870922192487d46d794f22712045d07f01151a364fe8b4509522c9a32bc6572e762dda32bc65706ae0d445b9465796ba0d345b045959332266c3cf899e81c34fec070452d88ba1052290cb5f16de0d245bc44cf930a260c1a6835712f50e261c48072873b0e7474d81471c710e760a481431e190e26b138e4c86c729746388a4e868b1ef48b78bb10f462e02168ca850f3e2a22160cb9105a22f245e587ab17250a9e86c93c681170b040459393054e0d8c89084cb0bf65414267874504ee05cc3b0963f07120d141c482f5073a461c1c5438987120e1c18e9186899f0a9c01e82c100e642241b184cf148a095c89084c9099617eca82954122ca314c8f292b306865364a0080c707d62b0423c82ef22f5133e14e8457099d0d8e153836300aa5c042968656881b2d541d8940086c71b6c206868d00aa0a9cb8082c12112291412b8363280a14840bc8a530dc10d8e02a82a72e0200f41b185948d1b01541539701007a0b048448a4504ae457c2ca8521018e0fac4a7459580aa448416086d70afa1c8c38d85950d191b8606383eb14811b6e153912109aa135c02a95412e02405a346c0c707d647ac563440d854e0a7422b826f2116316c370868d224217ec36d874d081a253236dc2a7053a115c1378c5b0e36448436d951b054e0a7422b826f211617ec346892b97324ad489042c1a23a4dfc16044cfa24231d42fd868d04de316c5cc8caf225616e4b8742c1a112022c16093c105820c5c153892b285a304484492d11602133c2968db30e8a357c62b8d91027636d42388f249257022c160892b279524ce394920292570b04495921d2112133c6bc492ba1120b042678dad05820c5c8448c11054e4b446d586831b6636d45f09121286e2204933803d06c636440a0907d1af211ac95a940086c72b141b144cfa64e0b0660882a72112022c2fd892b041210e426782c112662fbc80b493392660b0660882c1125614b615385fb0872133c10482770e8a00f483695412566305a206c5b90ca614b4206492b854e0b04844808b129624ac01e916d1b01252e4958933854e0b04045803d22da109c7b1492b854e0b0432bc055007a45b489087450cad1d36890942d04ee17ec346874d18b62e64b87875d0b72545c36542c185824472493c4231bf51b6e2fd843904121a341378b990db51a26213902485830a9c1609541182224aa290c6890a411e0e2118dec8633108c6ee42c1854e015418c95112242304484482c104ae00f436b86af0e461c6c1b1857d128a1e0c2ca8f7b019a0fac382892718d61cd46db8bb6924f389411c8cc886c7550402a912122be5c6c24882f906c51e0e2be89450b2a0fac4938ac7297a369a2cac5fb0d121e0c96c42c1854e550402a95112242304484485fb09aa095c01e859501ce1a244a595990582254a495c03d1a251b6e74186da924f2b64563465780b2249a18cc2a7007a3044aa08d13054e00f402a89ad22421b5c18c86572cc22d5232bc2a7224226b402a803d0dae1c8c2fd8657124f164c1b180f927f90c661539121135a015401e86d70e521c6c39190892a22095c303915f0afa2514495865d0d120fac66c8933124e2b0c56b8ad5158e52f418c493395ca08f45618aef197a2b5a495c03d2242015436b87230bf6195c329859308164ff2493d7231ef63fc4066922119911d46495893303da249a36dc62923325512290d1210bf61e04b0b85b9129a1d4431386db0fce14849fe49538c4650048f5857b09021bac4a949ad854e30442fd954101ce4532160c03d09aa135c26991c30582287c66a8ff5197516562fd8b992242135401e80e707fa189c371848102aa16524a9c97f12a607b44d64595973244c42dc859500320212accc1271191560e2ad9598aa230a9c8908c110bf61a345cc826f2a8a1c6c31486e10ece3a0ca88951b89b2545e22f950aaa2317ec5cc8c1101cd30f62148316854f0a9c18b9089187a0a9c2148db0a72742249c942a7987a422404582a72725525e3ca857a98e7479471c42a7a11230f4153958318e55176abb82aaa7674ecc8244c7398e6360a9d9c4291bad0a9e8448c3d054e504a56ccad70f3a2b62153d089187a0a9c6c19089187a3aac5228257054e375c7038bf1270e0a14a2e9089187a4ecc701545da8ba525a153c429054d525e2fd954101ce4484313875d0eae44c4b9a85b90b9d4ece8908c3d00e605249d9545d8cba48329d9d45d11910a9e61e9223101620248f791251ede3aac61e90492172342c890954100aa422412b8a450bf6487407390c12766525c89d8285053244e4153865d0766189c3ab95172e5615ecb1e90cca92f3f0c464813f28bb049c49353b3987a487486085fb00e6562c86686892765514e1428092a89b) (q (ReplayFast.packedGroup 6 0x522440591d9027e07a433b902b230a155c5418b2f0aae0d1c1b9836906f22e045ba8b69076e0c44427885d295d1e8ea5d8e9d0b3a08e433b86bd805a1af23cfd0c32182401c2ce9047047219dc3cf8e0500521af23cfd0c12ca21c1e20e908e8d7b5a04815467f84d23e622acc29d08ae09a4587879e868b1e5404583450aca15641bbc77106ed15662ac83450492152404590cb209a1e542b2867f0ec201cc1dd8b810fb25a322acc08b0f2a0d142b282490e0e1dc4222894f0a861e542ac808b0aca1e8c35e8b488f471e5404587a300e60eec58490288f4709cc5bb470781161e541a2856504922c1c383808b160e432c3ca8b2f0c3e47ea383c08b0f2a1594336434581161e541a2919f0a921c1a3cfc5ab2c2a4692383c9830fb225921a2d0e901161e7c3b8834506ef15244a74345868a1e7c14e845704921e5404586671a1a0dda1a2c79f0ee21e54045834523d6253a1a2c79f0ee2092404586070cce42e474f84c10a860d141368cf70f4601ca1a2c7950d7a18bc1a28bbb0b521eac3838bb88f3f1e7c2a489b08f3f022c1248d15053a115c3ca879f06ef1e9ca7285490ebe56b41bb47a7a83254b23cfc24901163a8c85e8b0709821e7c136826900e640343d1c02d14811e7e3ca808b0d7a18bc1a285a90e0e17aa2a6d003131e3a5a168c3c723bd092604587950f3e467c16882490ee226fa124c54d0f3e092463694968493153404587950f3e0b4412494970eb613d438290e714de095c82c8a9712b115362a682d113611e7e04582d10f2a2e0c39189ac8cff1e545d9894f0f4e1e5c4838bb08cdb1e545d9894f0f4e1e5c6f38bb085a309243ca808b0ac9092612482d10a9a1e542c189b085a30924168854d0f2a022c336867f1a423f7c1de96550f3e467c4b2879515de463488a87d9062e58f45b081ed16fa1894586479f8a9a1e543cf95ad0f451e7e33f866d0a9a1e541a2885921ba241c3cf8bbb0f562ee23cfc7990f3e2eda483cc830e0e16a4a9648598a9a0d1421e879509821cd40a084e3120a2eec483888b0f3e21645db85ef0e0e1ebe2d48626849309243b887ae85d316ac1744b838f2a2c06a728e5107e92616b0d8414929f1e545da95ad233e1e8a3d7c66d0f2a022c3d7919f137d1ebe045866d0f2a253c4df95ad0f5d253e9ce89be8f4f1e543d34249884609223d3c9850f474e743af475d8af617aa1bbc9b70f3226d21a2c94f2e622e12124c4171822022c69890ad0492109471142d1868a0b443ca808b04da1af42a683770b061e8a1bbc34505a21e542c0854d04da2cba1a2c08b16022e4a168c795011619b433f8b9905a234c45c18f8a85a319fc336808b05a230747c542d197321e542c0808b04da1af42a687a717321e542c0808b04da1af41a2867f0cda3f7c3ca8eb721ba04fc60d8f2119b2055c168434597321e542c0808b0f2a09b435e8417068a19fc3368c110f2a39a46f38d31215a0b4421283771c463fa431543458f2a09b435e854d068a253c5c2875d0e092e66336808b033e2c04045867f1fbe2e4e3ca854d0af61e54045826d0d7a0f5c4c14b8f851659dc9394b83853a115c1368b828f4709b43b095450f2a13f43d18c8313092e1e0ae84cd23d21db40ca928297071d84a79815f235618bc79586e723911c8e944878b0e4610e25bcc5832cd12d6e90b83e696130a741458b09295a2e3c3648b5a96ef40a48028aed85162bb25adc29d051656f45ad43df8cde0f7a5b9d677116d2d7ea958f6a96bb39c4a3f8e6a96a71e44a56818f20c12c763ca960287cf3d4c1f34b0996b656b45a94aed8bf22bb4a3f4b018f2a1d84a98816b04da0f5caa39289231a0b02576c8bd0c81290639a8a408f7b00b4a8e47bb8baa2d12342cac92e5a2bb22b2c68516022c7482444ad895a15921a7ca5915fa0d3c58447a989ea439a3d0c7bd068a1e843dd87a9178d1e861a287bd171e1e845c54b1d8cde432a3dbcd2722c11e960a8812e85a30b443db87a515312c1e85e854321892c168f5857b0689263627e81c90a0926064c689bd06a22602580c6670d024132342c685160219b482c4afb926610e2577d4e521cd2b964cc835713012596572896513761e844df4ae5936e26cc3cf89b095b35504afa4ad780b6128256ad4c12dc52b0e3359588939b0934b2f45d7939a175a54dc4c926dd2a5eb9191d0952b06447694495802e125251fce51147d253e3d9894e939b4ee461d489b939a226a428c6f910a1262617f898895133cb4b00472b8c061caa2d2c5a52b3d2a1e21f8f3c802700bc0094a858daa33aa53cc66b160929d6aa092b694c7022c89f4a618bee33ea4c4c3091311297637d8a948a73501429c4a4f98363bfa523ce4b01663b02520c149281927169fc80cb2b5d27069aa8fb093370644ae848378092024468d803505f20c340758fcf03ea20da0d2d03d1cee069481f497592e225cc3cb8974892b119407c84948db7015436d4565963a27e2153c2a70aca2714b318fc08f472ec43d18bb28f5f1ebc4cd87b30f7227024cdc99b0f56267251fd18d22920842153c2a72d8e3f224e2c5510a863efa2b2c5651fb615347e54559938a150c2ac9046938b41442a690449387527c3f449ad937626fc3cb89bc930b2ed45d9879d1701260e4cb87a793621e9c4db49658f6e1e944e1496392e6258c1a8896492f7) (ReplayFast.packedGroup 6 0x3abc15e83c6875f01248a5803d229a5a7c95f806b23c6080c1849110838b3d4c0e2436f816a00f40d3950b299a458c8a58b4b134e13ec27b817325fa26c4039850d0a16250c4df90f9075e26041b7897a976b10744e04b77894a28c205ac1a7016a2ed45bb8e9f1a9a19dc120895921be39746a691d5020e247a5bbcc3b16ee2d2c23d8119123e2e646cd81051d9d30ee33b8fc31c0e0094911880b100e20243fb87fd1046015404988c9050a060481693032822002c0ec831700863dbc8e68f11026e040403182a503612d2e5a59298976b02d40d38be1176a3a7c72e8e9b0cee15142be8b9b29a92ed605a8be1034e2ed433b8fc32172305eb7a8bc897c3535423991df0dce32c4b669541259610425dac0b5034e53542be8b4b1737013c59793fd082245dc22e8e8900b25c948768f289697152c29f8fbe857b080c74840b5816a0af433b895592aa424215ec1a7016a0af45cd847b08e604642468b4a973702d45bbc96f16ee25648798a4496ef095c73091d6857b0af474f8d4d08423a3215ec4a121220fc403a8441057a10846cd8e032bee2ed215ec0751f8642e4a4484c1261e200a05ac1a7016a535415e8b07ad0e3a7a15ec47308f20af433b835d1a16343453ed2a12a0a3dba15ed4cd08f611ac15e841d13823bfc2a5932f005604dc081880710124b5441180b91936530c7ae809903025b2a15ecfc321223c442a58485026e2e8c27b8a7c816b069c15e80b4862742e420e908c857b15f4a6682bd0a7e0c4c74f958f1d190c4ea6682bd0a7e1304235857d062619dc5d18bc9090a2702189c8c11f850af685c867716ed02d62be8037034e02d4189853f160e0af474f8e8d0cee12145cd8ba301de12342498a250d660be4259870b176112668768a76857b01d415e8b2f173609fc172943f092612645d14b07834e0c4c29f857d160e3a7c33b94e8960f069c03a83130a7e15f413e8b2f057b19dc7e19091205a0af4a444313809215f485c8fbf0cee2c1c2a58b2f01de124c7448c51287e07e414140b58afa305c29f8c5b062613045f08b7516d219dc05a93f696d3306c78840b58b2e17dc59789030c1a4c5410588b308822da44068eff016a01f2189cc3b0625316e74f8e390cee11c45cd4c3b80ea349403e880329b617dc5f084711dd1305e2be90b91f7e3c3433b8b070a96040c0778a2497c301d45e489c11d9e3e5c99782bd8bee0af24cacc3900e60ee44ca4bcb898214fc39c84de939704e44e54bc9898223025ddc6650be223cca634bb78e5a540a5dacd4d2bf637d25ccc107020635a25c9c41f13812e1615389b0970704046f74b778afa2c1a0d5c14303552dd672f8ee886270c4c8464b4b923e129c4d34b39890a287650e84bb17511a3613e868c961b53341fb4b09890a09f45934495892a269a583cfbf211a152cb394495894a26ea00fc01f09290c4e5278e8c834f0c4c0d3842320a9253e13e8ab0834f069c2118312834f0c4c0d3894e95a74a845a541a78626069c20b842315a52bc651b840a95a73ddc8514a6fa29a542ca3c8a418b123e0a2d7d54100aa00f4058914d2a164ff4a3c932d0dce3a24205845d091e16bc10383ef05f24ccc385857d128a2ec42f68ad2834f0c4c0d3842321c1069e18981a71307108c4a7c4251c31069e18981a7120e104601b939e834f241c2118037009e103c208840b1d121b8433e80b11faa15840d38317266615f459790ed03f65c948bb93f6834f013c20885b9006e07a40d34907882e3bea42bc12110a121368e396748f4715f44a289b08d7b040448f45dd84fa25ba2ebc40722150c4e2ee90c32182175c86286bd007a559c91690470cee411c66b8fc12056567442288471eda20e43fe831328961c0c7878e05000a002c120928e8e0f1d64587804307b610ec9f285770996132420087f11df2078ca4f885704291af68238e9d205643048628ab7200e010c33b828b2cee44dc45b8e050c7e423c9fe90f528ae102a2ebc5dd0d7a559c38390472182401c11c90c30cee175c12b827b15611c1e01e87068f3f48e48a59307289620dc0ce46bda186411c74e85dd218219dc3cf90070472167435e479f80861c1e6848d07266517763cf90b7218643042ee870719ae411c96488b3109a19dc8158f6d158a56747e04707a186411c860946b200e167492d88a9225a51fc81545dda18617c485b9047218219dc74e8ab7200e17743688cd68bbb411c74e90c10cee17743838e05226e0a2c8154707a1823ddc38345dda08e3a7485b8fc12912202c8ec925b0b2e1fdc8f7813f2056010c33b828b28c60aac0ec823124a217723cfc79f218a42dc82390c3218219dc3d18859200e45d42ce8b39229a0a0a42cc0430e361eae3b583c515e10ed68a5871b076a0f14a0047a38e5a411c86086770f46401c2ce8613115222b4896882b2182401c2ce87ab1c0a589481547aba05617dc7d2828524f11e8e3969047218234243d195491d3a1eac5448e048f5719dc012920b0bee40aa3d1d047218219dc7e0946b1d3a522440591d9230a40aa3cfd0c521821e7c86190b719ae1ce4823867713791e7e861904721821e7c3d590070f4615f23d5c79f2186411c860867710b215f23cfd0c3216e411c86086770f3e1eac42cd5491d3a21647028421226e55dc84748599a122a223d5d0c128d6430c8238e9d1f82)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x240c853859728463512481cd41023234f4081891e91b3004c0fc867d034e23642c195c091b3004c0fc867d0f4625bc0d384250a8e26c421e8547279a2204402807f026a329401580b1013e23648f28d732cee358246cc4cd04fe1d641b3850517a62aea3dbd1e50a17108c6b741f9802607e421284231c4907e600981a703f2142c3db47efa7fa576447147b78cfa095c1e3894e8a1710f4212850b0a8e15dc33e898f194a2cbc01582832ba6357a285c67d087a151c4c793cd194a36cc440800709824c346d441f9802607e428545c1a54a1a1a285c417221d07e6009867d034e07e42bb850b0a8e09fc59741f9802619f40d3843d03f214f49e687b70b82353c7548241110647bca2e45c18a7a1edc21e867d0a7a4f3444084c10b8223cc98647b7887a4f344408805265e01fc0cf867d00fa001c0a592231b8e10f49e68881100a4cbc03f819f0cfa01f4003814b2446520404f8dc117ca2f8c9e796e483f3010c00981a70cfa10f40fc94330a821304a1b890311024c342e0ce75084e35120fcc67d087a4c942a084c1286e240c6528b2f11020094402930d00aa4ff403f8e89026a07e44aa96e4878f5c8c2e0425fa876359a009c013078e432445c825e8e0f11749e1468dae661fa22e4d2f1119110162bb816b07b608a49f2948f03ad0f1e704842921910dbe12b894686ab530c01591031041097e20e909283ff2cbc5cd81fb27ed02d619983db23750196849841d2191004e0d380b500ca004c0ff867704be2b147b7425f8cee381c1e386771c0e0d7412f80431a1a342c999425f86ba19dc74f8355217213049118809224a0dbc12f807286df01546868d0b00860b940b18955143e41d47b743558cee10120ffc0b506de459405a836f0026552403281a703fe17246e28df51c060d5403b85f726e5172605a836f03fe2b147ae84211edd1486054821e83ff004c05a836f2a9201cc03281a703fe380c1aa88af224a14848af8d688a43051c9d6435580e6380c5658dc483ff004c05a836f2a9201cc032840d217e43343b4873904822bac5a38c1903fe45545b78b8d06aa1484549814f22e11036aa48043158a457c02a916322964e1c4648d1b287206f40c6840d03f6008474480a9082a1b04b998b32881b2d542068b33247e1e4a1b7c06506de1282285d3e307b615dc3f7870686df0dbc0098065016a142c2e48c271d3e3a946158d4d048215dc46c8e39020a09fc55887b713f9172605a806500260dbc28585c91c1a2fcc5f8857711b235a4039814304fe29640a98d828b9302d4032801306de142c2e48429219917260218c532a8201cc2bb88d90b923c440a1827f1ede054c52c45c980aa16c6a2991368a17142c7068bf317e21c1a285d54108521a321b7c01300ca02d40d3850b0b6201cc1b78d4d1c061ce40a4807f101244942e4436f834e02d4032836f0025097e29f825e8b6316c41b7c42906dd16c60218d4d17e62fc470184c100aa306c6b482e502c637144aa84150b6225ec70585b920ea360a4bdc4452e2e4cda4aace892b6a038a285c06509410dbe8668e071d3e42e491184c1101620248ec87f7224a142c848836f0a7e097c03982e507b6058c9c38285205a17dc8c295e304c1142e911880300ea2552009c065016a069c28595190cee0c5c7038a451d3e488c40588070fee25ec4c087fd1c0e00a484883f1008e018c8f28f11002640b24bdc677062e42e44bd86771c0e3a7c911880b0fee2606b04938692f719dc7038e9f2446200c03a909112ab57bca6d450b80ca095c52280b50a162ac4a5d827a8f4b401416c8f0c8a1701945228257129d019605a850b00c916360a4858c8a1719dc1ae8d0d1a1600dc8fa40658a1600dc05a81a700ca1d1c0b0954f0ef2059c8a587a50f7656c47ae47bba99a124ca0081fb01f11e963d28955280204841e287ba92ab45d43ddc7bb090a3d723ddc07317561ce485c90051e1a08e416c8ad1199a2d9a3d2d4cd091a03bca00468da19a342c383458da87a097a114c5770eb246e2112cb1f13fa127459340ef8d665c4a032d1df034e02d40328225006e16b432580ef021e450ca6a868d090211842c682291d3d1a362d691430d1a174486690910aee12145d484b517451a3637b8a8928a11636240836f08c208a62e882292451089601b858d01de08948ef440586de3a7a112d38b040608945a08b45164e1754202458d806e477c9c58203044a2c342c687bb168101968ef81a72a461b143588589091a019432591430ba22c24848464b806e48522c6cb3921210196a91858d0d8a00dc05a868d23ca192c0868065222203a49dd80d38152061c069468daa4600dc05a864b021e37ac1fb464b806e4e2ca9186c5091a1a321b7cb69217106260c483390f4902d60d380b506de1284325867706ba342c686950b12aa11cc23c8a7c92ab381c7e181070a9615f485c8955132a381c7e18107023224724aac57d1c0e3f0c0838257148a279c02a811922ee3ffc06a464b86de192c7e184291b35192e05a836f0c96454408c8b99123d192e0d380b506de12842be854b0a1b00f48a6950b00aa4ff4a3c932d08163e0c0fd8b2e894312844aa43c7883e42421b7c0b5034e0dbc1e3850b809e477ca6a840f0c9659421e3c677212212147e1854b007a48e495289a30afa4bf47b7436f91720dba15ed1df2296) (q (ReplayFast.packedGroup 6 0xac2bb87550a8e19c4a8e95030165104e07a81a50a26104c35d865488270694045810f082603d432a85138116105c289854d0d760e5478190a321321a0c2a9943a8a9b105c045810f08263bea289c417011610f428986bb0a8e1534341844d11021d24b3b8ee71836408a3a4cf091836427a2a6d09b18363c12289c43d0116043c20985470a261a0c4c7844d11021534b3b907f082e3f922a6c44d1102201420b8cfd213e1534a40889b20cd144e20b90ad250a2204b3b902481eb3ddc07a8749083a425c2bb84050a263d723a4c1a51a16433468685770eaa10149a587078f4e4d244c990f681eb069452d86bb01ea069452d86bb06262da420e8a4e8d7753548ef85a90e0e12022d7d45126ca16f207ac0f5211d104ea6a91df2e4a43c402784770b4633e420993ed06123ca2213c66b241910361c2838704e60bb20a5c14b185d06960d280130633412c2119056834b0c640d28013081a195445c88db0cea16ba206d3b311721fc218cc013034a069e0d3840d063210940d34319857a0c62206c1a7084a069c20b8dd52a9e3d1a1f0c4171fd5069e9d9954f1e91069600984270d7606940d3842700260f842a3887f081a23240c0874923ca046446c81072b52247c33a8ef291b357cc6b1474991e21e8a206c4251b290f860d3801307c2109c0d2865508ae103449f85472ca21d2433a905309822f249e8846b1e9a54847794749927e1d2446c493f88463e823a4c43d29f106960d284270026240a0d2c42707c2004c0d28cc88d77108c73e45c9882e39da0d2c40503490e061ed96c9030e54dc0248163092209f412a809305c251041c08749294906967bb803724c6105c81f81a508e23bba213c3e1002633240d38e79084e3e7449f8dd70b92479477881370202332c7a445c9884e069c0098cc907c224fc6eb8f9d1cf24114260813f26b6200c40488230b920fc422086ba927f3e7473c893f0eb24794778813700f6040c015880710123d2496a882302be3ac464d846b03024d8c05c493f9f3a39e460b904491e7197c462442780264ecc00987ba87c3004c0d3842707c223cc481c42311b523ce22b840d0ca923c633a88db884a377243fc4172335195620b93e087c3109c6e98e7907c23e7409e887f1bae509440488230caa17262e4903c90ff2f843f8c4672079073e2bb87d102a6061c0e795c487c31eec9d941cf839e074c1f091808f775c747a44427884e1fc43dd8e571ba639ec0a08dd30e7252c497447bb9ba61eec7cf919d100a2204a1a867520a5109e43f843d1ba623c473d8e7d09821ce42a08675089a4ba4440893f028e499c71984df08d6236c2138d4691e3374c3dd88d98846414a43fce791ba64114260853f0b191fc66e990451cf23e7426085450b191eee26085410b191aeeae3901a8a27054c26681871f4e418488b9502874719dc157414b8fe20e8c3f340138026052c2898689882e153e21190aa8a2722e40a581b7002514366b881031b4514060828ed6896b12d4597440d8822535423991df0dce32c4aa092ca836f108c0db422580aa4efcaf295bf1e5d07fe84090f4836f1094710414b8026069c0ff81b7029608943bc93550cfa50d42a78d76844b004c112867d0f4508960a581ff034e004c0db95190cfa1e8c01e874702c2452c3dd822485131ab435d4225826a19f421e841711e6269c2a393cd136222040df92671286144c9869023275a3b9a0ffc8b9036f069c009814b036e07fc11293550a9e105c21e82891bf6370c6d7859d28450a2620b843d229a165ca118688844b004c0d3814b036e54640ffc1ff26aa105c2a7843d229a165ca1186891b8507fe20b867d087a151c9e68881236a55248b1914b136245340e485970416184c8858ae5203906de0a581b714dd07e681a84271b8d06de0a581f90512069c009843d0a8e07fc21e93cd110647bc44288271eb2520c33e82250772140414288e3030206d40db813901fa4ae4776942b1ac107fe7ac81fe8513004c0a581f9128a19f42be850c844b3704213901e83ff2cec6c941f98296004c33e81a722c650e48b289b1081a5caa0a5c013029604240fc81ff2ca1052e0a581f9002619f40d3843d082e089414493550a9e53e44c78ca51ff600ac76f8353a5563ce2144c2252ca207e2112c013029607e40d381ff26aa19f4a1a8881100a467421e854f194a00ac00394f9082e02c401b8049044a0a2433e9435110220148ce843d0a9e329441c802b082e2d3c1a99421156a165c8538f08851320e4402803706a62984144828525b90d4e7738f4106ce4072112cced1e023d7c1a9905e83ff07e4009814b016200dc33e81a727fa5504a3c85470822102c999857d03fd052e009814b0cfa17720a5c1a7002607e47bb814b0449042620b8108844b19f420b8e990a8e206443f8c23151223c44d88e970aee2eec747414b833e19f421e84171eee08942a3898f279a329444080070056201403f814b1fc9089621e8547279a2204652802b000e067c33e880500fe052c09a80371206236408790a708f6596406f848d04160892481c43d0a8e4f344408ca50056001c0cf867d100a01fc0a58417204610f49e68881100a01fc65280070056067c33e814b11b2043c20b94811e822e5c80e48d9882e3b9a0fcc013034e07e446c8902928f479408c49038a8e19f43d1843d084a) (ReplayFast.packedGroup 6 0x34c03283750cba043c3508757009a07fca87960d0aee4b0c1238167005602cc1ca84172082151ca8e41ff80ca087c08781ff08ce0136032837501a6043c3508757006e0e049f2960d0aee4b0c23980490126346c4e6830b00990e06032810f0d421de41c08065043f043c10f86a087034774032810f0d42034c1ba8b57037a105c32e83950a9a5a8c2a39285131e2204b3b8fe4821f019406983750702043c1ed87590aee012454487bb0125043e7bb81bd082e0e0408791dd151233b46208c1b19e1043e1c080d300ca0dd41ed810f02c60b94946938f15120f9c35b8bea8703022cb28838108cf19540de4381837a105c045806506ea034ca5d80370cba0124b8e838104fa024c91c8a4712520a140dd9231226906f60de8f7724e9091e658843a83af08e42ce802f29de3e920dec1bd01a652ecb4441bd88ce06f40eb80650d42034c2d58273048e27320ebc3ff23ba06f41ca971d1ee63dbc79d8a791e8506f602480d300ca0dd41ed81bd02d61d649f285770126075ca4791f0876b571c83741bda3ba5c747b6971d07e211040de8c65151106f68ee971d16be0124049828500f2022c032837501a619741c08b751ed63dbc0de8c1b1e2506f665c93151e4e1674770418da8a2170c2c883fd06124192069c06501a61a8483f81bd00ca0dd42bb80d30d421d54a8183b5009200dc90a806d07ee444c08684730a41034e03281bd06ea0ed4024808b012648e4323818d08722f0c024803701a61b2403643b58aee043c0b283e7258506f60de80650d42296c10fc049006e485403691df07ee41fc88885a91a76087a0dec08b00ca0dd40de827f2e3a296c3a0817d125106f691c804901261d1c1da94f5037a06fc54487bb8de647c2078c0f100411de635d81ff83fe477a37ac6550fe11b2610391de8d8f1b44219858c8d4f1ce4405880923b24494b828e5a835700ac0d546a5806a1fd4034467988ba13f2325c34d27191726a3f87f7173d02de16c8143016d12d639c8ae71cb50f9e3ed946687c31dc457643758d4e022c352424984724d020ffc10f03fe5c92032cf7700c903d6425807e80cb03d403293e1082e03d63f880658492012490b806501ea1e5457791dd01162d4c2b283750b2a5a6c1f3424980ca022c25a91dd113e03d412487950aca477401b8795082e0dd42af8ffd0ef2329c4c783e0896b019404580f50f2a159425a85c92d3601cc1dd804916b626622e4c065096a00dc07a8795194e022c2b2804923ba2d4c4b289ad0b2a1d8436481cb23ce01a225ac065011603d43ca856506eb47748f59602852700ac0a1949281f3220441c8b5c80cb3ddc03280f90d11019603280f99eee0a4c07c865485271fc407cc3750e5a03d433d80370f2a03e465391dd052626b21bac0f5006e1e5407c8ca723ba0a4c25a867b06ea26f225ac0f90092485c07a879523ba0a4c01b8ca707ce16521f0c41713761bfc749437592de0dd42ca42938dea2a245a940f9aa3203e414983e11eee17221f0cf77052603e41f080f5052603e425a40d3809200dc8f291df242a444c9dd806d01de0434069821e896b19e420b885f100a220440c91dd20811256016885f243e4e92149c7bb01f3594414980f901ea157c20b8c23184200dc8ef8597189e47d474b429381f203d424a82932ca2157c20b8c8d191600dc8f291df07ee3b7c2cb802b189e32a4801946f1ff90a4e7bb80f501f219ec24a8417006e1e547fd85130e623b7c43f810f05263ce224ac40710be202c8ec867b282e157c4c740f981f2594458340f9806e192c1fb80f50f2a03e4363867b11b212d40b591df0b2e00ac03e880b23b2184c39691bf22ee125207cc64b01ea00dc1fb867b11b212d48ef859700561e5403e80f9101647648858fe681f305ac01b83f708e6477c2cb885f10164764309872d237e236c3ec94cd091e5c9407c8231166d236e01b8ca68fb328742538b76896b19ec0398283096a0eec3998b470fb22c4a325c64b1eee0c4a46cc64b11b231cc74d48d991b247947708d2511b512d603982830e662d1c5a284f50969236e8ef859723ca01f4af6880a91b3192c52d8f0c8c9703d446c864b11b603d433d87951cca420c4dd48db8cf61e9c793846b10164fdc8ec85971f51236607a864b021e3b8471c85550e6219ec016885f2416202c404843323b2449426f95811f5121fe1418769168d1e9e0a287311e4e3a0440484332c311d262aa8e8108664f42149c16326a60284ac291eb0af60a4c3b18bb28e0f571c454918481eb477407a451388e2154c93e43c987aa0f2418742a1881e515c15044199f5a0ff2209c15103a50b4633590ea82c30d6415640f581ea0af416880f52a9e0584b3f93e082cf3bcc20c8eee82c30694045839505a203d43a381670ef205848ac8e55082610143388513082e417c9a18ffa8a273c047718eeb14f23c62209c16122b21d1c0b38e552a9e104c3a48513082e3d3a289c671082e144c75f870712020b6479c4749882e3b02209d54f08251c1e7658f388a2713047b04413882e3d9a202c417213d0b4607a954f1e920af40d2808b01ea4564aa78f73190e3fe4810907b212103d60d2808b05a203d408480f5034a022c1688b0681eb069407a8c110826144c66485770eaa10149a58bc10e0d144e7bb841701160e5477d91e50846105c78290af215a))) (q (ReplayFast.packedGroup 6 0x561c94246b1a5ee025a206c1070f6d08b6a3c91e5088e030c14e9387011659b49cc8d19045a1ac4531829b2afa09e417a839f0ec205ac20648d3888e022cb56484b887e19c463e4831853a5c8c12b89588f97024400a8f308f6f041476c4783877255ea374c1971191198e9a98d66843f087c20d40fb84da0e1c3ab86971fee03ea326c0771af50e9e2668159074d140ea9f8d3e89134c440cb9465103a4a5c04a4465a5ee2b821c1c4cd02ba4bf4980850285d704d49608e4a8187030c48142bb807a50141124251aa8201549bd938728e2193459f424b82d641e2061c4250186105c49341ff86664c820fec4171bf9030e75580c303fe1094991824b228207f4128803d245618b48b2811905760e0c1758ba4870700f4915878285d70b640818914857743a46b8425f9ade357c6678d6083fb094401e922b04be388c6f88dbb1b9e35cc2ce81fc84bf097c2b08103285e22144138f7f02725b4212fcd6f1abe15842ce8c4e84a34594425424b83fe10948f2932283fb1f2c41896fc81873aac06140e180862c3caa0805508f6429c53a85a708024ce4965848908ca198c0ce81fd01c1030e22b81ff084a4c8c06189292a82092cb6991e504be36946b982511c46583c6e7810325be3cccad4425faa82092c02a91e5088e14a412f826d0ec2327c21c934905d6160c34b80fb07b216a41c182f72c3651e212fc44723ca234c3db802b087e0204405882f0576250c3348dcb062e37b4a6f83f4818706dc061844708461ba2061d6d323ca030cb908d8c81875c84a0280c304bd250e01589432a39234e09a88d31b2d094612895d49287151c015927b1b3d1ba6711848b1b411b5e83f8db28c5b0bbc23c86e886870b644f842eb84da1d844a142bb88f211cc9a491830872168c26684e909e213bc46989550c5a189c17783430e46539415d86d6856751e468c83f484972c3c90796150ab209a42d5824b0566319c17549659416281c1a68a0487071c2c17687e921ae0e0a4aac7550d2e25542828be72c8a13249e4495588f211cc9a491830b4643da125c04304964fa2294c4c7087255049a485fd098e550402a9387119259b420a84870a52460c3ad84fc929f131c243852925e613f43a7929f27fd030e021954100aa550ca9e938711920be417b824b129e10541f7966d27323464010843901862f0a4a7c52f2db11eee3dd880a928b2edc90548d38ec209b4891858311a50e1e86b92070eae0e1a128c53d0eaa1a5c12890f717824d24b57462d8c5a1b848e44943993e13f2469c5032a82327a091c05511924e1c9df8d1b0326048ca5141ff83fe240a40cc46b21cd15366f9854c8f7b452c9ef827a8e532bdc77c847f15a64d7a33ad5e50829150608381051d911486b3695be84574bdc02a954105360bdc116822a85d33064967422b882a3a2411542479d12123c26a812c83ff109417481ff082e452c1358f7f21d2370c6fe8247158a36020ffc41703fd097e6bc809f1b12362cb328d5a83ff352c0ff825f26aa547c2908d811bca1504215953528864f446b34541888e022c6fe867529f11486223808b0e5237f212fc8ed030e36020ffc4571b0237fc6a5844703fe14849aa951f027e122c12f8dfc8a432fbc0c3815107ae088c4488df91836359c0508e8b2a2507fe6ff8d4b00ea111c6f281490a4237f424581ff26aa001c01594271ace4d4c6fc45219a9637940a48dff0a42547c12fcdff2a7237ec2a0866904bd14860c38dc300fe202c3fb852120fe36ba33ac6751bf51ca6a448809224a04fc39c940f1f9a11ac238859725c2359a2a0c4171bf65afc33487bd1b5d0ba60788eab084a115c1748541125223240c096d30aa61964af98d5a8a83115c6c689292a82111cb5688191b16122c32c42e988ae109402a85412a4e115c39482e91aae234c70e42e992521ca41749583088e250c70d8d712d4235524a1c48b1a82367c60d8d5c85d310fc49487292da60ba449fc4db2c6605146ae4741832e528492145419252136c2a0819711c6043c14887788a8324a43a0854092535014aa182f927fa0bdc24789018d8a16fca3c48f18b3a4ca246dc805013e01fa46cc4231c41234e60d8d72913f108c711487f9f0203ec2d491c89097108c6d0472784da1d5c34b89c30715150626d871f02fe136c22395832d090ba617486691c32306c6b742e985d2144c6b642e98a823c94a1d951d08d600b48738d5e81c701049708cb305d2038a0e2c7270389206698887f1955a11dc8d4472980aa550413287290efd140608385008f7722ecba24779a4061c9c57d41a3a6222ab40d1935e8e830154a2b877e8e5328dca3c46c9910650da331c47724c9195639894fa8b2723bc1e8454d8322024400d819909a62074b3588d30d82266a290c5f9247a3e92233ccdb229903c6a3c8055007a4504a858085146e03c4464428fa70e0a3cb90940500aa00f48a0915f0b26008464c93fc8897044417081632c96037c1fdd28b27f90f9e20f8e9287031c6c195917528010ade09d92f5281d091e9aa951f2921087e19c88ee83ff198c38741c58e5210e20dec3750b022e120b3c3eb089501a602482b7038a01a2060c04925a64c1493c916329fa0a6c9678a77044e0302087c4d31f29034e4c79001131e43f465240658c26183c2cb8433250e0fea026cf77037a034ca5d8109037a) (q (ReplayFast.packedGroup 6 0x426c211825f1d1e45641ac8ffa8847111c061824d009a484212fc0c3049a097c81f4329882e03e40798447018609340269355207e427484d85610846408a12fd285110259dc81140f9882e03e407996a281c319f407040f9882e03e421f80f3088e030c126804d26aa097c19494f908490ca6061832901e6093412f8447009a030422380c3009a452cb8887a2884b030c12f8447009a547c9aa8e771cfe4a141dc888323de5654738432981e6030c126825f01f210fc223804d26aa0ebca7c8328875f030c1268447009a0eba194c447018601349aa8e771cfe1e1c74a40f9882e03cc06180f9049a097c21f84470186093402694f926a903e607980c3006e03e42128ce506511096212916328d6056c79c4425888e030c126804d2a3e39dc74a8e931ce2108e9428883117619c421f828b2ab6508c2e687b681f303cc0f484470186093402683af088e030c026951f1cee03e49424359a0f6408a194d07f1cd50a5e07d857a84bf19c4334904284a3105cb51421d849a030a0fcd585155d06de126804c81c3522440288810ab61134215842d01c103fe2cb91df018503ce45c80c281c3030c01b9489027e4f4a061c425036e030c33e8607088e105c07980e1043a2fb45f780ff2a6a07e46fb946f04be092c6cc856104a1097e5f78bed2cb9094610e8425018616dc20b8bed01c254d422381b70cfa181c07f80f303f237dc9628e011b320f0403c829d098e36bc13e849512de259c396864507420fb4194897483f3154c21285b7082e038410e9535085a09440fc807f052e202c00a80430fee57846d782851f4a370a128c4250b6e105c070821d2a6a366409f8297002a549c6c0421d81c210f4212877d04a208741ac80f284a3038421e84250efa087407980b10b6e01e4061829d036e19f4303938704a24dec58786470bb90876070844901c210f4212877d043a109499180c30b6e06dc33e9387050a144c2db8079084a097c14b809f26a6108c8f6425f884a06dc020804304bd0a5e070842d0856030c2db81b70cfa4f5210ec0e1087a10ac07980c30b6e06dc03c84250cfa0a743038447043a161c2be8e0f1b3e015446486db0a2625b44608d1b05f235b413e827f08d654840ce421d884a4c8c2db80c3036e19f428985b701860384216842b036e109433e8055270e549c1428c97226a01fc7d5880b08d6476430691bd0bca4baa070c0f3082e1094070821d0a8e154c2b0855f1bf237dc9aa924f1c01087606185b7082e10940708bef17da06dc33e8ca5131e4f340158daf1102234c6b388050d8e01fcb498de481c303cc070821d052e22141acc191098e232c91f9386852f1094991855301c1087629e80f32a8201542db8079036e181c05886c90d064e1c46486e9098e51bc9bd825112861804587894f0a65038606185b7036e1094652802b0a1616dc10e80e1018606dc9e68881084a1f4446d421d81c2030c0db85b7279a2204402807f107232940118c53005619f44c780f3084a027caa08055270e22fc142829714c235846d496412d3103860db80c30b6e4f344408839100a32940118c53005619f44c780f3084a4e1c464828514c2364c6b08da929f203846e341f9828a198c04f40f386b2087420b842509ba07e42a385531bf237dc45380f32b8a36020fcc21d06b2030c14e81b70c0e111c41380c30b6e212c26e81b703224e1c142847503f24cbc059880509a62a1a0fcc553084a07e49208d6089bb105c21286c909ba15846cc44dd8b6e10949c386e9050a027c23ac1b70f7601fa1acc425113d087610e8425087e227a10ec0c30b6e105c0db84250cfa32944c793cd004600ac4408883100a46d48f788bb00fe04d446c84330c1a183c36984dd11a655046299387050a0ab410e835908ea37c210ec0c3082e06dc33e82ab2bbe173410e44759b7635cc23a8e1491b3030c0db85b7279a2204652800700ea10946f1930d1b9d234e6b391e51bed16de2db8417084a249a442c5471305209e2af87f18d4206923c1cded0b3a36b2364c4250a8e15846cf45b7884616da341c4250aa615846ce45b7aa8210940db80c30cfa181c9fe85b723662fec6a98a6f007a4534a8593331b96165c4288e11221608248ec86c91c3116de21285b71aa600f49cf45b7884a354c02a8425018606dc9a8914d0b2e388c6d08dcb087e522a2c3cb1d034908be247852f045d0a86a3c82a11a325ad2159d10b230a1b4ca31955b03ba07f62c385b6836f06dc21281fd082e41fc21281b71b5e030c0db84251bf608e4223808b1bfe0acc6e1422dacda10e20dbc1b7045a10946088447011600f49cf95410d0640e49bd4683a0fe111c045803d273e111c045889f280a111c0458683007a030c2948553250a22044418885107247bc413878322da35eca3f8d788f071e0ca3f8d912b3a36b23c1cd930f063702294c29d1b6638447bd8dc70567076c508422d9822109446c907f088e022caa087f1045a4e1c266843926920aca116c7f10a52111c045805501860a741168465270d08b611687f1888e022c3f888d312aa4e1a3f8c44701164e1c3f88955a8f234644aa47f1a62255043f8495587ea37ac9cc4683818619c43418e2290972dcc4254943a9a648fa3afc1a50f2a15ec582937d0ebd24a614e827d2e46095c55849039c5a5b5a1b7c29d04fa5c8c1b747b78ce2) (ReplayFast.packedGroup 6 0x1eae02187aa949b009c9a240e1ad9a03821adc35b14991436280850c851f45941474ac388824c724e2c6c11389037e73280de80270a7400943458a120d1235ac44315851abe35a86ae93130bdc4c44b2d965a022a632d4ff0115318e88d808a98c34414045468b8d16022a58bc479162d21d6ac68874938b1adc957446188c2271241bc301106d29965328e2095ef4fd44d946af8d5a1acc357847f15ed317ea728e5123ad085e6108e248427084c877821698b710a45754c518852220a627c9c318362842622caeb08522b9a621ca5b0852158225ac53f096931066a98c3f883a352a007d3ad1116223c007929a867b135c19e400fa5aa003c05c4c3b8efe1962617c41d1bb930ae2d4847f25c110163b88404886b17c421a4a4187ee0fe452096f098535c644454c27984e10a468b4c279c2221a620e8df6886b1cc421a43618852111a0c5cafb173233642bd9454817b11c40a28073184e0b644058807183621a496a8c25017a0414355809915ce2844269873903165a9c1b044238846111a613c39d2d2d30961ce944f00e5308e5f68ddc9843107470040dfa31a539406f40b7820a02da60cc7890fa102de69c880b100e20bc96a95cb2312471c05b4a4b94961e8a60bd07b0fa129a620f8f0494cb10746fe40b7805a02da2c3c153099a473c0c2814305b229a437f92bd0b0e299450f4bb5976a212a608c41d15c1272e20e867c8dcb057403989cb05de1b94375956897e7041c08189c297e3040c4e54bed883a375253cc44314f12faea3f877c97c3107c8214bd3883a37921a1c10306852f0e3be841d0f452eee973804321aa0fdc2d3845d091e015e18485bf00ad2ee62b9947c885b350c2168d528a4b14946a584291d252ede20e8d5290c7159c4314baba8fe2c125d2c41f0cd12e8e83d8b048f4b107c2b047198e321772058c0b10f490e260588388873b02c41ce4b9f816230fa522c0b114892e760588d24818f02c40634b9b816254aa5ccc0b121052e160588b9c817f02c405f4a538162294a5bbc0b11c8d13b605884ec928302c44a0440981621022376c0b10dd92dd6058955496e702c4aa64b69816255424b4c0b112d12d9e0588c6296bf02c462f4b5d81622fc25adc0b1219d2d5e05890ca96ab02c45f94b53816231925a7c0b11a212d2e0588d0480e702c40394b418162309259fc0b11d452cee0588c28967302c47504b378162339a599c0b11f8d2cbe0588c42963f02c46474b1d8162324a586c0b11a992c260588e5c960f02c47264b05816239ca57dc0b11d492bc60588f1095df02c46844aed816231ea575c0b121912b9e0588e0895cb02c48054ae18162424a569c0b1205d2b4605890c2955b02c48684a9981623c4a544c0b120992a1e058904494fb02c465f4a7781623a6a53ac0b1217529860588d0294b702c485c4a59816242fa527c0b1216d291e0588e9c943f02c48634a1d81623f02508c0b11c09282e0588ee8940f02c47874a0581623c524e6c0b11e19270e0588d68937702c471c49ad81623c5a4d4c0b11889269e0588ece934702c4778499b816243124cac0b11c15264e05890bc931f02c486949838162411a4c0c0b11f3925ee0588f6e92eb02c47e4495981623efa4aac0b11955253e0588ec2928702c47a1492781623dc2483c0b11ee523960588f3a91b702c463048d981623db2469c0b11ed5232e0588f74913f02c47ae488581623d22441c0b1209122060588e0690af02c4860484b81623f0a413c0b121991f960588d0c8fa302c46e247bb8162406a3dbc0b120511e8e05890208f0f02c4815477d816240b2370c0b120651b260588f968d1302c481846838162425233ec0b11dfd19c605890908cd302c47464663816242322eec0b1207916de0588ce88b0f02c484b45618162380a2afc0b11c19156e0588d9a8aa702c46eb454f8162401a2a3c0b11fd914ee058900e8a2702c46d8450b81623e4226ec0b11fcd128e0589004894302c47704495816239b223ac0b1201911b60588c90889b02c464a4449816239e2223c0b11d3d10fe0588c2a887b12144d4442da0f63512212c0b10941108e058804d2899105e0588b06880b1c8c5dc43af9bd6215a1acc0b128250c4e058831286a755f409942b787822e3a150c82f2df908763f2837483ff078c8c141678dfe1dc454c41098e6a059a079c4712d49030eb5a815f032e07fcaae40b1818622e405882b6809f43d401b804f15e2103a058c0c3117202c2070c04f0dc200dc999965081a711b447240b1888e030c10e804d26aa042415080e1082e128c069841719ea111c061821d009a02c407980372665034e08484470186087402693550542038420b84a3088e030c10e804d26aa1584150867d0212105c1a98907087a263c0694353888e030c079808b202a4dea084c3af02110ca60cb853b2d610ade22380f301161a22069c44701e6022c061835301a50a8620b821d27c1094623882d902060ada079c2a104a2105c07940ff809202440cd8093259e52fc14d40f381fe41fc06180f3054208741948447009a512ca5a935c86530ca475f8ba5005a01f440587f728fe4f82194ce6b1cee3a4c83d8e7081ff0a842a7821d054203fc22380c3009a53249aa42a1818603cc01b804f23ca097e8ef80f985424e7a079c0f301f2101407980f90652105c061824d207e)))) (q (q (ReplayFast.packedGroup 6 0x202c8ec92c919da01cc911880b23b24b2419d892680bb019402e8bab017a309659f8ac5120d2eaea8c8a76817b02f40d3c1a7089102f6026951900e62ce424a8b0d13764b240828471115a4b54612405d80e6013403c8b9d073a01745d58475017a281202ecb9d150e158425189cd0162020411b81051016201c41787fd25aa01740314bab80f20e745ce8073009a020440591d917564b242a380bd13452eae5ce8079153202f4572406580e601948af8b39092a2cfc53b8449259222a48968baa80cb01cc02680411caa2654544899316b6488c0a48739101620248ec912500ca004c9a989069cab013472a8a75150e15842518665046e44e4142841f270e198a72ac04d1caa2b9c28985530cca00b43874e5582920094040880b23b2395418c870f2c3e197472bc1a526a6221272ac149004a020440591d925922b944c8c78915a5038e83f80e28b63204441c92ff01710cee19d93868b4b16949af40e3809a33c407185b1009a1e945d28ac51b6116c62d88495158a23922d8c04d0b621e965868719958a1aaa2d8c05500e616c43d28991280a5c0401e8719270d26460ed8029089226ec11b947f05b254523d2d15f089241ec22347199a3608aa2d8cb05158a250a071c073009a038c4c885b10f4a0134b5e880b0fee51fc38c4991809a128c2a3851302921ddc012807f0a9e202c40388e526a61fdc96a84a10e0604144c845b180e616c4543907b14b516c602a85f92d7a202c3fb947f1f4a2214142913a81c701342d88a4a817f227c79b80a126a6053425f80bf1d5a038a2d8c055009a1f443dd877d0cd616c20ffc1ff0425393633292c92ac256723bbc025088a13048c5807d00221dda725ce250b3a36f24dec93706fe26f24d7c10107824b8a495c5fb1255175696d89af1366175433846c78d8e374a723ce251bba1bbc7084cfd99fa069271cc13f0cb12a3e2ad85610dde157a1e3c3c7151d086e10d80628f6304dc2fb88c50c221ec4acd498b8aba262a0b4c169206d042618c8b4300e60ee453a81091559347e1dc873906bd2676039876907d629644ce4cfd9c0e33f23d3c67b0f4d161e0a984cd0b0e473c6534a41807a2eec5204b2d8d1617ec68f90870f1d230e46688c3165938ce8b0967c9c6309ccb1b4e0d85b22daa705d4e51ca25002704c4711795381e32e867b03492966399873914b1381602088712215380e6e1841d1b951d2677a87490cf6157a6fad1b5230a2c126f3c14508e25b047934749a6a63bd44e187490abd378e8ff91849baf01342a94dc5809a28426dbc5f7241536c620f889e86f70dec33447a58f4a198a6d3c41f2d39369621487e49b4710a442b4d9fa3ca270a6cdcfb52a09365e20f8fba9b2b08e48e04a399916156a4e3c043062d06b634585fb18c60dfc31341a18342271c0d68a389b27107c8564d919c46360e20e8dfe99e333c44ca4d77899a10e423e8fae8f5f501c3d784809ad3165c8eb4d5d827e3432681c67725c906b607e81af035932b614e86a106ba247a58bc1410aae040c2388b16990b19dc3408e2898ff158c2ab8e16953f31fc22845e3a4ce1ce42f18f0692e732143554967908a0aaa3d6c96712da1eb44b940678142010483a82e5172e169c0f18067042928ee5568677104d27861b2974c835b278454f81ad14751cf611b8fee898711c409d855702064f443ef8f271a06130c40481e91046449465681b90e7a139a6aac57d123a35362a58557149d350620f87a29a77159c26392d728e92c5e1dc95b693170f04398898a9537133421c8601162e2a6c9504d39820e1aaa698c59d2c49349e08181071a7934968ff92fa84a3155c6928d270bee55ac2a78251140d349e2ab867d04a23e3a692c5571416094426e4d218c0618049af83fc8adf15bc5e24d178052009c7184d15810600f4042808704d605e488c8d0b2a15344e20f8682997b32f45324d1188523c62686d19300fd342e6f592ba9a1310340818d72938b107c21490428e531abcb8489c52a8211dc3944d07a3ca309a682d6c3026530466088aea9a072b9454c81370056040c2ab8f2727a2202c403880915a610cc25f87f725aa208c0ed8e59036648941314cfd8ce6220a67bccf712f533ee5ab8cf9883a1a0a67bc41d113d33d626d855702fe06cc1b4923699e310a45ab4ced883e2b8264cc557193133ae628855299d347946474ce7883e198a66dd07b1095333e09b8ebc9397272c5784bef97fa10745f74ccd9c3230e620e8df8952704fc1dc80f52912202c40491ef10463e8a168c63105a11eae09f8b068e3b30e40aa80a115261c743d54ccb820e155c9714cbf883e10a48514cbd883e10a48554cbb80fe440492d4cb9826e2dda658d63f08fa3b42657d54107ea4d24655c4e9087132a620e8d80994b2dd404043af87ee0ebc1fc4c9982921ce4b608080992b10a420f8fb69927107c33e4c91883e3e3a647c42914b532368c782ef0dd65002645c429109509961328b97061a0bec08f4c87a81e5acc4494c8381e647fc5654c7d8d76105a63dd0731f0d2fae5f5831698e7153ca3f878686ef18c41bb4c7188e22ef2009c65d2346004a636c14714992ef6964873917792f4e5e98dec98d7360420e8d8898cf2b94a3f8ad2846708cc00142b38cca0aca034c37300d120c602d88308e4f0f64393454d8dd21532060d3b90181) (q (ReplayFast.packedGroup 6 0x2da411a838d06a6260418c89a30aae1ce46f3435380e60d4c2ab83b900fe202c40491d91046558c50292c915310d4e59989a706a62d0a1c6c073071a260418c80410aae01fcba788090b2e4494904438d80e601fc405880923b2208c1af85570432511c0c0838d006601242ab82f120c10e3657392c913290d7e59992c9168508d603c823502fe0d7c4c089a3005601ec60d880713064b543a0888486bf01cc03c823502fe2da403f880910460d7c1c2838d0aae530c502867d006e2bc42d785b312690e3603f880b11760e4a1c2c119121a2fcc1b0855a86bf01cc5b48079046a05fc35d807f1012208c1af8119043224341b0c105134d08d60398b69046a0d842a986f514fa083c557931108210d860398b6900fe202c3fb8361070a01241c6905d03b233ec3818bc2871b0e140398b6900fe202c3fb8361009222ec1c988091046155c7c98181077200cc8fe838d20c24c4414295eb01ea241c3358beb0fca169487343939666270436486b510950e3603c817b0aae01cc5b4807f1012208c0dc857d173629c4460917f093a124c53d438586c201cc5b4807f10161fdc4018235132a4e041f887d1271a4a6c3558333066a28421b0c07316d201fc4048823046a55041af96d500660d8432c8fe91fc50d8602a807f1012208c2ab8f9303020bc4471435f8ab6155c46481811f250bc61428a92846b00940408809104608d44c08557083e041c15dd6d10bb908d601280811012208c40587f704322ccc0fe850b21ce11ac3648c7b271a28742cd865883fb107c4e0938710960a14213403f807e013462141df90161fdc4c987b705162dcc172806480bb33a42b0403f80ba00fc0ef804d29762c320efd4bb06c102f68af8ba480cb0a2c33291d923de1fdc88682ab0e06165c634403f80ca0174026803f017a154c4ca89c31e4e306c4058a110fee1aac6998ff30fa102f601280bd1512268c0828471028a22143dd800f0102260c4038df302234b5404c8a4c817b02f4502922308e2051460d880713364b545269653120d02f605e81e9004a0d1c0cf8111057617c433292232416202c39b872f0e6247643fb910d03fa35041459303171e4e3489b81df071a0b2c2d0886b10c107f6911880b23b2443445d91ef0be20094332920b07fe4e1c142913705560ab4a42823503fa18f4a2283930eea21b49c142bb95322b4c60d8f2715a2202c69981a78fee3fca088c9272446201c96a880b0fee253c2388145149a0034a318942817b02f44d18471028a306c7938983100e4b545269653110902f601280bd08ea28149118237020a11c40a28cde817b02f40c38111034e0a1414588e31a81069e911880b23b2443440392d5117647bc2f880250cca482c398872f0e6e107c89b82ad290a0aac11a823703fa2c7c58e84a10c7a51142388145149a0e4c3ba809b05e104465728a99028a264205ec41f113e249c47282370cca55dc89c403f809a010405e803f034e2d545ae8111009a1aac0d3c2bb083e1a0c5448b5b270e0a140d34111830e2e5c050841b06720444b4842bb98a202f401f80410576304c0c38b972886028420d833902225a444aa877715dd0aee0b180bd05ca009449389430be21994911828b171e482c40583b30e5a1fdc9ba8384817b010403c804d017a144c2a9899516ba0aec0c394431e6e106c19c8dc5097e111413e87d11d960a2c1f888fd04564e0215dc09f183102f605e847516b6488c20f868310161fdc9c3828528221a220d3c35d226e2d5a05ec0bd0a8e488c40587f70f7659c41998b31110902f6020922310161fdc0d38c13030e510c20d833918e61ddc05e8d40834f249c4728ab712f5019602e8065034d086e0ec88c6834f315c21140e3960a010411b802928fe20ec4158871267501960268cf120fe017403285471bae00b407189a3020a11c40a288850f76003c7938983101634cc3fb880e81c7375c1078041110a510c0508e8b083e177405ec22b270d019602680650a2617243e84065a446202c3fb842917d5017602680e300ba019453a8561017a29dc15d8ce6817b2a1c4c9804d0ac201e4911880b100e47643fb92d5221a165c20f8663017a27341ce91d708d6293400694630f6d02f602188d3030e028420d957f270d01960328c2500ca013405e81a7096a1e9403992c9115e449493f88ad25aa1ff4454887b225a199439c819f17562b140c38b3b16820e744dd810508e2009c0798e0918da139429e8555148e0264004809b085612fc64e81330ede0ccc409821b06bd2eae4a7847118da2ae64a1800d0e0512d659c833b958a249a05ec07322be2ce4552843f089217c43328b071e6e4d4c25f924b148e11ac25a406580e601340a48065132a2d6c39c92230086201c40492d5224a0cec50284711836107c63684e513361a0c4838099097e064405e93868677488c40491250e72188462e8149120e3cdc25f928724950196039814900ca0cec6eb89a3063211c461b8739100e202460d8de725aa44944c1853d18da13940c88885013212fc9238c9c867701940398149009a0cec57389c306a717c439c866515710cee911880b100e476496a92c91532010c2388c1b083e31b45688ae1124e02640c8938709a602f6797835280cb01cc0328dd706320094387865d0cc2395a032c073009a019457385f10cca1b42032c0732446) (ReplayFast.packedGroup 6 0x20240c087f725aa208c72c8099001a04b4099946319ea1e1c16a96b52c9e55f213bc6650be226ec5058075027e01fc14587891016200c89a84a123b21fdc118860d0e064e342cb801103b20ccca6392512a0e281a11ac2771531055606080e30246051c1158557006e05548b1914b01fe0dfc35080130afa19b40d24155920e038c09181470456249c01b82e5129e11c40818943160e05543ef82d7046908ae45c8bb4828f048c0608119028e2fcc168822b04e3056c8b1422b920e03040718123028e3114332811917e60b4416a827104550b9609d894e85ab1a844fe42d192063554448821d122109de2618b38828f038c091811901822ccc5a1855b0cca09dc364865920d6051a13bc9a70ab60414584814518362444486821d1439048e07180c104ee155c9ef8123167e04fc4839443002615f4172412381c6048c06093df04ee155cb66804905a2510c82e80130afa076416a85f105ca04fc21f8b05148e019c1458445098209f447f8f5485cb055c3508a8285ab2d3c59c8ad300ce04fc3c48ae485a34f7c3d58927160e00cc0aa82e5046a250a15dc665055a1c5c409427781c6048cb6680c116662bb49ef86c90516196403394430a1609f450e857d088a14fc26088ff2b9108d615d807e824703049ef812284571aac49388e50cca196c4a141238082030407181230aae08d4a2181570afa0b54498813f167e2c3458281070516107c6aa89770cd24fec115423581c6010406081230f5608d41728b070aae09dc4ca81071a1a06044648d1284ef09dc57387d129120aee032880a84ef155c083935b10162024411841f036606044648ae100ca1e8a11ac7ab04ee265459f8107046909de3d580e30aae09dc59c8b0d092a19940838237174a23249c38181050a06cc42482aa84ef1eac69c86ab046b155c9ad880710121ff4411841f0366060446480911f1e011439e41fda6f25a5a091cb331686156c3328041024605b43649469028f196c28541238cca156c58492231016048c28582e500ca1b22091c2372272107c14293871381038e0718123028e1aec37a414781c60304079803d22da2212091c0e314fa26041078a8901821d142248075027e226c2a3802d01e61eec2fc80811006048c4c1841129b61772079c981089204fc2ab8553020e4d6c4048823083e0aea071c0c101c607f407991b118f903ce0fe80f301c6030408c8bf3046a051c13b907f148a095c4f14147967e2c14481828b032e20740a38912846b038c079855717e604642be907f148a095c4f3421d86d220740bb41fd81c607f435d8cfb03fa038c35d80f320fe04fc5ce821d0102202c3fb841d17d508763d187891f1d05560aa894283fb03cc09f807901c604645f983851aaa4ec40bb4147ae8655f2079c0c101e646c458440f381c6269c7938c1b1016287445d8a9501e61aec1c940f38ab6107c46489c081c703043a280e3167e10fc223889b17461252071c0e3018203cc09f814718ba1a245ab889b08ea00b46ca859727ee11ac63d81fc828f41fc0198557028e0fda0fec9072886266a0aac78911c9038e060874502aa2cfc21f8b0d1136038c24a4155818203cc6158557027e5c24235847702aa051c7d58c5d0c4212fc924415584e6226c18682fb16aa047c0838910828f522440587f7027e30ac235847717923eac63984bf09da510c21c8b53239103ce0608b3315da03cc44d850b1096051c20889c114f21b220a3caed18f2048e9888aae81e71d145848aed0ab6226c0fe850a818308d407984490182260454483190be201cc2ab948681e7030411a80730246051c2ab83b901e605540189163229605e4350806925a6004c2be8b8082ab01cc5f98c45077205042ab85e3116103ce59c8b3f13764b248ff80f2828f2ccc5a1835f134e199445488af08e2051c43d9125177a2f2c079842b143a14f432c8a95193a4b4c3b7855b10260a144718b928247030411a807300820d4c2ab83b9024605543de86af22c6452c350806905a208745c042d1ad9a01242c2857d189a4c140cc809110b21a9429591430fd10556039823501820d4c091807302aa0ee40a0855710b21a84168899516b62d5c12085e306ba219a168c073077205042ab82d1188a1ce45c68bb30e3a45fc56f8d3914650556039827b20d205544838557071a208410c8ae71c9a1f421c6c1411072178c633421d85a20d745ad412382822ce459f92c90be21994457920124fe291c68f8333066a2c1a060c2350182083c2248a7d071a0874018874729fa048c37a438d846a030422494731109087667580c1846a01cc1c685570772108c2138049043a452c01880c10e8e53f48ac806923fa15f425a8c8d0b5e2d845bf859b05b211d45ca8f8e8b372814250867d15e229e450544b5aa82048a10ec073077205042ab8b3f02fe26ec2388103096a37ac35d85bd088e19a433585b3043912d64e7895314d9109e211838d02322fcc83f8a4504ae243a10eca8d14e60874540442380e60e341dc8557046a108c0198427167e111c582907b21e21252213d14b0182458c2be8069132d108e678838d046a0d6421187d1110241ec28992050d55108e03982190852208441c907f17d50e361c689a708e208d45848c7915da28e401880c129fa458c50e857d024614fc4e0945b13410e3611a8353961251cc32c423580e6))) (q (ReplayFast.packedGroup 6 0x4d45b492c100e6099451b88c9082a064cadc40e380aa1dfc0ec80e3066a0ccc88386c881c709342ad80250afa287429f84c1088a2a8c03981570d9223e41da400f801e02fe1268424801f02fc000829d08ae093402a954101e6003c58489bb1a4e155c238813b021e038cb5a9119052205f2071cb3f049a04642be8a47142a0484464937714521dc457d86970eae3b92007c0f300aa02fc1268163027e2fcc07189c3132a11c401587d1001e549c508410f849a046402a817f13a6273c2be8121032e5ad479a810e81c70934079816317e604fc2ab80e282fb05f42c2887f2cda14b4a05417da6225504b588c9d090e21fc3c6416381e6015405f8001049a2ccc2ad89a7004a11c40a281050d92003ca938a1c81e702fc00080f316122cfc2ab86e90afa291c0b181572b0a23249bb872715f62e6466c840482c701cc0a0824d161a041c59f8055148e11143bf83ef082a120c4648181103d03ce05f800101e6550414e845702c6134c0d14163849a156c09f8557132a01d402a8a11088a1f442fc877f07de105424188c903024c7c9db8007113903ce0b18557027e03ca071c0e326b5058e05f80011666058c09a8b69258201cc2be8a1d04da561429f88c926ee212c393897519b22c0a0b1c0250dd215f450e81630a7e09b40ab8a5682c701ccaa0829d08ae15f450e853f098211143649623010223e4401880911922f7443c91251856060421c851b1f0e44f48e441559b62048a096d6b90cd1048e1268122817f2c1c12680bf1b62048eb5c938082235ae44e040bf849a1aac0008e39017d03ceb62935a81c7202441196d0817f19642ab81072bb6343205ed6b92d3901960838d5480bb155c9774001849a000402e80e307ae0194b90818702a23b1444880fd06f6313c1ca8c93149602fc0a28471004a0cf4676800f01e6020425f880703120444b354065849a0194a558285160e1aac07d894f08e200944a189270102202c40387f725aa4c0c0068a4c80cb02f4583405d81c60f5c032818702a2048c02e406580022c1c1268065280a1092032c0fb049a019207dc145129d038e000824d01c65c8409180fb06f5048ea5593510522006c2a640fb849a313cb9080fb2e42369a07dc41f183619f2071c00100e605f4583824d017a06440cc96e70a7a15c44a788cb0e6a379a05fcc1b133502f64a78c1b11b101963558907004a23644a7894308e204140074001853a115c1268065017e0f5c0009721030e106c19c82232a262d5420f85b68003019405f8041053a115c12680e3000202f4586400182c60a7422b824d000252ac0c8819913123cc41488b53061d00061ca80011a262652000cb9b1b622b9c04f87d114224e042f8853f090a0fc48be84f3076a21cc44c8841000a000416d8c770a3103ceb4e878707e20ed2071d5430896232205fc0ed049a0e2405f94ab032206644c48291160e01cc07180250d55038e483829d08ae249c5a9870f061e23bc33083dd03aa15c446540bf960e01cc12686ab004a2e6c46c853f1546249a032c041017e0f5c0b180f300ca038a079c0bf02c60f5c020829d08ae10fc07994ab032226247988291216103ce59f826d01f6291c1c38a8b0315038e136816307ae093407980fb070e038c8f5857b0abe265404f93a9142103ce0b183d7053a115ca558191280a066498889891e620a1414894a5061e38c462e89552a9616dc22684bf07e2110cae440e382c60f5c14e845701f615ec9d595431b6102fe0768b07049a1aac05f94051b6102fe01283891286241c040880d173613cc46c85f900e60204404912510161fdcb1180111fa202fa032c18726a6017614b81d2807f00fc032805d18860af418940c18f6e196c251405d92b22a1c4c98a7700ba273465c81030056038c53a85f10cca4cbc90588b51016202436987f71046506c06083470f6e2e3c9c683b70bcd0306543895914ee01744e680e314ea4cbc40488230182264c332804900e6234c1dc829329860a14b5a8d4c81c7030402e86bb062503064ac805d139a040c08c8d552762240a02eca8714ee2d2c4c98a6111a6017401980e314ea030403980670946077c42f40c18cca25641dc80c081c701744698a871696298407181f900e5038e4c98a5b0cd6012482e81d912b21edc38192712b3903065c787b680cb00fc06080e300ca0c6409189a301e609c444240f39302112407980490259051e1f8934e825b11c40158885027631ec79389831016201cb5a87f725aa0a1472c800d26061eea091c0e306322a240608885288615f49ef94431306055c4c085570be229f4107844901e601d409f806711f207f42a34065807e03040aa8271007e05540718123028e08ac024823500ca2cfc502802b265e306c405880713361a243fb92d52d6a396414296da80cb00fc07181230182051c1158155046a19942f880370aae016c1a3827708e204ec081898b025a2c1414581ed092a0b4427393ad09c21cbc21580650006205c8ec91ef1176183415594852ab620cc15d4065851619942f882d700ca20940dc83b70622213c42e88e1059652a413088bd2ae10b46449888f2cf201920f6c28b0cca17c4017947f0b6220ec896884525aa22a4155800303da1832096c0c101c6048c0a3822b02aa00dc11a8277020604ec3328557009200ac9e8932f1836343425f880b100e) (q (ReplayFast.packedGroup 6 0xa0404089f1101652741778e350fee0e1425686b319c245a2091cb5516ba1aac26684a9024635dca828bf313861f44ac98b0d09621ba450844b18bde098e0ed802f068e067c652880b100e20243fb92d51046098cb3a8fc5066602640c08855025d12a635591e503d20d1c0cf8bf30232270c37282d904f2167a24dc08b239231744aa8a7d0f1210fa22dc13d028229da22cc3331a09112eb269356888757c401086cb03b25644395442785b204e401782370202108c00181ef102a002c3ff806288470404416882f102a2004b3a80091fdd106e3038e0682c31fdc896880b108605840404405847219ac15743ef8a960d521f0c5632ac50ed633782b68757111433783e0872717dc8ed438d828a2dda1c4ccb9027626ea1c3c049049a0eac967806c870b0e144fb8b2909662c6a1c2c38513ea12a45904385893a126c4ff437b8eaa50621afcb0b22d6460a1a9c7591d623c6c0ce43398aca022c18e8aeb0cf6220a18ec6810ce60c62189cb9f160d0ba612686f485cf1b244e0884b0a1629e459942498cee0922172c5f703b63e1216dc8d31a9a2e6c3d584e1112a2034583895d005a239202ed35b1012208c02e42d7ad7219f2146ca1d0916266a06dc01b002a036a093c127055a2b9a0dac513110229149a04127836a15841468127189e2c32093d163024e01cc0ad86aa824f284409394290e32156a093ca111126222c8ec87d100ee17dca6d86ab2702458c30388c901e2049c2a98e072aa610e20dac1b5161a51cc35541b58ac20a3400082d701162b9c508853f00821304464818105b6156c2be813f05ca343403f8fab093a200c40488791046449428e81b509c65d243b783b30e5a157c34887ec85cb04fc0c0807900aa022c4608d1b12da343423595a31c7609fa16dc1870d550b5e9c08a110a7e11040458ae707e213043e8930d11322b0c0c095c7115223b42a98e071c09034e03a80810882121429f84c11006202443c94db224a2b0c28c85f30bea3e1cba484e30736034c9c2428d851a0002168cde309cd0aee9988f45157d0a3615d828d22c60b4404a82990d560b560ad877910390b460cb86aa851b15844e18b0d05a20a342af42d181162b9c165c7310aaa379a146c9c3161a00ac2b0814508e2022c5738b5516ba3c9c40588070fee4b5414682850fa24c0c0068e590172156c54a80fd2c090a3604a94ab032e0a3215dc56105760b2c16894430d550b460458ae700e61ce45aa8b5d05a2156c2ab82d50d56154c0cb88ec85ab01cc14e827f07721eb2168c491032215c49c7859285770aec58682cba9ce1aaa15dc2bb0aa64cc42c286ab032e235215dc08b15ce158454787490d550ab60458000852f0b94469428d82ee38b41c2427794661e5c5184271942e12bc2588a30840b08140988271150e3304a014271849a04c210dce170ac231fc2a48d9d0a72383a098cc270ac208146ec813129fe384a098c2051bb2371c2fc8077270e0a1402a82711c1e111410d88b71176201441c94112bba45046a7912f04c2001400883330102216c09a84bf1b0a4e9c0988d9d014258ca138d46d0ac1086e1028dd90ac24e1c142815511ce385a102c2050c620004024829d0c6249e468d829b0616500a102c2050cd63842102ce110436081402a8868843711442b042058ac20814709829d01260a1410d88251176384431f93e71bed086e10d8d4f0122060429e82711ad6457c9ef915b1b3a4a046f442718436353c0489163030214f409a81bf28c2367210dc21b1b66217c40587f727d50996081941a84370814709821b10164764a6e910c843738446e38ab5225a22a4a6e925a840b08146e3828b055a211441c947f0dad08166e3856104ca37a42948273040a36747088d231c2e0a74318828b12c20ba413888b71072086c3814271851617e435a88ab1bee501470742058ac209946f4827303d2181c31883bf0782385c34a87570c5e2d1c6e38e11150a0a2c57e8af5040a34642ec8ab084cb15841dd83b91c2e348c6ce421f843e10e211ad5752a0908ce2988725272d087e7ec821f0a6508aea2482e7063a0b1a111c6c109a2087c83b8532843f1344a4a41fd8d8a181459e41f9a976374a0f6c7310e0d06260568879031102b644588a9051a462405641df8cde557a0aac5f102a9068e11c884a8317165c65d4189898246820bec45908b602e20aac6611155053638984c529d503b69a49530809b01344ca40e38cca197c6ee403f92920b146e9400fa81e47fc9644001807e00040074047830e088c076814d07ae087c0e6400f849a310a000c03f049a000487480f1001e011c56281110232155c5f99141183a3d14039857d11ea0944b5c8ae0808f00fc000800f008e067c55f4047807e000400780f121d2093408894bb228201cc4a089270d56241c5af8b671286253c44f88e5020a11c41f8804705b208ca007c0f128e60552000c03f0002003c08780e30222048c20f81638d06122c570410f96122ce42458b3e81c7015401f800f049a038c0b18557027e03cc5f9810f26b5058e01f824d0002038c08c8075001e2ccc2ad89a71686051408285f10cb223240cb857d143a14fc26093ad088a23dc95840e380aa003c0718557027e03cc9ad8107021f2024411860b036503ce1268ae709162652071c055001e00041268b331686010432c877f01c6) (ReplayFast.packedGroup 6 0x47f42ab8d4d16960324065c2091df20fe2064c08b14ea093454384a3005a296c12487b6809701bca6a804b018b11ec000404b80d201cc025944316a601bc0cf8049006647f4089404b80de53540cf847708f601e4024803323fa11ac03480730afa032424680c505b6055c050905d2b0a22fc9d1804b01960d040f2935e81970c2cb14404b80924174050803323fa025c02596910d724c4a062c06f29aa067c23d84770afa0324246847f009200cc8fe80cb012a060416f870b096e03f408580c501aa16440f08d5d16964a8494a830e819701bca6a819f08f615f4064829929aa067c0458477091a11ec2be847f0092093416f870b01961e540d286490ba9032e1ba83ed0ebd0326a6a847f08ee022c0198049049a43d49fe804f0816123c66a82df01ee5c94385809703ea192432885eb034901be0cf812700de251c06491e517e503260348073024e24340af86aa80df01bc5868127026e367a037c06f024e01a4039948314de1092037c12700d201cc3b0806f00d201cc09380c90aa6022c4ca8b5516ba032c3e8888120f6144c9a4964281e71b9c2dd40cb8dce2d545ae85bb024d0326093806900e61d841368b5d16aa327c21c934900df3ac43554069800a01a40378513024e2d545ae965c80d301bc00285130086049c5878b5516ba0d1c034914101e6439cb0a920f0b5609a40ff4069800a049c037851316aa2d742a9806921ce18e49a4920f161a4dec4e1813d07de2842034c0050aa60ee44ca806f0a26010c0938b0f16aa2d74573866500d20ff42cb85a70802032442291b50c261cb439984fd0abe15a43f840c98aa62654ad987d080d300142a9899515ce0ee4093846b08f62fcc4e181390fa201a442295b280d30a2c2f8883926c216c2002c06f068e5354126800500d23cb401a80c901960ee407f847b0246105c09e81ab035e084c1aa89ca842711cc23d853d0ac61fc49bd822304fe181477c81e3042506be07a841d0fc906aea6a819f08f609340d5830d05f645ac4d4811b04fe040c4f941ab9e5a5972091c04901c2097a07fd07f00d103d6aa085b6819741fc064824d089204f4a6a846b063211ec4d1802b020630dc405880710121fdc96a88230172000c04c800d110a13343dd84592741032601a824d29aa067c8a8916322b213dc27d82bd0196032417440cba2c613dc796956f0f3d0326126819f0d4203fc0d280130ac619b2034c06928962392034c24d0a8e13741dc846d089a535424a813d08f612845ce835507de020429e854f101655bcb0991ef08ea56cc572400580de01a400284a329aa11ac06484952912202489280010aae022ca078ae48193093415687bc800b01a4019804929aa11fc23b800522c6452c06480d10931001615694d508d6116c00280cb14ee2c142238b390e7219dc2ab82d08197012415680050772116c00094d501962d2c52d8a750cee01fc65180f510162024118828523b21fdc41180970302555c6a687b70cee47f42fb8efd230a165c39684610885032ea6a846b29122f244049125196a032c091865d2d2a01248fe8b4f155a155c95082f12539048e1dc94d508d6012407a86a7050a5ad449340cba9aa11ac12681a515a21974353400588b653542358049049a2a1c22487bb06321ce42ab8c9909ce00144498885190e47641428acb2d6a197467e406980de032c1a3819f00d2116c0bf824d068e0ab44684069806a3cb4024824d29aa0d1c0cf916322b205e4969914b00d2000409082890afa49e445f83c5240620dc949824f1a9a195a06bc081291200ac4e640cb8946128412685470002022c58b8ae480df0d1c0cf81e90246049c00094d5049a0124045806f024238d41e2827b1a36452c901845b02fe0d8a037c06f03d20004045824d068e032c141845b29aa013ca66819f0afa353452b8b2301a2129c4fc40cb849a1ef2037c19f0002022c12681e9068e01bc3de81aa80df00040cf81af0b0a1e04045803700920934a6a81e9068e0a0c19f806f0dc61f6c1e284b90242180c19a865302f628dc1a580cb004101be04581e9049a0d1c14180492ada067c01b94d505ca11fc1a1817b06b6035c8e5806e868701248e683352d6a480c35f9312867f0124ab68037049a0d1c19f41af80020124ab6819f006e09341a381af067f0f9491791b6835f067c000808b2d9a0934a6a81e9068e0cfc3b486e3078a1dec25c86b7024232741698a53050605ec52b8a51035e0d2a19fc19f01160934a6a81e9068e0b941a187bd068e067c52981e9050605ec19f43439a5e0cd219fc35b14a2295c0d7c0d7035e2722172c24d29aa07a41a38e35035605fc141835a83574b4ca7b4123833e048ca6a824d03564544a259163006213ec0438069068e07a4a6a8e35099e0cfc9de90608357535423d81aa85434dec9cf41ab849a0d1c0f494d51c6a09e41a181ab05ca04f42358049006e5b342038a7d13461eec9a482d90206298c00185970542205a203c47308f2022c1a381e91c6a09e41a1802d027a11ac040849b1016201c531882f25aa165c94880f90b350b961a3819f15320b9418c41ab827a06aa1a1c347033e26ec22482e585b20d0c1dc895315f106aea6a846b005a020440591d9105e1fdc203802d03560b9450541238d56479426687d102462b9c0f48347033e2fcc08c89c30dca04e416c802f161a))))) (q (q (q (ReplayFast.packedGroup 6 0xcb437f8b4c85cf18c42848bbb18be37ec7008dd50cce1bfc3b88699178d0b9614e910505ce0ba408584c11a460b7c21c809f0bde4f9c6c68445062a0bc4873846b028e0b946fd4147813e01d40a343158f1235ea178cdbd1b5e0f7c6d442e98aea3342173d10505be348c25f887705ca388c7128dfb088a1dc424285490a322264402907f062e027cb4b42e5a20a21dc6918d83083a380483f8daf0756370a16fc00505b7354c43b8c3e85ab1dc456742d1903a065c64e83a9012a5d0c14d42bd903a1c9464e42a180ee17e4ab5427ba3e64b340df925c84eb065c720881d012a0e9416a4039a7be00e404196f684d31e5439886730dfe1c142b7425fa97246120cdcda1083a366443b855a82371e340cd811a849f04d471c92c1127d08c68a28518842b1304b8c80ac8427522489394ec83ff4f6c89041e5ad3a15144e041af9b8a093450841ab8d260b120b7d65d075d03e602a804301f24b9a034c0690ab5026602d8118800b00fc1a381af0116000400280992e222e1a04cc1af0116000404c8b530c71026601f8347035e022c000916302de18b4a85846b22ca06ac034805b023202620d5c1af011600048b28658800b06bc045800122ca43a401f81ab04ea079402d8005117207fa0f2c03f068e06bc045800103ca458c0b781ab04ea18b4a8584f108d64594874811911b607d404c81ff81160b9c4c041ab835e022c00081e52a1611e4239916309f605bc8b290e9007e0d1c317862b0b4616ac8c795a703560d7a0f2c1af011600040ae84cd2dba40640f281f5aa8239ba0f2c1af01160004a258424835f4534a3b914a807f00f4672803e8357115c310846d0b8a41ec5ef403f80e606ac01f8ce30d2a114a0d5c03d247249e46308386807f452cb8881ab00e6456401e90e9019a095c3ca808508aa46b401f8e0b0b2a0eb43c741ab80e6456401e90e9019a095c3ca80852622122429c8e0b07d6176c22a94cf007e05e461587670582149c65b852b0c9d060e2508a0b0cb62812091c4650125046e1d680948227015433a410b840a385207fd7231555038616c84232931035e017823702024c6c97640a5807a0fe467f950b0b2e19742358ecd014903265d88bc50e364fca062c68b26e1030ea7294b324ed029621784de813300cc472894f02020b6421389f104de2212037d3af2a5d012e692961c806701bc02494d500d201cc0cf8033014a0314b6680c90096057ca828d9b0bde1be418682fb12aa26a407a811b265e040c09b89d1101612143fb80c315dd012e02480c9117e067c04580372d9a53542358deb02420a2465c8099139a2a642ab807f278a2f2440584bf140e1fdc0cb83292d6a282c22e8851050a45a4240804b094102660cf8cb901925354235802b01ae202c40388090fee4b544118099020602e400680e10302065c6a681b281c3022c53a8095050a4c0c3db4099833e32e406b8809224a208c40392d5005653546f5803708d60124a9781030aae39643ef8d5d0372379c04c809b03020e440c18021012a206c989885303d20c42025c6eb00950326064894f0092040c46985570c163572064c08b01c233da062c0c500020294019806f049a01a403980ff0216032409b8a05153219945058b8f078226b43ac932b0fe1032608580a501fe01bc00080c9018a0934019804900d201cc0898a05153219942f88a0b00fe2e3c40583c10fee030c3f8411380de00ac78e810329aa11ac126880710124b5441180b9283602643f987f08217029407f80c500020324919803300de53540348073022604dc0854113935228145788a0b269241ec63784a082170324000806f018a48cca6a810b18ba2d5c9a4937b082233e2085c103018a00cc0cf810b0dee0c3417d80f50fca046c2d989d6821701bc064800129aa031491993492a0903fe0378001018a032412680a500662a244d18103026e093401594d508d61eec040880b100e1fdc96a80b90132003422540c980de0934442806f014a01e4019831301fe040c06440ff806e01248ef80f91395032601594d508d6020440588070fee4b5405c8ab9120d031603791df00de00cc05281350002031403c907f29aa11ccb6686e709e204d412680f30872126c22640c5800200dc8ef81230b2e093406287bb15a61a2450585f1255903161268597018a30441ae8392818b0c64544888311e6268a052c06900e60294000956700de53540528001006e2a9421f80c516724d241508416818b01bc01b80a5000200cc303968b024619a2052c06f014a00dc024824d0922444a052c06900e651ac037808b2d9a00cca6a843f16722c1405280c508e611e49509505160d0316523824d0892106c4dd819f14ee0e249d6889323b2175a052c08b167201bc0348b050bee00cc4dd8103049a112421f81e9033e00dcb6694d508d60124a37956d1bd6048453b83890aae2c1c2698329032e5ad4241845d10a20a1424086eb009620ec41e912d25aa221c41188a9000612f4027941b0629013e2f08efc809717dc13093030666076405287f5042900ce037804900d201cc01991fd00964f7c21f804f00ce2c1a027c04b00de01a4039819f018a022c9ef94d508f629dc2ab8477049a09f4064857d148e013c9548668819301a403993df28862c1a062c0c529a9012e025806f29aa11ec000806f29aa11dc23d80490066) (q (ReplayFast.packedGroup 6 0x3c38c800f00762b146c5403b801e03640b49037029e361406c800f007649bca359037029e04d48af80872a7619546c48c851af64614457912509ca11c46ad40d9801e0a74a8c403b801e0a74a8c800f158a19348af80872a9205a481b82f1021604d4a9d8d8b007637c46b28cd71bca30a49d6403baa76356c6388d8c801f003ca3981ff0335003e1a1819b00660e1c18a903702f209d40078a9f0215003e0cd8033070e0d0c18a903702f209d401d829d001e2f44112835e801f0e1c0cd800f1c362c5c66b400f86860e1c238819b020600cc18a903702f200ec8ab8119053a003c5ff8cdd07720364112ca9f0969036666e85c11bfa12145098a0f02420cac06c89e1144228241a88a0c801f0d0c1c384710336040c2ab83150076046414e8371044a17040078485083a21648a98a20801f37940078dfe86e30d0c0cd8a9f00650c561a1838706e2066c01983151b7236cc6af8dad0aae11c40078dbb08062a7a1c3c19b22c6056c0ff43718686066c18a837128d636e46d98d5f1b7a04ec238867b0e624bec44991d9230a36a21b8c34329ee066c019827506c715fc228435f9ae235ac6b08d651ace09d403b85f72ad635b218ac31506b745941a1d24d03361144019433f9c36143408c8a410b823d946fe4315862a4f7c00281e908cd0c5600281e9053a53d20d0c73902820682125c28b04950bf688c966d2d690bae09f813b05d638da125d67712cd07f6263821f044607f412542b9898e486c432845d25e5092e9348d3b060a1e320e4cd350cf1021e930808683233be413e8386810f07240c880870496131c45384390e421e341828371002a0154144d1a707ed072604382b9000106460c88457053a0bf41444191832215c4a028199295607243c283ad24d507262b881912b9e5d0c1e894ab010e0c540e4829a86635c8c5664315a6a20054a02950907ed0a26a5581912e86021c14d424b810e00020e4c57103224db40438e490001021e0c89351002a015402883f7234e0d0c0e4835b049600148af9351002a0154998951907ee0a24b8d8deb00a2469ca558191010e451c29a91d3129a1b9c375923483930cfc18a408786b6458c0e381c926a2001400a93312a320fdc125915f0512021cb8d8e0b07f2082c101833086b7092c9a8805500364cc48ee835b06c614e4093835f271e15321afc08b19ce0d7c18c844919920b2c4d1435f924e2c1c07d802511960d7c6a0438786ea291412b81f1156228ec6644363a6a2014402a81910b690d6e19f835a86bf19ec19a435d966e10842e2435ba3ba092c093935100aa4d4c6d843438ae24cfa19fc4030a710cd62fb95f88497229c2b58c75098e4d440288055032249a48d386b30496465c27e43338d8a028ca2f425f8e62097a07dcb07016603ec4e64315982a236a0f8c79506720dd455841d78852209a09cc1391db604f472141398272050c73340d78bee075a005c2370202009c09b96971016201c41787fd25aa018c06b800b08d6535c0f842f18076450411242eda1c60bb42148e1e85db287c6949402850f157c01981b712e907fe019819f18d601544648d1b28da2d620d0d487086633fa05cc0330172239c6be40b98066362414e93e71951026e04d8d8b0066068491d8d84813706846c2809f17aa2f6433b807f1016201c8ec91ef0fee4b5411f81ff0f2a35ec2fb910b230a4cd42cb8d7923ae429c2358d5b0056040c05c8003001a026c883912f050e2284a9441ff9b1e0f0404f807f101647bcb7982391af207fc6c681a11b0a2f6c5eb965c83ff19dc5c78d7a834307fc6c586ef0342363a0ffc0332912202c8f788bb03fe363433582ed1af20bc4215953b1af63bdc5c7959d2ae2363c1d98d7f0ede1a542b6931685db41ec6bd41ffa912202c8f78079053a448425f82f11af208e417696f30b2e363c0ff8c0f18c50bc640c88c085db08e48e08d7a8343155c33b9489101647640d08d8d05da442c6bd42ed80661a3ca448809224a136c04f8bdb17ae165c2ce8d790086475c2358bc9278a139c6c384bf0e5a1e042b684391fae1f9c6908f688343027c55b8cbb29ba35e20cec90d125e039e24281031acd015e63082c70336001402a947920fe55049fe805723ca114c0d486990d2a039c65783f508f211cc9a481f522ee123ca8284cb0a5e13c427782f914d6025c17681a1294e140a073c61501cd015e630954127fa067421c84530bfa17fc0d4861516f60fd422e8056833b31849fe9479058e10dc23180e707ea0fe40208057891e37ac02b40e7aa82168c68c80570b7e334c471830301ce0672174c12107610b9e70c8bc91c210b1e1638d230a720b7e70c887718710b1e69188770a120b1ca9293a7002a0ba416f84532a4a042c0c38095274e014c00d8d230d320b9c5e98e8b05350ba634585fb22422cb49b584d507fa189c3d788c316610b1e88292a310ee348c16382df02162f4c17384550a7a085c26087352b16224c445889710f2364422287710a3212143df8dfa85cf1a6432e82170a7e1cd4ac58893112e0b9c6f08e2307761f12173c7710f82308a172d16709f90b1e17282c729fe44146f042c78c620b942848d230e4621dc16385090b8212146178631131209b434c85c3164a2cac3198b26858f21dc31885091a461c8c7008dd505ce1dc44c4826d07ae1a641638dfb04b2) (ReplayFast.packedGroup 6 0x25ba05cc0b902cf01a40cd94ff006504c63d4867e819b2c4c57a839f1e9656f205cc03b00d2066c63080b902d2015c007907f1a8636f415b8dba817301a40cd923b006501a6163805720fe144a02bc0690262502403481310d2a015c0f4800f02ce00ec63080b91bda37c43358279019902e60fc80b900d2059c630810b005a00ec0e08081100621e440681311a46066c0f4825700ea1a543ab82131b9e37246e584450982151411c866b11f644d443e82850bde18dc3f7862728a22b8a109c1f9017201a40b38c61021600ec0e081311a46066c3c48e1d1c462f248c48d9483f301a4098869500ae07a40078d531a9231843ab821303f209b47c083d92c76262475d85ff04b20cb47a841f9801e31846ab81f91a89084e0078069026235146308d571aa615b472481f9a0f600ea098c069026207e4007946d0a4907e603494ff001e04c46ac8d5118c2355c0fc803a826301a4137822b010e02e41098131049e066c13d969682bb066c01d815d044908ae05c82130262059c01d81c10f1218c40f482570e4637446e48dcb0ee208e44af421380d209bc01680b900d207a414e8c610216388c7158a970382020440591ef058e5bcc0cd41c1827e08ac0cd40b980d2015c0f4800f0172066c6308167007607046ab8e231be22a5c016923b1c565bcc42288050102027c09b83671ae50706034923b03d2059c12b803b00d2318405c819b00ae07040d4821304e20a3c30a861705420aec6e08dcb17ca32c411c8d610232040c4f142bb875641ec3c48e19026a218a150ce2520f63742147c02d2a0a027c040827b8f12202c8f7827b07823742138c19b007618640ae82252a0a027a109c1c102ce00ec0078d5904e218641094271801e015c6a4816703d20f1c5e781c10352095c01d80b9033609c430a8cb11a4e04644f14271801e3564109d37b1aa207e61d58d448383114c03440cd83d2095c0668ab082cf53fc03440b9858e01a602b800f024e2c345aa803316ba01cc0cd91e5138601a405981872b8a0cf400b80a7209d01a6019819b00ae01cc093808b132a22045ae8b5500d209b460b803a80d3021c0d7876102d6022c64f843b0a0a0a1c90394e502cd015e02b80691102049c138834703d247944e186ab2b8a054cb9084cd002e343c2c34057a9fe09c4163819b027a3184016834703d2003c01d82570772020440591ef105e07e402b8213180a302470e8e23152e5bcc1578e2b0cba02e42fe82791b9e16f40e0933a81730b1c05c819a842709c401682c7033604f401d8081101647bc1dc828e817302e4085857321ee03cc1bd40b9827a084c39692a7017107e6138802d058e066c09e803b0102202c8f783b903f20a3e3c4827b880a372a0fcc271005a0b1c0cd813d00760204405882f23de0ee40f4825718c20d1c0078c051812388c54b82af03f219742b682791b9e2aac809933b08de155c21c85971ae6042c23e96ae84e3003c5868c6129fe003c6ab8d53058e066c1a381e90076095c1e383b90cd609ec6a8827103f30fac55381f9044909ee0078d531aae00ec33583c704ae0b1c28480571a9616cc13d86951ab21c8c1f582d484f72ac45648ae328a2170c7ad82f7060646ba138c69504f22ac2137d4ff007508ae6308135013e061c9d380952e86006cabe812a844b00ec63084530c32188c115826f033609c470e8e230aa210e411281ff099a15fa112c22504eb4b9c12b427180763184115826f001e09c413a8d5084e300ec630822b04de09c470c82758ee21c8c4cf948d127909c6115803b18c209bc0cd816904e2042c2ae9489101647bc44b96f3010a1dc42f687c284e3114c30c819b2a0a07fa137c1691c56003c6ac8b8f1ba108ae22980870336186488c81fe844b0894a468b7d0bca2b1a112ca430bca29fa0b4c1691c4a19ac715415d87825074712815d1c5507e6043819b026a34dc085813f0113003c043819b0276022469e41698cde1a04711415d84e6374483d8dbc829f1c6c41f40d99aea35cc1da8d60814b1f64a6682708113003c09a92c11a7d02166e483b51c3d020e3bc8195074a025201dc55327ce308a007c00f010a020c01d80051bbd020e042800515cd00ee01d80832282029401f911f18ca1a648f9826f259a09ec1a3810b299e145c0ae822b002a439404483e90121029601d80851c2656846c5403b89b6049c8a08083010a003c00284572296458c6dc8c011ae209ac1c0803b191a0b640528e270d2623b415d84550d8606fc2bf81190a1a4d9c4b240a58c62021426d8127010600146b891411b72003c8a5826b00760b646468d8b158a3d1419f4085801e181c1ad81272296036408580852282020c135803b0e7202940cd8abf1a2a03c41af814f02d237ec6e582a11c3105a62f887390cbe183c90088ad2bd237244159572829f36ec6e788f11c4502961ad80d90216003c8a5808504d600ec39c8087158a0a3c6c4953b1b1a19342f8865f0c1e22a4b8c8d80810b0d6c06c810b007a049c0428135001e37842f8814f1bb613040b4819b03f21ce40524169801e053c6ed80d91bc217c41ad810b007a02142a28d7d02b6521c01d40d986b6049c00780d90cba1a4c34793e71baa37646df8cc900ee17dc398860f1152536c6ed814f810e066c13a81fe81b30d6c22981268113022427c8b0a80773dfc6e9400f800a))) (q (ReplayFast.packedGroup 6 0x10e4277879a8137012c43b804f08d64a8c61c8011184e32f460d8aff0b2e1674a6e83f90082357a044c04b0076376c5e48dd880d3012c0088e1b1792384a02bc67b2ab1013e0078525001e21dc586404b801e021c0cd803300962f340278d4f0ace015cab78057010e066c019800f0096013c6a7856724ee354c04d8d5929a252cc2b186ff0232349c5134057801e012c0278d4f00ae57fc69f40578096003c02b80f91881015e007803b0096351c2168d56809f003c02580870336155c04484db0076351c05680330a12354c33b80571ab215b420189b1126201a44da87370e723524168804f015602e44cb83bf013a26cca4f87cd12fe26dc16e851f0e2d02e61b9896c813b003c0258d530df6021c0cd84db011200cc02b8d590ada155c01d8403015a351c33b89b100d20ecc3f5800f009600ec20e8d4b119214c408940699262021c28487d50fba1f244d98997193a26dc38086fd0772013c0bd80ab06da0df44c3897f072e147c16e4057801e00ec0258d47015a354c33b808703361cc437f95ab11d646d4ae1404f82ee046469389d28097012c043819b006621dc61380ad010e066c034804b0066013c201805710ee1bbc6104069810e066c019804b009e100c02b887700762fb202bc0ad010e066c01d8e468097013c043819b0066159c0258057089d012e0278087033600cc9bd86010136030c2638567002201a40d48645009614cc69d82b9234e07240b881190ace49dc1bf84ac8137021c0cd86f10065013e01d80ad009e378407185f11bba021c0cd809b1ac604dcb3288b529ba36aa04dd1e5010e066c01d804f1bc202b4071810b0aae1b1c04380b90335013e043819b01360274711804f0173510c0ff404f810e066c6b98d09265e04dc4058807101247644438823283638ac0ff8087033600cc2b680ad2d6244645dc84830bde042c2ab8471009e12f204ec087033607fc0568087033602e455b86650be2026c1a3803301b6202c403880923b247bc45d92d5224a183c306823f0e5a1b4c2cc911901ce042c3979443027a00ac09f85571cb211c408184e1059a02743ef842b059218ec1c7413d815a17c430685970022357c68591d681cf159cb0340db810e066c019948900fe042c09a856717725ac41198c9c8173026c05c88b3101a4cbc6c494431add02e6043819b03fe02b433285f10c1e026c1a380870336510c6b7932f026e202c3fb8dcb171e092c3c4938d0e060efc1db94af03ba20d4121409b810e066c05680330172533c32e937b0bde026c1dc813d194601fc40591d923de18342f28e232b66372a04dc0b9010e066c019803b26f617bc00894cf0d3e19740568ded1be22adc6d680db11662034997809b2bfe359206dc0ad01a7537430640b9810e066c056810b2c62522440591d923de02e46f68df11976165c9738782817302b4043819b25920ee4711867707461794ae640ad802202b402a947905fa362a056c0111979015e8d9947927fa4e6c321950111c5012e17c83050612331c29b403b802200ec710801100762b9c20e88771bf900ee02b812710ee015c093803b298a042a01dc04b015a00ec05c80e701b6301c6018dff2c1e00b406940e7815a003c6ab80db80ae531409340b980ae049c4c4800f026a02e45e78bcd1aae0a54753809500a2039c0cd81410276352469e8d3f06820f4c17081ab23aa036a073c295012a003c0c38d3e8173015c093829d08ae04fc04f81450336531460480471ae500ee01d804b098202b402b81270086531422983f91bfe19742cb83f108824c52025c0ad00ae049c02594c51c3902b60258ccd001e310402b8127088a08142f880b91bf6197c229869b1c021dc4056818910f6060491e8640817301d420e8057024e081422982150d36389202bc0e7052a02e400880570d3a114407382950172004402b869d02ba00ec15a82b10cba012c58094ad050a059c7128e1902aa2c5445b872d27b1059e2ba94ad10ee47942e08119083a0e1470084f516290576073805705620a5405c8e2b1c461bfc4b880b91601039e02b815d033600cc34993871b224e1c0258ccd270e02e410b815d033600cc9c3805701ce37ec3b8804b01721a4c391809300a200542428493194e2ebc8f284bb0232288a073c15d03361dc402580b90066015c9c386930e46024c02880150dfe124c6538baf23ca04640738a3482bb023c95186aa817358d401980b90335015e22980330336015c05cc1cf0d55015e02580571d5623b414a84911296163a02bc4530066066c02b93812e421aaa02bc4530066066c5aa8057079a1aaa02bc3f108a60a1c4ca8661009628443b884450be200cc0cd800f161a01d429e8485046212fc3558153030e023c0c28247295a2eb2025c087033600cc02b8877009501a6043819b299e00ca02bc08703365314019404b88a6004402b803b197a1a6c32e810b0096003c5db865d00d210747124069810e093c12f404b810e066c0078d4b1bfe380417583350552012a02bd63500ad00ee01d8e0280af533c2b3869303f900ee43b87d08023004402b907f1b51004683f8169017201a40cd803300ae003c6a18db318c204fc6dd8167007652240ae880b10061fdc3818011253650246da416980d2066c01994ff20fe015c034819b006631846dd80b91b66003c6a1803b1dee0c5c6de866b0d2a) (q (ReplayFast.packedGroup 6 0x21600b80ab009e001c025803b0022003c6ed8e1d013e54940cd8119010a040c4888bb904fd027e025803b1bb6004470d80171c3a19942f8804f1b92000c0598789116a35a46da4017800e022400b809f009e00ac0558007009600ec0cf8137010204644048823014207fc9f385c10a96040c0ce81b90147057ca0e40a18096099470f4017813e013c001804b007600446ed8ddf1b7e332400b819b026e01ec081880b101247643fb88231afa133464d87b10302165c8b491d71b55027e378800681372ee4929407f830e104a034c0032e11008ea8285ef0006008c459880d1c7a01f2011d4d70c19005e9518007801e2c3400389c3005600ec008855315ce012c20d80030fa2005c8eb81b4802f000c093803b002200cc0cd80170aee0a1c0078b0d15ce001c4e185530096106c3e885f71d0e01cc0b58be716ba2d542cb8191116a02cc05395c4800f049c00880330336005c2bb8007132a00ec5ae8b550006003c970804102ca2f9c0c880a319665c6a00bc003024e00cc00b819a800f049c019819b0006001c00bd3690d55001e355804b1422049c0088033033615dc1438771007618c4351800f161a154c573841b0006479426695fd02a6270c86b85051eae2d241b580728007012c01d801100d201fc003809b013e0ffc001803315ce28444ca841b033617c4a66848508f6270c01586ab2bfa435c4a285770d4659bc143400380d2004400180171b9a389a00bc0030bde001c03485f12a0a3632001c00708f6027c04d807509b601fc034846b0096004400b8e1b1c3a35b495186650056066c09b810300f6482c45a8803100e202436985972e324b5441192e702fa000ca0d8db505b2053200bc0170096027c1ff8007299a11ec00892a3090a0464286891a802f001c03f8069002e1974332867b0a2e38aa00bc04b013e0ffc00394cd08f601a400b92a3090a066c08c8d091235005e0038089013601fc003847b002e165c30688a9116644b4406932f156a358200bc09b0096027c1ff94cd00ea00ec008800f25ce0fe400b802300fa200cb8c81ff01420a0c242896a814301fc04d804b013e0ffc00394cd08f601a401d8011001e057c5dc876d01b209f49f8813714be144452a409f8136001c03f8069009600ec008800f014237f46fc8dff0cca17c404f819b08f604646b3854b026e040c1aa88b51bca165c0ff815f25ce09f44e4409f8142027c9c040a1800e11cc034804b007601549fe848f01ee1ac204dc00f161a001c04d8088813f4a8c003409b8096003c6a8854b033e01a40038bcd007611ec2398d270232026c6a593fd091e0be41848d3f25ee2b6204dc007001e2c340348d57009635441ff8485299a286c2b98d590e461dc45114007800e049c00782da800f01a40858007027e027c0cd80a10076026a050c10b027e066c04f813500762b549d381870036014ca3d400780d2042c235804b0022001c70d8f87112a2034b4b8db917762992003c0690216049c2358007010220248928f8700960b7a003c0a100d2042c03a81270096001c16f85f108d611149a740a180d2049c43b8d9081372cc49d38187263101fe034846b009600ec0088ddb1bbe37842f8844500fe042c056803b041e003c6a38be9013604d409f91f70292066c05080411ba64e9c0c38e8b00a21f2cb4840ad809600ec6ed84450022377c2f8800f1a8e027c04dc00f0076351c03a804b1bb64d3c0038c7a80ff00ec2a9807f01134a8c0cd407f807611ec6b1855300d237840078d470096376c0cf8103026e046403f857309ee1c8c4ee8cc880ff11ec0cf8119001e00ec6a38d63026e040c0258ddb0a9600444e984fb03fe581c929406988d6012c01d804f0136066c0348ddb17d2083c2a5807f08f6366c5608abb0232333c6b1810313a501fe044819a80d301a403f809b08f604640cd804f009600445ff8c011c3635c42868ac11576152c04ec13713a501fe034847b0136013c01d807f05e60bfc5fd8be317a2096c33b96e112ae231203fc09b033607fc0348d9b2a822fba034c09b0336013c235804b00d20b9c33b809d179202e403f880b23b2442c6e3407f88d6013c04d819b00960b9c0348677013a2f245fb8bf500764cbc03e807f10be35ac0118c972c6236cc5cb90750b4e02b205cc09b0336013c235804b05ce01a42ce94dd1b6502b6b9481e31c6502760cd80690096383c46094890866202c99a91d901a636d204dc04f01362d745aa8127013a597423d8b9d0a260044573888104921f4204dc09b013b012c01d85531bb62fa4107971b05f2429493794e51bba21dc66486ff087a375204dd26f10ee004404d8e291c4a19dc04e95251b1d02766058c0d2e360be4700804b1c3e4e3c248804f08d6385c60d8d751ba2012c70f84c108820fc46068c0b002238a42fb9315028e2e24725409b8022026c33d8c851c41026e0258877299a4e3c3c794e5009e11ac008809b2712115404e8e1b1c1e386413487a708fe35b204ec53d0022027437f80c9178e2ea43968b910a2a070c550409d802238846fd8e111b960fc422084c103d9026e0258877299a4e3c3c794e5002206a404e809b1c4237ec70c83f1088212140568e1109821cc43838dca815b2ff402795250aea11ec5608c351add0276027804b0a7a15542a4821b17f2549423d847908e62b046b692a10166) (ReplayFast.packedGroup 6 0x44459989a701e22c2400f86c9050a133421c85ef00aa4cbc40587f724aa44bc28581d900861484010401f8206005c007811101e22c248f2808516662bb414e845701d2238c0ca80b7049a000c4d3802715da0d4c0398b75003e2d0c34b85590d92212c285808105b2076c11e9194803f007c8eb818b1095005e081800f049a000c64584cd087218041268103001e479408c829d08ae1a4414a92dd1b3603a41e1808b003614f4042800317e603f408584932cba005c234828100e62dd495094250ea62024500882303720ecc1ab82bf289227c2085c05511c622fc0c0835300e62dd40d99191284903f6007824d07860d6205bd0a527f902761268003020e043c08c809d0111011e1468ad0803f02dc285401b81fa040c042800f049a006c0ac815f023201cc00f80471192049406c824d0232000c645829d08ae011c4c49541079e09340018107123a246448b854b069a0a34491875515a1011e1268003022202f4083854b1239007e14e800f08ae022c14a86910922036496e8095079e0654023401b8206021414e8457049a006c0c9801f052a1a447538eab0922170496e80f70682012e8ea832d096d007e266801b0326021400f898900aa08bc4c28438803f003c0c98103010a093400192a5022202f4083854b123a047c1978af680371334042800f11921db4097801b003e3a9c02580bc8207003c0c383e311da00040a9857703a503f69da838281ef014c90940e985f20c140c98cc281c70d0466140db9096142c01d86c881a75ae407a40c9832e025414a82bc801f239c0074047858a0b0c1228280803b011c00e89eb0bbe28aa05dcf051d26428c60d909a808f28bc4f685cd145900762e385d313d1003ea6280e308a60324042879129fe003c00e80470d5a1adc3b180bb01d21704126800301ee036a05dc187012a0ad437980ba808f03644c48453035203241878085003a170400780e30f2253fc1268003008e03dc06d93a707ba00540698ec50ed2329c05d40d38192093400194ff010a1e4422980e3001e00742e0804701ee036c0c393a7003615241ee80fd01a6135c04a82b1002a0c840e3812b1266551c9f983f681fb061c03f81d50ed239943a640db8a9215fc6cb8771083e036c7db86ff2d1d036e07e85490ee22e9c20f80db1212242c24e84351f6503de1268003033e15fc214854901ee543485640f78b82093400196471b2503a61268cbf0005011e00e824d0006021465f401d810a03644c4801c801f021406c8989001e007648096ec801f021407189890b8603dc007801d033e0d8a00ec5c1003a3a645628fbc803b00745628102803b0bb4242857f1fa63f8429f8ba0801f038c04280f7049a000c06487910b82003c20f824d0006009422989890b86038c0d4865d01b253fc0648d01214242cc7de90af061e1c3c9d3804707ba338c00d8015003a3c2c0a88ec501d2051473289aa801f0bb40cf841f0afe4284287813f001d03de12681130005038e04280d929fe2624a82961b01c6042c07b4113883e42d2085c055269a1052081c41d1d7103de126800301cf107c21490ae81c7549426d80c9010a1e44126800310ee001c6c98cbf10ee000c3b8841f1f6e041c43b89251a0e046206dc7712c8e28a40838fb881b301440c9809081a704cc0e2966a81930a440ca8094818716ac12b40b9810e02140bb40ad8016458c042808702f2002c1a3803f28d6119a055c91f12320a94487400b810e002c05580c3017202b2055c0ab0231030e0438085120502e608381051c5d002e042800a815b02ac001400b8016021c32c40a790ee3252005c079010e002c04281770156000c09f808700b6041c913400b80164b4c3748c26801701e4043820d02ee029c081800b049a489a005c00b1982500c8e2400b801602ae01b8f8c8017000c21480a71a3a309c02a840f0016271c1d740a7988e500c6888002814727f44ef8a0113e6280c4f1839b0e221eccb91840881430664934409f9612111c04dc42900650216042952700a20154043809b09a6000419491a71111026e0cb80952a4e014400a84d3003604cc02a8439038a0a243274085903a224409480848113269c54c848b140902163f9815f032e134c041813280d301e402d836e809f477c008404ba1ae143a01dc59d29e234c2011c13f00b9004620f8002801f060402e40078852000e0348007009e00446b5800310164cba001c04f000e00446b5802b001e371c2fb803b1bb2000c8ec80231b66475c6818e10804700ec0118dd88023013c007803b0022358c6b0804b1abe00b41248d6e8097000c8794011809e012c0088c1b1b9100460278f2710164764015800f0006012c01d85f70022376c0428db523ae340c70c4085809600ec6ed80238006535cabc40119836013a007c007009e012c0088e1b1c26306c6b84007801e001c034804f1ab6008c01d8d630cee35ba00bceb102be1d3c23480a7254a1db2007c011000e47946b84007800e003c0ff8088801f0214027802b0156001c01d80112a4a066c08c8137001e377c0409191013d003e02780072a4a066c09b80ab0232021400b802b000600ec008800f0102202c8ec80a11bc2152c081809b1992587cacb96ab1ba5026e2b9809a8143013c01580072a4a066c09b80811012208c0558119010a027e2a58103123a06e448685730145)))) (q (q (ReplayFast.packedGroup 6 0x4641d789ef07e6034e25789e4819300a4422884710524862061c80b2936201a053c1071bdd01ae007885f00f63b7200ec00f00d600748b28ac522be458c002808708a2114ca858579037e0ba4588869e803b013c001801d10ee1492050c0a10b8101ae02780a7000500e6228800b0dce114c808843909d2117c002917300d6136401c80ac80d7003c8b1914b000a5592027c049299600dc035806c803b013c00e800f010e016c00588770b824a8c06485ab0186348cb9189511ca212944ad40c990ee016c0058597197a309c22892230af2202ca7080e6803b00745a8804f001616acb918c9500aa165c21483171bde43fc06981d91875007606a804f01923254303800b0b2e51e42dc801d1f060c5cb8480d31bdd03560648429192a320406887290cb10346021954127fa314c0b740c98016165c02788a51fbe108400e8fba809f21dc00789c4803b4ff4012800b0b2e19dc03e880b226e47641428efd11c617bc9f7400ba5ce114c007801d23be095c00588770192114400183f501a2539402740d1801e095c06480030fc2013e2e58be0803b003c8ef8257001621dc0648451009e00741fa85cb0fc2539200ec00f009e477c001972304ae002c43b80c908a2173c0688d1b01260a6c17b925f0e1a4b842bc8119003a1034335883081a3003c00588770192173c228801500a60ff492f86df05ea0a6c4a440c9abd6170c0298092809f003c8ef80032e46095c43b8317009e03247db8107121e0464075811f214e4b848ae80d10642426c749813f0ea103260058877215a114404385790e46428c65090ae817f003c00295188147003cb91833120ad018602982210125002e228914d229e018400581bf258e0242005c061001613dc1fa400b801e477c13a806102fe05dc0d6800b0afe1a3c8ef81190c62000c05f8add293e1f5c3e780c9024a0da410880d501a6028a06ac00f0232000c06a93dd0662278a06ac00f00061504280867712510326007817f15ba527c2bf87d718b102fe8ef811900c2002c2bf868f02fe06b43ca863100060fe4007804304fa4f5c18b80d313c627fc4fd89fd2e4608ec06a406187ea453c05f80c90bf61a3c005806081ab1b3c3764061801e15e48ef81190ae6000c973827d04ae018438f8cef27ae2b7419187d707150326007846b017e15cc34785790016477c21c845f25ce0fe402087af280e120436e80c904ae4f5c05e40c987f20104973868f23be003c08c800304ae4f5c67780c901a7041c0828ed4819327544ec860913b502fe005845307f20fd400a80410126191c21c84e9024215fc9d383b08017453405f914f0ace002a05fd14d07f20fd42278041035255bc00540bd9fba436c75a8bc921c1018651e8061139102de007827c80d7003cb66803700923e6c8ef94d505f60c2c035911303ee035456d40b18f3209da04ed3fd28f24e1c464852f0459003e007809d049a25ca04ec877001e093400180d308523d8a044c567098e087a023ca5d177e393c548401785f2495a007c017001e5c8405f4017816e032426680b1001e02740398017053a115c126800323ca011c0fa90e7017a02244258b09134e142c3648025047a076c16c81ef105e202c6524089a1ce000c06d80270111036e0398003137612845058af1284a202c41794d72c49022603980db088e12540448b0481b701cc1de94251012208c1f040bd92ea209c57d86e1135a14ec0128089847a0382023c055008e0a54b5a829d001e115caa080e90192366c8f284cd013a005c1268583023242a469a94b3092d011e06491e50162005c007824d00061a7405e808901c602142c18119008e15240828a248193003c156809d002e1da400780730192036c5568a750e6a4912064c017001e14f406482a681b7003c00b8585001e005c04e807314b2416a058c00f013a01cc00b824d00060014562914b04ce5684a3980f11e8a32343b48581054e037c52c8b6b120a02c412880da81bf2ab45728a7515321cd4706409d813a037c753815b04d6516206fc0f7001e037c09640f79d560276007809d276a0002076c0ed1531037e00780bf1d56037a076c9ad140e5d244e640db92ea212c33980da81bf01e404ec017001e03b40af808501ee061c07e869d017a011c07185830a920ddc5ab8b330dfe027406f8bb081fb003c07b818701da021400b8b7881ef03b40af877281db003c00040e3ac422d6c3338aea81a7093400840bd802e003c4ba80bd131d01be012806e817b122c55640b7801e02fa011c1810045012e5f98360804710a400fca5b088e008c425401b9a9a256429f8a1c802f0a740078457002e0004348829525ba03a408180850afa09347538eab11da124407b92a5032a012c0714017801e006c2668103053a115c126800323ca046400f80170d2e04c405b80d309ee07d40768e3505ae01cc5f88c90802f5684007824d23ca007c5f98103002e006c001810f083e058c05e92f907f6232205ec53d00e609340018079284a2dd4404841f104606cc0c088c902c502de26687550a0a04d400794f300e6006c34b8131000a007c12691e5000602dc4dd8b05092a345c16c81db088e08f421181ee816f003c039824d23ca007c5f98017003614f42668085000642144048823083e06cc0c088c9017a0b5c3d18f8f04c617e4341401f801e479400b8103010a) (q (ReplayFast.packedGroup 6 0x5b340054029a29a01cc8af80290252051c0a885572922042a014c59700e6457c0018c8b0006316c001805f191d00460cd8108801b0044006841f006500760db8003004a021c0d2920a802306dc008400d8022003458480159096535423d800101162d0c63c8aed12b2005428586c90bee04a433b86d100e6019c32c401581162d0c094802d04921b22006caed18f2107c0019151001700140c58000800f002c0028877000e0074027803908a61144a35865d0a7a49346138cbd03420592005c04f0006001c006887701c2108406d4007800e015c0278003002a5c8c074800d003a002c6188c3300d63a4ca3c93fd0b1200a424391e1029e45cc7638f8324ee2dec06a4029a7fa51e40838317005230c4b91859700ea39d46448eb70d1624ac72940758b1203bc7638f8319aa034c4f74057802a00e601e803907ed005602780030852015c00a887728e6013c001841f1ec5015e00a8057001616ac2d3801d009e000c006859718623ad46198ea900be3a1483a8e5280bf155c0a0873904323c1c410401580ae002c2d5801d001a005402f8e3f1d6a2c5c754405f801616ac1a38859003a067c02780032296458c10581790106133c1d081632dbd00560278003002a51ac43b805e80d7013c0084057809e000c00691e501a2015c1f380d1009e000ca35805f883e418a02bc01d033e013c8f281190006041c021800b068e0ee400a914b25fa246410590e50242245448b851706a21f74491401581a2013c00183e7001b00348f2805f0016015c0278003002a5c8c2d5800d0482165c68e90db114a437420f909b0e523de202fc00b00ae013c00180152e4616ac2d385ad001a0904020801d004a165c09f9359083e332c02e880b054a06048ec806b28f2314cb8488e308d65be468c966d129a017a035d0ab2216409202fc4db00f2067c05e94e31181005600380a7001b013c0018429001600342d585a70086013c0018025002a034402f856726f6131c11185ef2436107c8558cf300fa4d1c880841880bf0034068801d009e000c02f813714d1017e0278003004a0204006801501a2007402780031012208c20f810321463c1481d83ef215e418c5dc8f62802b0034027800300f20344056841f017500360068057009e05a40019723000e04c40568c1b0309003602b804f00065c8c0038133001600342d485a308ae100421c861508a50036027800308520074027800300ae5c8c03588091046201c96a880b105e4764401800b026200342358f830b1604f4a82911902d201bc0c2400d87ee005403d8057009e000cb91800b0b2e007418b8101109a059409b802500ea017c0f5800d03e604f405780a3083e040a051c057003a013c001800b28f21ba42c48185253e01bc758816680f7013c00180570146007408081372e46002c2cb843107e2184445a81030e5a1974a3c844f1d8e14f40d981b903020ecc3d980970d1a057a02bc01d009e000c012800b0b2e015c0898007026204dc080807b100e1ff496a806300124bb423583f70086030c18b40d181a203e2089c00700ae029e05391e50225029e0208457003a013c001800b027e107c02e810303020154a3c83f7265a025c23586e72cda3464b7c806f129a053202bc0a723ca002c0278003003a029c00381c70b2e015c18b81231e3e312462588a52cba3c8202bc00b009e000c00e80a7000e071c2cb8b831e3e229402b8f210de23c8a0e3c5970b56168c2d4831717063124625840101e610e430d91212c8a3bb479081350f11071699e87550a0d039e2639610814f001c00580e70b56007402780030b2e029c18b40e7838a039c02780030852436c78f80ad183643820e2c0e7003a013c001800b0b2e001c69590db1a5a041c20f8ccb1bde42ac1dc831700aa4cb466e90751f11039e00e804f0006002c2cb9223114a015c40387fd038a10a4020801d009e000c012800b0b2e041c20f8def00c60c5c02283f708d6071c84d80e7215a01bc20190a2838f01041fb847723fa002c2d3801d009e000c083954128f24ff45bd81c70dd208247c541c799aa3a24205820703f6278a0e2c04f0006002c2cb88a5003a048c0038f21020e107c6f78f0501a20c5a003c04f000d048e02780032446201c96a87fd003a00940058597026e04045c1806300124bb423583f7008630f202bd2232266015a007c00f02450706007841a819b003c06641bf801e40220dec00f03e106d6007831c835b003c3f841ab801e33f2026c00f009906960078e06833b003c6eb4109801e04220cdc00f1339066600795bc832f003c0de4195801e3d6a0c9c00f034906460078338818f003c063418b801e0b4a0c4c00f066d06160078ff082fb003c8bf417b801e4b3a0bbc00f222105c60078a6a82df003c7224169801e3dea0b3c00f137105960078dd282c7003c917415f801e33220aec00f2bcd056600792f682ab003ca464151801e0c620a6c00f20a905260078374828f003c543413d801e3d32099c00f198904c60078ef2825b003c350412b801e1a8a094c00f1301049e007829a8243003c1f5411f801e220a089c00f20a50446007827e821f003c13c410b801e1eea081c00f208503f600785dc81ef003c12a40f1801e096a075c00f04a503a6007825681c3003c73b40df801e112206dc00f1cf903569fe801d009e000c083819f0016) (ReplayFast.packedGroup 6 0xf4275912109f21d5404793890872186c090861f022a58b400c408f8eb61d543b284eb09f213d42c1800521ce448403c808f006e020c02683fd0ee218945a4408f80f252cc00b80e92e4606f43428ae9149223340e18b99025e02ba01ec4eb22421d54043856726f6031c03c861f019900663ad875518c61c8c04b801909f213ec01e808f022a02f410880cf0959023e04b809b0125006604b809b0eaa318c3ad874b011e02fc049811502b2006205fc723007a114c2c14019a61602f410880e5111a30b400c81e1024e0374b2c830710e902f611080f08137014c024939111d20c7c078408fa712002c039808f069630b418f811511d2024a04bc75518c61c8c314875b012e4e24005807305de026c1a5808fa2f2445c047409ba71201cc00b815309f213ecad3803d069203a4b918118812f1d546318723012e026c3d0803d02be03fcb9180bd09f6046205ec75519c64dac31484ff017a0d2c16794b710de0bec23e40bd8eaa338c0af9179222e08d41d38139053d026e3aa80070b05025e0748049023d00f63d08455050d00c6039801707762cfc00681df148d00be018922c803714bc34340118cf607b2004c0070012006c05f804f0a1600bc3648011002e0924425401b807a0024003801b0002459497e86588037002400d80870097021432c401b8012001c00d916515da31e4b2e401b800e004404f80090096013c36489590036320ca3580728097001c0088ac5297601cc025894311a6027c46c853f19050046004800706762d0a004c0070012316c0194009800e002404d877c8013001c0998009006603a400b9723033e002c04c897c8013001c019801101f604cc2fb81310f2a00f40658193013e06a409e80090052215c04b83fd0b5a02f4835897a817b01cc9008a5b153625ea04bc97b20d6366c039920114b5002604f85f70066005c0048073290641ac05e809f0066009c01e801707f2165c09f87fb1042211403182ab008a0a1404b81812212234c2a288d8827f04fc4bd4009804e0ee41578845108e20443fe80630012542c2359026827f005c8da8efc827b369401940cb833e00cc005813d0052032c18682fb0616016c078897c8197002c0cf8033002e19dc014813f041200f406586c5229a542c42893fd15ad032e005819f0066005c33b8029019604fe18082f305fe06a402d80f113d904f6042897a8267026c03740fb800e00cc0838007033e00cc005809901f504c60838032821705c4193805a8023001c0cf9163021600440ad801702620f044654131833e452c8b18155025300cc0cf800b013249b2085c19f2296458c0aa8033001605cc0398099020e042a092d66d283d042e00b83b9123100d601a810b0005048e10180b6823f01840df411d809202440c38071ac9e01c2006c085010e001c08b80870016005c584807312d2008c0ba83b90019046655984ab1551045e0198b08801b021c486800d1259045617b82f5024d044e024809280b7016c08b410d80b60472078c05b01e103ae02d80ea81d3016c0744003a42a000a036c06d000501c60388002821704540014109821a000a01bc037000500c60188002806b00d400140498092000a081d47f05650046063801081fb002c0c140fb995a005a00ec01d002d03b600580ec81f3002c2cd40f5843a05fa058c72d016103be5f5801681c322e400140df89b60e3206dc19f19710356b8e81ce81a7063cb3340d180162e12061c7c70db102f600582968177002c18940138026005a05ac00b073902be0058b9e815b002c07d40a79e5a307a051c00b16e901b6024806c813f070400b4083810e06ba03dc187067901e63ca819080eb002c5ce406f80162bc2035c00b153101a60058a0a80cf002c503405f8016281202ec00b1399016600589ba80af002c4d6404f8016269a025c00b129d0106005867c8073002c250402d80162cba014c241002d008e005805b009500860198b42803f148c2959308802f001c00b8129023e10a40ce4017800e00cc214811e802b44840df400d8742058a005c00d001647940148039002e007c00a80231191007e33880fd0cee2b8200bc039001a005c338809b1381005e00b803923ca00b40058085002a4e1c4648285030200840209137003d01060a3818900b9008609491371095005601c802d002a000a00bc039005a005c02d80158066005200bc04f00aa00a401c804123ca002c46493871a36065cad18795004206b40c982270db6192417c8017082a505412e848f02ae049435986c1066601cc088876b05c6258a027c029007200b48f2800d01fa198c4e08ae12d3a0794019806f09821634235807300d2548444f403b8cba06ac575865d036a064a01cc0410072314c00591e5000200a4043800d01ea51e49fe91b300b2102c9c38e8903ce0a64324865120e2064c0888795147e1d7201cc1b7084900b6005800d0cd24e1c00580df088e00b40db8003048200a459c867723ca29dc1428b05055617dc01d8845092a46d441c8acb230a3df413080730e5a02d457d402d8016027a014d1e50559002e8f282ad001a002c014816d28d200b453780fc805b002c014816d28d200340168a6f15c100b6005802902da51a4006802d14de19c2016c00b005205b4a34800d005a29bc3d1402d801600a40b69469000619dc006803b14de3e3a005c00d01ea))) (q (ReplayFast.packedGroup 6 0x10a408187a28033001c0438019013e459400a80170036016401c823722720a1420f93870081006e00a80172e4600540828027000e021c00c809f22ca005ca92801b244602cc40391350ffa0a1403180450125006e0038087013e005c24a8ba527fa23249c39415050a0fd4155859701910066006800718b6005601b8015010e0034003803b005e0fdc1fc809d00da000c2399509143200640918b27094a2d1200cc0150212001c0058049001a052409680d5092202a41038176802b003400480070066045c027802b00fa001c019884b101647640068007004200cc36485f7006e005c4388efc801b001c006400f885201ba006c00d0852107c04e8670801b003c951800d0d160574007800d0d1601340a480d5113e005c0028019002a01d407c80b30102202c3fb841d01dd0056006868b001e020c024804d0292035444f8485006e002c0c6808721ce53344d285b312f5003e006868b02ba0124006868b035200543b0802d0d2a044c68d81bf001e05ec18595051d6211f40384015802a006a016c033176900562668049002a0e9c030811c80370124006801b0d2a003a00dc0330cb1003e006868b0122003c00d80888033001c00c401b801a5ce407380a108ba0b9200cc4170032045c00681490aee021c34590d51192006ca0a933c803310a40038446801b001c006801701160064018802d050e015c4c786e1008e19ac413402d811600c400b802d009e017c019866f00b603f2016c08b003200c400b800b005a1b2434480330782040433789990216247a016c00d068e00fc0458019006200f400b802d166600cc1e08137020242144048823037206c429e85510302266c92c9311023500b600b800d006219bc0168047006500b6018802d00b75a6c0064047802e0a2c045800b0cb625e44b7811502b209cc02d86bd0a1500f600b800b15f62cfc02c8b09022e2c14337828b020225e448f811502b2016a018c019011600341a3803f010e00c4b4d80668063006401e800d00620f540458087003256b40b587610e1a011c047898d2c8a3ac426584c90c4e02cc2d485a301a1023e0458087003200c4ad6800d02d61d841ea870d008e5a6c00b847308f2023c8d5862706ca0fccafe939f016603e2047c5ff0bfa0344a9280b280cf005c57d8a47167e2c141d584948063023c006816b0032022c00b8347007e1d84033964518aa189c1398e510b2e0b040188286811f021c00c808b0e45019e00680190ec25394160803c80632bec4c786e10a765c8c03a8c888033022c0068761003200c4043822927ca10ec2bb948f09961fb406987928063019c047800d068e00fc584804f00561b24b4d80310a15023e00c800d0066022c00581070132023c139891080cf0064045800d153a019c047c0170066002c0948107013202ac48f82a31226045411080ea80cf003454e802d805a142a018c08b1666005c14585f91f4a20ec415859703464cea00cc00d07b60064016969b0a1500b60458b330d92336c00b4019801a0f6c1a3803f00660f2c3ca808b00161d8430384db020e0264491891f0d52237446b88cf11c20064b3480bb121a0dcc48840198fc61f4c490892506360e64487817b1225003630384db001a00640cf80070016005c0398033077200b4018879500ce05f408380991246247c04787e30fa6248449286cd0e221cec46e88d7119e23842f48399121e244c19280bc811f067c019800b0132041c00281c5123a429424f891a80cf0064003801700e60ee409440318032067c003801700e60ee40908128805b002c0028085017605d49958121125900660038019005a021c047402d80e600140458017005a00640068b09009e2874599884b00564dec335861d0d922d1c145829302c2192a016c019001a0314003800500e600b45768030805b005c0438083148e019c4cd8787004a050c04088d91016069cafe4019800e01cc005800500321424006907f032a463c2d485a301361f94425844700de0c5c2bb814305b2209c7288a6709ee00b204dc00b000a003483f81950b4616a48c780730116006428480a3014e026c2bb8e510ba200b466980f2814f41fc002800d014603a4024803723fa0fdc9a4810f0c55028e17d830b01ee2cd2016c08b002e15dc01e8079077602bc05182d9005a029c03740a396ca2d8c5b68b6f0146072c25980b0815f01e42368317014f100437f898d1715028e5b18f3f16e1026e00b884b009e2ccc285866b04722af2018c00d0c4e065405191d68033113c1a2800501160064284800d007a2f04018809b0c4e0654051c0a72691026e284808b00620fcc9cf841d1382540c44f4097883a0102018cbc109fa54b41bd84cb0b520bcc385814a80330034227884b2a0625ea006c00d0eaa00640188121010e00f41a2808f9b46020a018c019011600343aa874b00e652cc01e8017077601e43d08b8117161e2c2b186ff010e212a00cc44f001b1d5427584f9001a00c4671803d271210e430d81210c3e0064b15870911460d2a01ec1d7050d00c600684eb0eaa00c49c484390c36048430f94b3003100c601e874b0eaa13ac890800d0f1613e427a875b0016001403990e705de043c018974d00f20d3a018c01700e60eec0188b1915e6294458986350286017a006c4f90eaa021c2b3937b0242031c002861f001a028c528403d850a) (q (ReplayFast.packedGroup 5 0x540458005132619bc0168073016a0eec496802f010e0482017c00d13261e5452787712b5a24f2016c00d0116264c00b827301810056006805d0026002c3ca8a7502de458c53b801500e600b40958993126e02b406d889112b2293c03d87710f1626fa016c00d0f2a004c02e8a7522c629dc00a8073169629840058491005a02b406d889101b225641e4857b00fd00b6006801314ea05bc3ca8019829224da00ac00d068e050c52c87691275004e0068001001604d40018019002629dc5279085101622ec0168111001a004c000800314ee002c00c8a4f026a421440588bb005a1e540a48014805b003400b808b132619bc22287712ae21eda009c00d055a004a00fc00d0559004e009800b0006006409a801f0047005c59c8a47160a19ec6f191f8803f003400980030016006409a80010f2a488c404912501da47e41658ad08027002c001801900261cc4035801b98362b4200ac373026a006c00a40018002000e0028008800300cc00587950002008c0438019003d0006024800b000200640168091037600dc001402d801a00cc50e81170053013c60d8958800300cc0008087003f224432c4001801a007c000808b0221007e0068795005e0ab43ca8149001a007c019804900161e5454180ad005a50c45d98013274e00a2017c00d23d500b60068033001602b403f81170053037c4ac4023801a15ea00fc037009247f400b80e30cf62d3c01080b7006a5c6a00dc00d00361cb41bf89bd125a595c3dc80c31271006e004800b0036006449b892d0f6624ea00dc00d292d0066006808701e9005603c8999137a1ed44d84013801a29dc3988b38801b001c0098015001602640118911002a00640098023001a002c04c801709b6006c01481e902220d1c1bf837306d20de44918919122e245436a871506221fe446f873f0e861e5433d879d0f6a247c492891d0256007c2c14029801a02da00dc019001a02dc00980150046002c04c801b0402243a00dc013002a00a44258015005201bc00a80130032002c04c8023121a00a409b8446803300340044013810e0054003800b003600b4017801908e604540ac848f021a04940068013025a497c0524019a1e60062017c01921e600bc2788438805f32ac239802f002a001c0168da50036002c00c8043022a0564086950501524e54759818f03a100be003801921e6006c046805300a200b400580150332045408681d509ee0732016c00700320054017805506ba00b2017c0190086001c00a91fd005b3694b2e401ba70e45940038019002a005c043835d1b4a59740038395002a2e9420f8015000e003457086832446202c8ec88bb0fee) (ReplayFast.packedGroup 4 0xd000e0ab4004800d0002001c019800b033e041c04c800301720214056890c80070034000819f000e002c019809900c900060038005001e00341568001010e06b4001844700022ce421f8059010e064c0d480172e36004c1428b0501ae125401a8ba500222322009c0950023061c583400f801a00140078a5b00222324331842100920242008c00d030e234a007c005001e020c0708c1b012e01ba007c005010e368c60d800e800b001c002804b1439001600f800500122c22002c00d00510006003800d055a00340028a7502de00043ca814912dd00160048017000a2ce40358011004200545a14011800a01ac0048b39010e006a002c009002e1cc400280590dde013c00e85f700d1001600b867b0012002c0028011161200ac06f83350d91004639880170cf604ec2ae86ef00660f0408081b91bea2082002c00d0e62005c33d8009010e00142a184c122522c1401180770bee461405688a9030e536c4648668800b021c0418a470f0e009c6db400180061e54000801300f20062000c00d003e00140098017015a22440008b3900b2291c09d84c11612061c464866907e211040088b048003001400f8001002e00940a2806b0cf61cc46db8068802b15744d74005801a004c00080170f2a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41293 : (runProg 6 (evenMask 217) (s41293,get4 s41293 0) p41293).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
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
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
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
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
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
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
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
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h13 h22 h36 h38 h44 h71 h72 h85 h98 h102 h103 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s41293 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3357,Z7536,(R u1 Z3 1)⟩,⟨Z921,(R Z4964 u22 22),Z921,Z921⟩,⟨(R u36 Z1770 36),Z6020,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u101 Z2738 101),Z6855,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3690,Z7726,(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1146 u85 85),Z5173,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R Z2166 u108 108),(R Z6334 u116 116),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z2877,Z6986,Z2877,Z2877⟩⟩,⟨⟨Z576,Z4455,Z576,Z576⟩,⟨(R u91 Z1385 91),(R Z5441 u22 22),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2378,Z6600,Z2378,Z2378⟩,⟨(R u44 Z3072 44),Z7259,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z724,(R (R Z4834 u8 8) u72 72),Z724,Z724⟩,⟨Z1547,Z5734,Z1547,Z1547⟩,⟨Z2485,(R Z6770 u13 13),Z2485,Z2485⟩,⟨Z3245,(R (R Z7388 u13 13) u116 116),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3470,(R Z7597 u85 85),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u91 Z967 91),Z5034,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u36 Z1828 36),Z6066,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2790,(R Z6878 u116 116),Z2790,Z2790⟩⟩,⟨⟨(R u65 Z437 65),Z3776,Z7786,(R u65 Z437 65)⟩,⟨Z1208,Z5307,Z1208,Z1208⟩,⟨(R u44 Z2229 44),Z6394,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R Z2908 u116 116),Z7013,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R Z617 u108 108),(R (R Z4748 u8 8) u72 72),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u91 Z1423 91),(R Z5478 u22 22),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2409,Z6670,Z2409,Z2409⟩,⟨(R u121 Z3142 121),(R Z7288 u116 116),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z778,(R (R Z4869 u8 8) u72 72),Z778,Z778⟩,⟨(R u91 Z1585 91),Z5818,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2565 u34 34),(R Z6789 u116 116),(R Z2565 u34 34),(R Z2565 u34 34)⟩,⟨Z3270,(R Z7430 u116 116),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3525,Z7655,(R u98 (R u65 Z70 65) 98)⟩,⟨Z1008,Z5077,Z1008,Z1008⟩,⟨(R u37 Z1969 37),Z6200,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2830,Z6915,Z2830,Z2830⟩⟩,⟨⟨Z486,Z3829,(R Z7808 u116 116),Z486⟩,⟨(R Z1250 u72 72),Z5352,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u37 Z2278 37),Z6472,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2940 121),(R Z7179 u13 13),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z687,(R (R Z4777 u8 8) u72 72),Z687,Z687⟩,⟨(R Z1495 u85 85),(R Z5499 u22 22),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2437,Z6716,Z2437,Z2437⟩,⟨Z3182,(R (R Z7323 u13 13) u85 85),Z3182,Z3182⟩⟩,⟨⟨Z810,(R (R Z4901 u8 8) u72 72),Z810,Z810⟩,⟨Z1626,Z5857,Z1626,Z1626⟩,⟨(R Z2644 u116 116),(R Z6807 u85 85),(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3288,Z7463,Z3288,Z3288⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3593,Z7700,(R u36 Z161 36)⟩,⟨(R Z1066 u22 22),Z5104,(R Z1066 u22 22),(R Z1066 u22 22)⟩,⟨(R u121 Z2100 121),(R Z6262 u13 13),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2861,Z6941,Z2861,Z2861⟩⟩,⟨⟨Z509,Z3880,(R Z7843 u116 116),Z509⟩,⟨Z1345,Z5407,Z1345,Z1345⟩,⟨(R Z2351 u38 38),Z6526,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z2977 121),Z7207,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z708,(R (R (R Z4799 u8 8) u22 22) u72 72),Z708,Z708⟩,⟨(R Z1525 u22 22),Z5601,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u44 Z2453 44),(R Z6751 u85 85),(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3204,(R Z7365 u13 13),Z3204,Z3204⟩⟩,⟨⟨(R u65 Z859 65),Z4930,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1651,Z5976,Z1651,Z1651⟩,⟨(R u36 Z2661 36),Z6827,(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3307,(R Z7485 u116 116),Z3307,Z3307⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3376,(R Z7542 u116 116),(R u1 Z9 1)⟩,⟨Z926,Z4983,Z926,Z926⟩,⟨Z1791,Z6024,Z1791,Z1791⟩,⟨Z2764,Z6860,Z2764,Z2764⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z3733,Z7730,(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1150,Z5177,Z1150,Z1150⟩,⟨Z2211,Z6354,Z2211,Z2211⟩,⟨Z2887,Z6990,Z2887,Z2887⟩⟩,⟨⟨Z592,Z4669,Z592,Z592⟩,⟨(R u91 Z1390 91),(R Z5450 u22 22),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2382,Z6612,Z2382,Z2382⟩,⟨(R Z3101 u108 108),Z7263,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z753,(R (R Z4843 u8 8) u72 72),Z753,Z753⟩,⟨Z1551,Z5745,Z1551,Z1551⟩,⟨(R u121 Z2516 121),(R (R Z6775 u13 13) u116 116),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3257,(R (R Z7392 u13 13) u116 116),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3489,(R Z7606 u85 85),(R u1 Z38 1)⟩,⟨(R u91 Z977 91),Z5041,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u44 (R u36 Z1838 36) 44),Z6071,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R Z2802 u102 102),Z6882,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨Z455,Z3810,Z7790,Z455⟩,⟨(R Z1223 u22 22),(R Z5318 u22 22),(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨(R u44 Z2233 44),(R Z6418 u85 85),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 Z2915 57),(R Z7023 u116 116),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z650,(R (R (R Z4753 u8 8) u22 22) u72 72),Z650,Z650⟩,⟨(R u91 Z1427 91),(R Z5485 u22 22),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2415,Z6688,Z2415,Z2415⟩,⟨(R u121 Z3150 121),(R Z7298 u13 13),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z784,(R (R Z4880 u8 8) u72 72),Z784,Z784⟩,⟨(R u91 Z1592 91),Z5832,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u98 Z2584 98),(R Z6793 u85 85),(R u98 Z2584 98),(R u98 Z2584 98)⟩,⟨Z3274,Z7439,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3548,(R Z7663 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1021,Z5084,Z1021,Z1021⟩,⟨(R u36 Z2016 36),(R Z6218 u116 116),(R u36 Z2016 36),(R u36 Z2016 36)⟩,⟨Z2839,(R Z6921 u13 13),Z2839,Z2839⟩⟩,⟨⟨Z492,Z3841,(R Z7812 u116 116),Z492⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5369,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2307 101),Z6490,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2944 121),Z7190,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z691,(R (R Z4785 u8 8) u72 72),Z691,Z691⟩,⟨Z1501,(R Z5505 u22 22),Z1501,Z1501⟩,⟨(R u44 Z2441 44),Z6720,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3188,(R Z7335 u13 13),Z3188,Z3188⟩⟩,⟨⟨Z819,(R Z4906 u22 22),Z819,Z819⟩,⟨Z1635,Z5871,Z1635,Z1635⟩,⟨Z2649,(R Z6813 u85 85),Z2649,Z2649⟩,⟨Z3292,Z7467,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3603,Z7704,(R Z188 u72 72)⟩,⟨Z1134,Z5124,Z1134,Z1134⟩,⟨(R Z2112 u97 97),(R Z6272 u13 13),(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨Z2865,Z6947,Z2865,Z2865⟩⟩,⟨⟨(R u91 Z541 91),Z3885,Z7848,(R u91 Z541 91)⟩,⟨Z1355,Z5412,Z1355,Z1355⟩,⟨Z2356,Z6572,Z2356,Z2356⟩,⟨(R u121 Z2981 121),(R Z7219 u85 85),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z712,(R (R (R Z4804 u8 8) u22 22) u72 72),Z712,Z712⟩,⟨Z1534,Z5634,Z1534,Z1534⟩,⟨Z2464,Z6756,Z2464,Z2464⟩,⟨Z3208,(R Z7369 u13 13),Z3208,Z3208⟩⟩,⟨⟨Z883,Z4946,Z883,Z883⟩,⟨Z1655,Z5984,Z1655,Z1655⟩,⟨Z2665,Z6833,Z2665,Z2665⟩,⟨Z3312,(R (R Z7497 u85 85) u116 116),Z3312,Z3312⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3413,(R Z7553 u116 116),(R u1 Z17 1)⟩,⟨Z931,Z5005,Z931,Z931⟩,⟨(R (R (R Z1814 u97 97) u100 100) u103 103),(R Z6038 u13 13),(R (R (R Z1814 u97 97) u100 100) u103 103),(R (R (R Z1814 u97 97) u100 100) u103 103)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6870 u116 116),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),Z3746,(R Z7772 u116 116),(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103)⟩,⟨(R u71 Z1182 71),Z5187,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R Z2220 u108 108),Z6370,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2894,Z7004,Z2894,Z2894⟩⟩,⟨⟨Z603,(R (R (R Z4736 u8 8) u22 22) u72 72),Z603,Z603⟩,⟨(R u27 Z1395 27),(R Z5459 u22 22),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2394,Z6620,Z2394,Z2394⟩,⟨(R u57 Z3106 57),(R Z7268 u116 116),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u71 Z759 71),(R (R Z4848 u8 8) u72 72),(R u71 Z759 71),(R u71 Z759 71)⟩,⟨(R u27 Z1559 27),Z5750,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2529 121),Z6779,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3262,Z7403,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3496,(R Z7610 u85 85),(R u65 Z62 65)⟩,⟨Z989,Z5051,Z989,Z989⟩,⟨(R u37 Z1883 37),(R Z6086 u116 116),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2806,Z6903,Z2806,Z2806⟩⟩,⟨⟨Z475,Z3816,Z7794,Z475⟩,⟨Z1231,(R Z5323 u22 22),Z1231,Z1231⟩,⟨(R u44 (R u36 Z2238 36) 44),(R (R Z6434 u85 85) u116 116),(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,⟨(R u121 Z2932 121),Z7029,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z669 u69 69),(R (R Z4761 u8 8) u72 72),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1446,(R Z5491 u22 22),Z1446,Z1446⟩,⟨Z2427,(R Z6696 u116 116),Z2427,Z2427⟩,⟨Z3172,(R (R Z7303 u13 13) u116 116),Z3172,Z3172⟩⟩,⟨⟨(R Z798 u8 8),(R (R Z4885 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1603,Z5847,Z1603,Z1603⟩,⟨Z2594,Z6798,Z2594,Z2594⟩,⟨Z3278,Z7453,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3564,Z7673,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1032,(R Z5091 u22 22),Z1032,Z1032⟩,⟨(R (R (R (R Z2059 u72 72) u100 100) u102 102) u103 103),Z6226,(R (R (R (R Z2059 u72 72) u100 100) u102 102) u103 103),(R (R (R (R Z2059 u72 72) u100 100) u102 102) u103 103)⟩,⟨Z2850,(R Z6927 u13 13),Z2850,Z2850⟩⟩,⟨⟨Z498,Z3861,Z7816,Z498⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5393,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2316 101),Z6502,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2950 57),Z7196,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z700,(R (R Z4791 u8 8) u72 72),Z700,Z700⟩,⟨Z1507,Z5536,Z1507,Z1507⟩,⟨Z2445,Z6726,Z2445,Z2445⟩,⟨Z3195,(R Z7345 u13 13),Z3195,Z3195⟩⟩,⟨⟨Z826,Z4913,Z826,Z826⟩,⟨Z1642,Z5962,Z1642,Z1642⟩,⟨(R u36 Z2653 36),(R Z6817 u85 85),(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3299,Z7477,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u100 100),Z3620,Z7711,(R (R Z192 u72 72) u100 100)⟩,⟨Z1138,Z5141,Z1138,Z1138⟩,⟨(R u44 Z2130 44),(R Z6286 u13 13),(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨Z2869,(R Z6962 u85 85),Z2869,Z2869⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4033 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1377 27),Z5417,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2362,Z6584,Z2362,Z2362⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7230,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z716,(R (R (R Z4810 u8 8) u22 22) u72 72),Z716,Z716⟩,⟨Z1538,Z5649,Z1538,Z1538⟩,⟨Z2471,Z6761,Z2471,Z2471⟩,⟨Z3219,(R Z7374 u13 13),Z3219,Z3219⟩⟩,⟨⟨(R Z906 u22 22),(R Z4953 u22 22),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5998,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u37 Z2703 37),Z6837,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3316,Z7507,Z3316,Z3316⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3456,(R Z7563 u116 116),(R u65 Z22 65)⟩,⟨Z935,Z5026,Z935,Z935⟩,⟨(R u36 Z1824 36),(R Z6050 u85 85),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2783,(R Z6874 u116 116),Z2783,Z2783⟩⟩,⟨⟨Z406,Z3752,Z7782,Z406⟩,⟨(R u71 Z1194 71),Z5191,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u44 (R u36 Z2225 36) 44),Z6382,(R u44 (R u36 Z2225 36) 44),(R u44 (R u36 Z2225 36) 44)⟩,⟨Z2901,Z7008,Z2901,Z2901⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z4740 u8 8) u72 72),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u27 Z1401 27),(R Z5463 u22 22),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2403,Z6628,Z2403,Z2403⟩,⟨(R u121 Z3132 121),(R Z7279 u116 116),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u71 Z768 71),(R (R Z4855 u8 8) u72 72),(R u71 Z768 71),(R u71 Z768 71)⟩,⟨(R u27 Z1571 27),Z5793,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2542,Z6784,Z2542,Z2542⟩,⟨Z3266,(R Z7418 u85 85),Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3519,(R Z7639 u116 116),(R u65 Z66 65)⟩,⟨Z1002,Z5062,Z1002,Z1002⟩,⟨(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),Z6094,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103)⟩,⟨Z2824,Z6909,Z2824,Z2824⟩⟩,⟨⟨Z481,Z3823,(R Z7804 u116 116),Z481⟩,⟨Z1240,Z5340,Z1240,Z1240⟩,⟨(R u44 Z2242 44),Z6450,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2936 121),(R Z7033 u116 116),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z683,(R (R Z4765 u8 8) u72 72),Z683,Z683⟩,⟨Z1476,(R Z5495 u22 22),Z1476,Z1476⟩,⟨(R Z2433 u103 103),Z6706,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3178,(R Z7311 u13 13),Z3178,Z3178⟩⟩,⟨⟨(R Z803 u8 8),(R (R Z4892 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1620,Z5851,Z1620,Z1620⟩,⟨Z2632,Z6803,Z2632,Z2632⟩,⟨Z3282,Z7458,Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3574,(R Z7683 u116 116),(R u65 Z130 65)⟩,⟨(R Z1039 u116 116),(R Z5098 u22 22),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u57 Z2070 57),(R Z6246 u13 13),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R Z2857 u103 103),Z6935,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨Z504,Z3874,Z7836,Z504⟩,⟨Z1324,Z5402,Z1324,Z1324⟩,⟨Z2325,Z6516,Z2325,Z2325⟩,⟨(R u121 Z2973 121),Z7200,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z704,(R (R Z4795 u8 8) u72 72),Z704,Z704⟩,⟨Z1516,Z5576,Z1516,Z1516⟩,⟨Z2449,Z6730,Z2449,Z2449⟩,⟨Z3200,(R Z7351 u13 13),Z3200,Z3200⟩⟩,⟨⟨Z830,Z4917,Z830,Z830⟩,⟨Z1647,(R Z5967 u13 13),Z1647,Z1647⟩,⟨(R u36 Z2657 36),Z6823,(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨Z3303,Z7481,Z3303,Z3303⟩⟩⟩,⟨⟨⟨Z247,Z3666,Z7722,Z247⟩,⟨(R Z1142 u85 85),Z5146,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u98 Z2160 98),Z6318,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨Z2873,Z6974,Z2873,Z2873⟩⟩,⟨⟨(R u91 Z558 91),Z4163,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1381 91),(R Z5432 u22 22),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2371,Z6592,Z2371,Z2371⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7243,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z720,(R (R Z4822 u8 8) u72 72),Z720,Z720⟩,⟨Z1543,Z5703,Z1543,Z1543⟩,⟨Z2481,(R Z6765 u13 13),Z2481,Z2481⟩,⟨Z3236,(R (R Z7384 u13 13) u116 116),Z3236,Z3236⟩⟩,⟨⟨Z914,(R Z4959 u22 22),Z914,Z914⟩,⟨(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),Z6012,(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102)⟩,⟨(R u37 Z2716 37),Z6851,(R u37 Z2716 37),(R u37 Z2716 37)⟩,⟨Z3339,Z7531,Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3372,Z7537,(R u1 Z5 1)⟩,⟨Z922,(R Z4965 u22 22),Z922,Z922⟩,⟨(R u36 Z1771 36),Z6021,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u101 Z2740 101),Z6857,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3694,(R Z7727 u116 116),(R (R Z294 u69 69) u72 72)⟩,⟨Z1147,Z5174,Z1147,Z1147⟩,⟨Z2170,Z6338,Z2170,Z2170⟩,⟨Z2878,Z6987,Z2878,Z2878⟩⟩,⟨⟨(R u44 Z578 44),Z4659,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u91 Z1387 91),(R Z5442 u22 22),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2379 u102 102),Z6606,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3074,Z7260,Z3074,Z3074⟩⟩,⟨⟨(R (R Z750 u7 7) u13 13),(R (R Z4836 u8 8) u72 72),(R (R Z750 u7 7) u13 13),(R (R Z750 u7 7) u13 13)⟩,⟨Z1548,Z5735,Z1548,Z1548⟩,⟨(R Z2486 u108 108),(R Z6771 u13 13),(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3246,(R Z7389 u13 13),Z3246,Z3246⟩⟩⟩,⟨⟨⟨Z35,Z3472,(R Z7599 u85 85),Z35⟩,⟨(R u91 Z970 91),Z5035,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u44 (R u36 Z1835 36) 44),Z6068,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨Z2792,(R Z6879 u116 116),Z2792,Z2792⟩⟩,⟨⟨(R u65 Z441 65),Z3778,(R Z7787 u116 116),(R u65 Z441 65)⟩,⟨Z1210,(R Z5313 u22 22),Z1210,Z1210⟩,⟨(R u44 Z2230 44),Z6398,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨Z2909,Z7014,Z2909,Z2909⟩⟩,⟨⟨Z645,(R (R Z4749 u8 8) u72 72),Z645,Z645⟩,⟨(R u91 Z1424 91),(R Z5481 u22 22),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2411,(R Z6674 u116 116),Z2411,Z2411⟩,⟨(R u121 Z3143 121),(R Z7289 u116 116),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z780,(R (R Z4876 u8 8) u72 72),Z780,Z780⟩,⟨(R u91 Z1586 91),Z5819,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u98 Z2573 98),Z6790,(R u98 Z2573 98),(R u98 Z2573 98)⟩,⟨Z3271,Z7431,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3545,(R Z7656 u116 116),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1013,Z5081,Z1013,Z1013⟩,⟨(R u37 Z1970 37),Z6202,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2833,Z6916,Z2833,Z2833⟩⟩,⟨⟨Z488,Z3830,Z7809,Z488⟩,⟨(R Z1251 u72 72),Z5356,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u37 Z2284 37),(R Z6478 u116 116),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2941 121),(R Z7180 u13 13),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z688,(R (R Z4780 u8 8) u72 72),Z688,Z688⟩,⟨(R Z1498 u85 85),(R Z5500 u22 22),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2438,Z6717,Z2438,Z2438⟩,⟨Z3183,(R (R Z7324 u13 13) u85 85),Z3183,Z3183⟩⟩,⟨⟨Z813,(R (R Z4902 u8 8) u72 72),Z813,Z813⟩,⟨Z1629,Z5863,Z1629,Z1629⟩,⟨(R Z2645 u116 116),(R Z6809 u85 85),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3289,(R Z7464 u116 116),Z3289,Z3289⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3595,(R Z7701 u116 116),(R Z162 u8 8)⟩,⟨(R Z1067 u22 22),Z5111,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R u121 Z2102 121),(R Z6263 u13 13),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2862,(R Z6942 u116 116),Z2862,Z2862⟩⟩,⟨⟨Z510,Z3881,(R Z7845 u116 116),Z510⟩,⟨Z1347,Z5408,Z1347,Z1347⟩,⟨(R Z2353 u38 38),Z6530,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z2978 121),Z7209,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z709,(R (R (R Z4800 u8 8) u22 22) u72 72),Z709,Z709⟩,⟨(R Z1526 u22 22),Z5604,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u44 Z2454 44),Z6752,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3205,(R (R Z7366 u13 13) u116 116),Z3205,Z3205⟩⟩,⟨⟨(R u65 Z866 65),(R Z4937 u22 22),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1652,(R Z5978 u85 85),Z1652,Z1652⟩,⟨Z2662,Z6828,Z2662,Z2662⟩,⟨Z3309,Z7487,Z3309,Z3309⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3378,Z7543,(R u1 Z10 1)⟩,⟨Z927,Z4989,Z927,Z927⟩,⟨Z1811,Z6026,Z1811,Z1811⟩,⟨(R Z2774 u38 38),Z6861,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z3742,Z7732,(R (R Z298 u69 69) u102 102)⟩,⟨Z1152,Z5179,Z1152,Z1152⟩,⟨Z2214,Z6366,Z2214,Z2214⟩,⟨Z2888,Z6991,Z2888,Z2888⟩⟩,⟨⟨Z593,Z4671,Z593,Z593⟩,⟨(R u91 Z1391 91),(R Z5452 u22 22),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2388,(R Z6614 u116 116),Z2388,Z2388⟩,⟨(R (R Z3102 u108 108) u116 116),Z7264,(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨Z754,(R (R Z4844 u8 8) u72 72),Z754,Z754⟩,⟨Z1552,Z5747,Z1552,Z1552⟩,⟨(R u121 Z2519 121),(R Z6776 u13 13),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3258,(R (R Z7393 u13 13) u116 116),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3491,(R Z7607 u85 85),(R u1 Z40 1)⟩,⟨(R u91 Z979 91),Z5042,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1879 37),Z6072,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2803 u102 102),Z6883,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨Z459,Z3811,(R Z7791 u116 116),Z459⟩,⟨(R (R Z1224 u8 8) u22 22),(R Z5320 u22 22),(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R u44 Z2235 44),(R Z6420 u85 85),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u57 Z2929 57),Z7025,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z665 u69 69),(R (R Z4755 u8 8) u72 72),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1428 91),(R Z5487 u22 22),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2418,(R Z6690 u116 116),Z2418,Z2418⟩,⟨Z3155,(R Z7299 u13 13),Z3155,Z3155⟩⟩,⟨⟨Z787,(R (R Z4882 u8 8) u72 72),Z787,Z787⟩,⟨(R u91 Z1596 91),Z5833,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u98 Z2586 98),Z6794,(R u98 Z2586 98),(R u98 Z2586 98)⟩,⟨Z3275,Z7441,Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3550,Z7664,(R u65 Z116 65)⟩,⟨Z1026,Z5085,Z1026,Z1026⟩,⟨(R u36 Z2017 36),(R Z6220 u116 116),(R u36 Z2017 36),(R u36 Z2017 36)⟩,⟨Z2841,(R Z6923 u13 13),Z2841,Z2841⟩⟩,⟨⟨Z495,Z3854,(R Z7813 u116 116),Z495⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5370,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2310 101),Z6492,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2945 121),Z7191,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z694 u13 13),(R (R Z4786 u8 8) u72 72),(R Z694 u13 13),(R Z694 u13 13)⟩,⟨Z1503,(R Z5506 u22 22),Z1503,Z1503⟩,⟨(R u44 Z2442 44),Z6722,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3192,(R Z7337 u13 13),Z3192,Z3192⟩⟩,⟨⟨Z822,Z4908,Z822,Z822⟩,⟨Z1636,Z5872,Z1636,Z1636⟩,⟨(R u36 Z2650 36),(R (R Z6814 u85 85) u116 116),(R u36 Z2650 36),(R u36 Z2650 36)⟩,⟨Z3293,Z7474,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),Z3613,Z7707,(R (R Z189 u72 72) u100 100)⟩,⟨Z1135,Z5125,Z1135,Z1135⟩,⟨Z2117,(R (R Z6278 u13 13) u116 116),Z2117,Z2117⟩,⟨Z2866,Z6950,Z2866,Z2866⟩⟩,⟨⟨(R u91 Z544 91),Z3888,(R Z7849 u116 116),(R u91 Z544 91)⟩,⟨Z1356,Z5413,Z1356,Z1356⟩,⟨Z2358,Z6578,Z2358,Z2358⟩,⟨(R u121 Z2982 121),(R Z7221 u85 85),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z713,(R (R (R Z4805 u8 8) u22 22) u72 72),Z713,Z713⟩,⟨Z1535,Z5636,Z1535,Z1535⟩,⟨Z2465,Z6758,Z2465,Z2465⟩,⟨Z3209,(R Z7371 u13 13),Z3209,Z3209⟩⟩,⟨⟨Z885,Z4947,Z885,Z885⟩,⟨Z1656,Z5986,Z1656,Z1656⟩,⟨(R u36 Z2666 36),Z6834,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3313,Z7503,Z3313,Z3313⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3415,(R Z7557 u116 116),(R u1 Z18 1)⟩,⟨Z932,Z5021,Z932,Z932⟩,⟨(R (R Z1815 u97 97) u100 100),(R Z6040 u13 13),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6871,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),Z3747,Z7773,(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103)⟩,⟨Z1183,Z5188,Z1183,Z1183⟩,⟨(R Z2221 u108 108),Z6371,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2895,(R Z7005 u116 116),Z2895,Z2895⟩⟩,⟨⟨Z605,(R (R Z4737 u8 8) u72 72),Z605,Z605⟩,⟨(R u27 Z1396 27),(R Z5460 u22 22),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2395,Z6622,Z2395,Z2395⟩,⟨(R u57 Z3111 57),Z7269,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u71 Z761 71),(R (R Z4850 u8 8) u72 72),(R u71 Z761 71),(R u71 Z761 71)⟩,⟨(R u27 Z1560 27),Z5751,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2532 121),(R Z6780 u85 85),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3263,Z7406,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3508,(R Z7611 u85 85),(R u65 Z63 65)⟩,⟨Z992,Z5052,Z992,Z992⟩,⟨(R u37 Z1885 37),(R Z6088 u116 116),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2811,Z6905,Z2811,Z2811⟩⟩,⟨⟨Z478,Z3817,Z7795,Z478⟩,⟨Z1234,(R Z5324 u22 22),Z1234,Z1234⟩,⟨(R u44 Z2239 44),(R (R Z6436 u85 85) u116 116),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2933 121),Z7030,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z670 u69 69),(R (R Z4762 u8 8) u72 72),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1447,(R Z5492 u22 22),Z1447,Z1447⟩,⟨(R Z2429 u103 103),(R Z6698 u116 116),(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3173,(R Z7304 u13 13),Z3173,Z3173⟩⟩,⟨⟨(R Z799 u8 8),(R (R Z4886 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1606,Z5848,Z1606,Z1606⟩,⟨Z2600,Z6800,Z2600,Z2600⟩,⟨Z3279,Z7455,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3566,(R Z7674 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1036,(R Z5093 u22 22),Z1036,Z1036⟩,⟨(R (R (R (R Z2060 u72 72) u100 100) u102 102) u103 103),(R Z6234 u13 13),(R (R (R (R Z2060 u72 72) u100 100) u102 102) u103 103),(R (R (R (R Z2060 u72 72) u100 100) u102 102) u103 103)⟩,⟨(R Z2853 u103 103),(R (R Z6928 u13 13) u116 116),(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨Z499,Z3866,Z7817,Z499⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5399,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2317 101),Z6510,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z2951 57),Z7197,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z701,(R (R Z4792 u8 8) u72 72),Z701,Z701⟩,⟨Z1510,Z5538,Z1510,Z1510⟩,⟨(R u44 Z2446 44),(R Z6727 u116 116),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3196,(R Z7347 u13 13),Z3196,Z3196⟩⟩,⟨⟨(R Z827 u72 72),Z4914,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1643,Z5964,Z1643,Z1643⟩,⟨Z2654,Z6818,Z2654,Z2654⟩,⟨Z3300,Z7478,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u100 100),Z3644,Z7718,(R (R Z193 u72 72) u100 100)⟩,⟨Z1139,Z5143,Z1139,Z1139⟩,⟨(R u98 Z2148 98),Z6294,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨Z2870,(R Z6963 u85 85),Z2870,Z2870⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4035 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1378 91),(R Z5420 u22 22),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2365,(R Z6586 u116 116),Z2365,Z2365⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7234 u116 116),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z717,(R (R (R Z4811 u8 8) u22 22) u72 72),Z717,Z717⟩,⟨Z1540,Z5656,Z1540,Z1540⟩,⟨Z2475,Z6762,Z2475,Z2475⟩,⟨Z3232,(R Z7375 u13 13),Z3232,Z3232⟩⟩,⟨⟨(R Z908 u22 22),(R Z4955 u22 22),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u98 Z1758 98),Z6000,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R u37 Z2706 37),Z6838,(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3317,(R Z7508 u116 116),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3463,(R Z7570 u85 85),(R u65 Z25 65)⟩,⟨(R u27 Z941 27),Z5029,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u36 Z1825 36),(R Z6052 u85 85),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2784,Z6875,Z2784,Z2784⟩⟩,⟨⟨(R u1 Z408 1),Z3756,(R Z7783 u116 116),(R u1 Z408 1)⟩,⟨(R Z1196 u85 85),Z5192,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u44 Z2226 44),(R Z6386 u116 116),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z2905,Z7010,Z2905,Z2905⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4743 u8 8) u72 72),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u27 Z1403 27),(R Z5473 u22 22),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2404,Z6654,Z2404,Z2404⟩,⟨(R u121 Z3136 121),Z7284,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u71 Z770 71),(R (R Z4856 u8 8) u72 72),(R u71 Z770 71),(R u71 Z770 71)⟩,⟨(R u27 Z1572 27),Z5798,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2548,Z6785,Z2548,Z2548⟩,⟨Z3267,(R (R Z7419 u85 85) u116 116),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3521,Z7640,(R u65 Z67 65)⟩,⟨Z1003,Z5066,Z1003,Z1003⟩,⟨(R u37 Z1959 37),Z6098,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2827,Z6911,Z2827,Z2827⟩⟩,⟨⟨Z482,Z3824,Z7805,Z482⟩,⟨Z1242,Z5341,Z1242,Z1242⟩,⟨(R u44 (R u36 Z2243 36) 44),Z6458,(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,⟨(R u121 Z2937 121),(R Z7173 u13 13),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z684,(R (R Z4766 u8 8) u72 72),Z684,Z684⟩,⟨Z1477,(R Z5496 u22 22),Z1477,Z1477⟩,⟨(R Z2434 u103 103),Z6710,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3179,(R Z7312 u13 13),Z3179,Z3179⟩⟩,⟨⟨Z804,(R (R Z4898 u8 8) u72 72),Z804,Z804⟩,⟨Z1621,Z5852,Z1621,Z1621⟩,⟨Z2639,Z6804,Z2639,Z2639⟩,⟨Z3283,Z7459,Z3283,Z3283⟩⟩⟩,⟨⟨⟨Z141,Z3575,(R Z7684 u116 116),Z141⟩,⟨(R Z1040 u116 116),(R Z5099 u22 22),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u57 Z2083 57),(R Z6258 u13 13),(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R Z2858 u103 103),Z6937,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z506,Z3875,(R Z7837 u116 116),Z506⟩,⟨Z1329,Z5403,Z1329,Z1329⟩,⟨Z2329,(R Z6518 u116 116),Z2329,Z2329⟩,⟨(R u121 Z2974 121),Z7201,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z705,(R (R Z4796 u8 8) u72 72),Z705,Z705⟩,⟨Z1519,Z5583,Z1519,Z1519⟩,⟨Z2450,(R Z6748 u13 13),Z2450,Z2450⟩,⟨Z3201,(R Z7352 u13 13),Z3201,Z3201⟩⟩,⟨⟨(R u1 Z836 1),Z4919,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1648,(R Z5968 u13 13),Z1648,Z1648⟩,⟨Z2658,Z6824,Z2658,Z2658⟩,⟨Z3304,Z7482,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z3668,(R Z7723 u116 116),(R (R Z269 u8 8) u38 38)⟩,⟨(R Z1143 u85 85),Z5165,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u98 Z2161 98),Z6320,(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨Z2874,Z6976,Z2874,Z2874⟩⟩,⟨⟨Z560,Z4299,Z560,Z560⟩,⟨(R u91 Z1382 91),(R Z5436 u22 22),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2374,Z6594,Z2374,Z2374⟩,⟨Z3052,(R Z7244 u116 116),Z3052,Z3052⟩⟩,⟨⟨Z721,(R (R Z4826 u8 8) u72 72),Z721,Z721⟩,⟨Z1544,Z5730,Z1544,Z1544⟩,⟨(R Z2482 u108 108),(R (R Z6766 u13 13) u85 85),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3239,(R Z7385 u13 13),Z3239,Z3239⟩⟩,⟨⟨Z916,(R Z4960 u22 22),Z916,Z916⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u100 100),(R Z6014 u116 116),(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R u98 (R Z1762 u97 97) 98) u100 100)⟩,⟨(R u101 Z2729 101),(R Z6852 u116 116),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3352,Z7533,Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3373,Z7540,(R u1 Z6 1)⟩,⟨Z924,Z4979,Z924,Z924⟩,⟨(R u36 Z1773 36),Z6022,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R Z2748 u85 85),Z6858,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z3696,(R Z7728 u116 116),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1148,Z5175,Z1148,Z1148⟩,⟨(R u44 Z2175 44),Z6346,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2879,(R Z6988 u116 116),Z2879,Z2879⟩⟩,⟨⟨(R u44 Z580 44),Z4665,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u91 Z1388 91),(R Z5443 u22 22),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2380 u102 102),Z6608,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R (R Z3099 u108 108) u116 116),(R Z7261 u116 116),(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨Z751,(R (R Z4838 u8 8) u72 72),Z751,Z751⟩,⟨Z1549,Z5736,Z1549,Z1549⟩,⟨(R Z2487 u108 108),(R Z6773 u13 13),(R Z2487 u108 108),(R Z2487 u108 108)⟩,⟨Z3247,(R Z7390 u13 13),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3473,(R (R Z7601 u85 85) u116 116),(R u1 Z36 1)⟩,⟨(R u91 Z971 91),Z5038,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u44 (R u36 Z1836 36) 44),Z6069,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨Z2797,(R Z6880 u116 116),Z2797,Z2797⟩⟩,⟨⟨(R u65 Z443 65),Z3786,Z7788,(R u65 Z443 65)⟩,⟨Z1219,(R Z5314 u22 22),Z1219,Z1219⟩,⟨(R u44 (R u36 Z2231 36) 44),(R Z6402 u85 85),(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,⟨(R Z2910 u116 116),Z7015,(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨Z647,(R (R Z4750 u8 8) u72 72),Z647,Z647⟩,⟨(R u91 Z1425 91),(R Z5483 u22 22),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2412,Z6682,Z2412,Z2412⟩,⟨(R u121 Z3144 121),Z7291,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z781,(R (R Z4878 u8 8) u72 72),Z781,Z781⟩,⟨(R u91 Z1590 91),Z5820,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2574,Z6791,Z2574,Z2574⟩,⟨Z3272,Z7435,Z3272,Z3272⟩⟩⟩,⟨⟨⟨Z88,Z3546,Z7661,Z88⟩,⟨Z1016,Z5082,Z1016,Z1016⟩,⟨(R u37 Z1972 37),Z6204,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2834,(R Z6917 u13 13),Z2834,Z2834⟩⟩,⟨⟨Z489,Z3835,Z7810,Z489⟩,⟨(R Z1252 u72 72),Z5361,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R Z2299 u13 13),(R Z6480 u116 116),(R Z2299 u13 13),(R Z2299 u13 13)⟩,⟨(R u121 Z2942 121),(R Z7182 u13 13),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z689,(R (R Z4783 u8 8) u72 72),Z689,Z689⟩,⟨(R Z1499 u85 85),(R Z5503 u22 22),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2439,(R Z6718 u85 85),Z2439,Z2439⟩,⟨Z3184,(R (R Z7327 u13 13) u85 85),Z3184,Z3184⟩⟩,⟨⟨Z815,(R (R Z4903 u8 8) u72 72),Z815,Z815⟩,⟨Z1631,Z5869,Z1631,Z1631⟩,⟨Z2646,(R Z6810 u85 85),Z2646,Z2646⟩,⟨Z3290,Z7465,Z3290,Z3290⟩⟩⟩,⟨⟨⟨Z175,Z3599,Z7702,Z175⟩,⟨Z1132,Z5119,Z1132,Z1132⟩,⟨(R u121 Z2106 121),(R Z6264 u13 13),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2863,Z6944,Z2863,Z2863⟩⟩,⟨⟨Z511,Z3883,Z7846,Z511⟩,⟨Z1350,Z5409,Z1350,Z1350⟩,⟨(R Z2354 u38 38),Z6532,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z2979 121),(R Z7211 u116 116),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z710,(R (R (R Z4801 u8 8) u22 22) u72 72),Z710,Z710⟩,⟨Z1528,Z5621,Z1528,Z1528⟩,⟨Z2455,Z6753,Z2455,Z2455⟩,⟨Z3206,(R Z7367 u13 13),Z3206,Z3206⟩⟩,⟨⟨(R u65 Z872 65),Z4943,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1653,(R Z5980 u85 85),Z1653,Z1653⟩,⟨(R u36 Z2663 36),Z6830,(R u36 Z2663 36),(R u36 Z2663 36)⟩,⟨Z3310,(R Z7492 u85 85),Z3310,Z3310⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3380,Z7544,(R u1 Z15 1)⟩,⟨Z929,Z4994,Z929,Z929⟩,⟨(R (R (R Z1812 u97 97) u100 100) u103 103),Z6028,(R (R (R Z1812 u97 97) u100 100) u103 103),(R (R (R Z1812 u97 97) u100 100) u103 103)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6862,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u71 Z343 71),Z3743,Z7770,(R u71 Z343 71)⟩,⟨Z1163,Z5183,Z1163,Z1163⟩,⟨(R Z2217 u108 108),Z6368,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2889,Z7001,Z2889,Z2889⟩⟩,⟨⟨Z596,(R (R Z4733 u8 8) u72 72),Z596,Z596⟩,⟨(R u91 Z1392 91),(R Z5457 u22 22),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2389,(R Z6616 u116 116),Z2389,Z2389⟩,⟨(R (R Z3103 u108 108) u116 116),Z7266,(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨(R u71 Z755 71),(R (R Z4845 u8 8) u72 72),(R u71 Z755 71),(R u71 Z755 71)⟩,⟨(R u27 Z1554 27),Z5748,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u121 Z2523 121),(R Z6777 u13 13),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3259,(R (R Z7394 u13 13) u116 116),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3493,(R (R Z7608 u85 85) u116 116),(R u1 Z41 1)⟩,⟨(R u91 Z980 91),Z5043,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1880 37),Z6078,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2804 u102 102),(R Z6901 u13 13),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z462,Z3813,(R Z7792 u116 116),Z462⟩,⟨(R (R Z1225 u8 8) u22 22),(R Z5321 u22 22),(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R u44 Z2236 44),(R Z6426 u85 85),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2930 121),(R Z7027 u116 116),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z666 u69 69),(R (R Z4757 u8 8) u72 72),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1429 91),(R Z5488 u22 22),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2420,(R Z6692 u116 116),Z2420,Z2420⟩,⟨Z3158,(R Z7301 u13 13),Z3158,Z3158⟩⟩,⟨⟨Z789,(R (R Z4883 u8 8) u72 72),Z789,Z789⟩,⟨(R u91 Z1597 91),Z5834,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u98 Z2587 98),Z6795,(R u98 Z2587 98),(R u98 Z2587 98)⟩,⟨Z3276,Z7442,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3551,Z7665,(R u65 Z117 65)⟩,⟨Z1027,(R Z5089 u22 22),Z1027,Z1027⟩,⟨(R (R Z2035 u8 8) u38 38),Z6222,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2845,(R Z6924 u13 13),Z2845,Z2845⟩⟩,⟨⟨Z496,Z3859,(R Z7814 u116 116),Z496⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5371,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2311 101),Z6498,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z2947 57),Z7193,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z698,(R (R Z4787 u8 8) u72 72),Z698,Z698⟩,⟨Z1504,(R Z5507 u22 22),Z1504,Z1504⟩,⟨Z2443,Z6723,Z2443,Z2443⟩,⟨Z3193,(R (R Z7339 u13 13) u116 116),Z3193,Z3193⟩⟩,⟨⟨(R Z824 u72 72),Z4910,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1640,Z5954,Z1640,Z1640⟩,⟨Z2651,(R Z6815 u85 85),Z2651,Z2651⟩,⟨Z3295,(R Z7475 u116 116),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z3614,(R Z7708 u116 116),(R (R Z190 u72 72) u100 100)⟩,⟨Z1136,Z5139,Z1136,Z1136⟩,⟨(R u44 Z2118 44),(R (R Z6280 u13 13) u116 116),(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨Z2867,Z6951,Z2867,Z2867⟩⟩,⟨⟨(R u91 Z546 91),Z3890,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1357,Z5414,Z1357,Z1357⟩,⟨Z2359,Z6580,Z2359,Z2359⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7223 u85 85) u116 116),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z714,(R (R (R Z4806 u8 8) u22 22) u72 72),Z714,Z714⟩,⟨Z1536,Z5647,Z1536,Z1536⟩,⟨Z2469,Z6759,Z2469,Z2469⟩,⟨Z3210,(R Z7372 u13 13),Z3210,Z3210⟩⟩,⟨⟨Z898,Z4948,Z898,Z898⟩,⟨Z1657,Z5994,Z1657,Z1657⟩,⟨(R u36 Z2667 36),(R Z6835 u116 116),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3314,Z7504,Z3314,Z3314⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3417,(R Z7561 u116 116),(R u65 Z19 65)⟩,⟨Z933,Z5022,Z933,Z933⟩,⟨(R (R Z1817 u97 97) u103 103),Z6042,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2780,Z6872,Z2780,Z2780⟩⟩,⟨⟨(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),Z3749,Z7774,(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103)⟩,⟨(R u71 Z1184 71),Z5189,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨Z2222,Z6372,Z2222,Z2222⟩,⟨Z2899,Z7006,Z2899,Z2899⟩⟩,⟨⟨Z608,(R (R Z4738 u8 8) u72 72),Z608,Z608⟩,⟨(R u27 Z1398 27),(R Z5461 u22 22),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2401,Z6624,Z2401,Z2401⟩,⟨(R u57 Z3112 57),Z7270,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u71 Z764 71),(R (R Z4851 u8 8) u72 72),(R u71 Z764 71),(R u71 Z764 71)⟩,⟨(R u27 Z1564 27),Z5752,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2537 u97 97),Z6781,(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨Z3264,(R Z7407 u116 116),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3509,(R (R Z7619 u85 85) u116 116),(R u65 Z64 65)⟩,⟨Z995,Z5055,Z995,Z995⟩,⟨(R (R u37 Z1888 37) u38 38),Z6090,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2815,Z6906,Z2815,Z2815⟩⟩,⟨⟨Z479,Z3818,Z7796,Z479⟩,⟨Z1236,(R Z5326 u22 22),Z1236,Z1236⟩,⟨(R u44 (R u36 Z2240 36) 44),(R Z6442 u85 85),(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,⟨(R u121 Z2934 121),(R Z7031 u116 116),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z671,(R (R Z4763 u8 8) u72 72),Z671,Z671⟩,⟨Z1456,(R Z5493 u22 22),Z1456,Z1456⟩,⟨(R Z2430 u103 103),Z6702,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3174,(R Z7305 u13 13),Z3174,Z3174⟩⟩,⟨⟨(R Z801 u8 8),(R (R Z4887 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1608,Z5849,Z1608,Z1608⟩,⟨Z2616,Z6801,Z2616,Z2616⟩,⟨Z3280,Z7456,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3570,(R Z7678 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1037 u116 116),(R Z5094 u22 22),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R (R (R Z2061 u72 72) u102 102) u103 103),(R Z6236 u13 13),(R (R (R Z2061 u72 72) u102 102) u103 103),(R (R (R Z2061 u72 72) u102 102) u103 103)⟩,⟨(R Z2855 u103 103),(R Z6930 u13 13),(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨Z500,Z3868,Z7834,Z500⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5400,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2320 101),Z6512,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z2953 57),(R Z7198 u116 116),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z702,(R (R Z4793 u8 8) u72 72),Z702,Z702⟩,⟨Z1512,Z5572,Z1512,Z1512⟩,⟨(R u44 Z2447 44),Z6728,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3198,(R Z7348 u13 13),Z3198,Z3198⟩⟩,⟨⟨(R Z828 u72 72),Z4915,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1644,(R Z5965 u13 13),Z1644,Z1644⟩,⟨(R u36 Z2655 36),Z6820,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3301,(R Z7479 u116 116),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3661,(R Z7719 u116 116),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1140,Z5144,Z1140,Z1140⟩,⟨Z2150,Z6314,Z2150,Z2150⟩,⟨Z2871,(R (R Z6967 u85 85) u116 116),Z2871,Z2871⟩⟩,⟨⟨(R u91 Z555 91),Z4093,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1379 91),(R Z5427 u22 22),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2367,(R Z6588 u116 116),Z2367,Z2367⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7239,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z718,(R (R (R Z4812 u8 8) u22 22) u72 72),Z718,Z718⟩,⟨Z1541,Z5689,Z1541,Z1541⟩,⟨Z2476,Z6763,Z2476,Z2476⟩,⟨Z3233,(R Z7376 u13 13),Z3233,Z3233⟩⟩,⟨⟨Z910,(R Z4957 u22 22),Z910,Z910⟩,⟨(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),Z6006,(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102)⟩,⟨(R u37 Z2708 37),Z6848,(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3321,Z7509,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3465,(R Z7579 u85 85),(R u65 Z26 65)⟩,⟨(R u27 Z945 27),Z5032,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u44 (R u36 Z1826 36) 44),Z6054,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨Z2786,Z6876,Z2786,Z2786⟩⟩,⟨⟨(R u1 Z415 1),Z3757,Z7784,(R u1 Z415 1)⟩,⟨Z1201,(R Z5211 u22 22),Z1201,Z1201⟩,⟨(R u44 Z2227 44),(R Z6388 u116 116),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R Z2906 u116 116),Z7011,(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4744 u8 8) u72 72),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u91 Z1421 91),(R Z5474 u22 22),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2405,(R Z6658 u116 116),Z2405,Z2405⟩,⟨(R u121 Z3137 121),Z7285,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z773,(R (R Z4857 u8 8) u72 72),Z773,Z773⟩,⟨(R u91 Z1580 91),Z5799,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2554,Z6787,Z2554,Z2554⟩,⟨Z3268,Z7426,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3522,Z7652,(R u98 (R u65 Z68 65) 98)⟩,⟨Z1005,(R Z5073 u22 22),Z1005,Z1005⟩,⟨(R u37 Z1960 37),Z6174,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2828,Z6912,Z2828,Z2828⟩⟩,⟨⟨Z484,Z3825,Z7806,Z484⟩,⟨Z1245,Z5348,Z1245,Z1245⟩,⟨(R u44 Z2246 44),Z6462,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u121 Z2938 121),(R Z7176 u13 13),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z685,(R (R Z4767 u8 8) u72 72),Z685,Z685⟩,⟨Z1483,(R Z5497 u22 22),Z1483,Z1483⟩,⟨Z2435,Z6714,Z2435,Z2435⟩,⟨Z3180,(R Z7315 u13 13),Z3180,Z3180⟩⟩,⟨⟨Z806,(R (R Z4899 u8 8) u72 72),Z806,Z806⟩,⟨Z1622,Z5853,Z1622,Z1622⟩,⟨(R Z2641 u116 116),Z6805,(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3284,Z7460,Z3284,Z3284⟩⟩⟩,⟨⟨⟨Z149,Z3589,Z7697,Z149⟩,⟨(R Z1041 u116 116),(R Z5100 u22 22),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u121 Z2093 121),(R Z6260 u13 13),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2859,Z6938,Z2859,Z2859⟩⟩,⟨⟨Z507,Z3876,(R Z7838 u116 116),Z507⟩,⟨Z1330,Z5404,Z1330,Z1330⟩,⟨Z2339,Z6522,Z2339,Z2339⟩,⟨(R u121 Z2975 121),Z7203,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z706,(R (R Z4797 u8 8) u72 72),Z706,Z706⟩,⟨(R Z1522 u22 22),Z5591,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2451,Z6749,Z2451,Z2451⟩,⟨Z3202,(R Z7362 u13 13),Z3202,Z3202⟩⟩,⟨⟨(R u1 Z842 1),Z4920,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨Z1649,Z5970,Z1649,Z1649⟩,⟨(R u36 Z2659 36),(R Z6825 u116 116),(R u36 Z2659 36),(R u36 Z2659 36)⟩,⟨Z3305,(R Z7483 u116 116),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u8 8) u22 22) u38 38),Z3670,Z7724,(R (R (R Z270 u8 8) u22 22) u38 38)⟩,⟨(R Z1144 u85 85),Z5168,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2162,Z6326,Z2162,Z2162⟩,⟨Z2875,(R Z6978 u116 116),Z2875,Z2875⟩⟩,⟨⟨Z565,(R Z4315 u22 22),Z565,Z565⟩,⟨(R u91 Z1383 91),(R Z5439 u22 22),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2376 u102 102),Z6596,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u44 Z3066 44),Z7247,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z722,(R (R Z4827 u8 8) u72 72),Z722,Z722⟩,⟨Z1545,Z5732,Z1545,Z1545⟩,⟨(R Z2483 u108 108),(R Z6767 u13 13),(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3240,(R Z7386 u13 13),Z3240,Z3240⟩⟩,⟨⟨Z918,(R Z4962 u22 22),Z918,Z918⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),(R Z6016 u116 116),(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨(R u101 Z2732 101),Z6853,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3353,Z7534,Z3353,Z3353⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3375,Z7541,(R u1 Z7 1)⟩,⟨Z925,Z4980,Z925,Z925⟩,⟨Z1782,Z6023,Z1782,Z1782⟩,⟨Z2753,(R Z6859 u116 116),Z2753,Z2753⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z3727,(R Z7729 u116 116),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1149,Z5176,Z1149,Z1149⟩,⟨Z2207,Z6348,Z2207,Z2207⟩,⟨Z2884,Z6989,Z2884,Z2884⟩⟩,⟨⟨(R u44 Z583 44),Z4667,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1389 91),(R Z5447 u22 22),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2381 u102 102),Z6610,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R Z3100 u116 116),Z7262,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u71 Z752 71),(R (R Z4842 u8 8) u72 72),(R u71 Z752 71),(R u71 Z752 71)⟩,⟨Z1550,Z5737,Z1550,Z1550⟩,⟨(R u57 Z2490 57),(R Z6774 u13 13),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3251,(R Z7391 u13 13),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3475,(R Z7603 u85 85),(R u1 Z37 1)⟩,⟨(R u91 Z973 91),Z5039,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u36 Z1837 36),Z6070,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R Z2800 u102 102),Z6881,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u65 Z450 65),Z3787,Z7789,(R u65 Z450 65)⟩,⟨(R (R Z1222 u8 8) u22 22),(R Z5316 u22 22),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R u44 (R u36 Z2232 36) 44),(R Z6414 u85 85),(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,⟨(R Z2911 u116 116),Z7022,(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨Z648,(R (R Z4752 u8 8) u72 72),Z648,Z648⟩,⟨(R u91 Z1426 91),(R Z5484 u22 22),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2414,Z6686,Z2414,Z2414⟩,⟨(R u121 Z3149 121),(R Z7296 u13 13),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z783,(R (R Z4879 u8 8) u72 72),Z783,Z783⟩,⟨(R u91 Z1591 91),Z5822,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u98 Z2577 98),Z6792,(R u98 Z2577 98),(R u98 Z2577 98)⟩,⟨Z3273,Z7438,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3547,Z7662,(R u1 Z92 1)⟩,⟨Z1018,Z5083,Z1018,Z1018⟩,⟨Z2011,Z6212,Z2011,Z2011⟩,⟨Z2836,(R Z6920 u13 13),Z2836,Z2836⟩⟩,⟨⟨Z491,Z3837,Z7811,Z491⟩,⟨(R Z1253 u72 72),Z5366,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u101 Z2304 101),Z6482,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2943 121),(R Z7186 u13 13),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z690,(R (R (R Z4784 u8 8) u22 22) u72 72),Z690,Z690⟩,⟨Z1500,(R Z5504 u22 22),Z1500,Z1500⟩,⟨(R u44 Z2440 44),Z6719,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3187,(R Z7334 u13 13),Z3187,Z3187⟩⟩,⟨⟨Z816,Z4904,Z816,Z816⟩,⟨Z1634,Z5870,Z1634,Z1634⟩,⟨Z2648,(R Z6812 u85 85),Z2648,Z2648⟩,⟨Z3291,Z7466,Z3291,Z3291⟩⟩⟩,⟨⟨⟨Z181,Z3602,Z7703,Z181⟩,⟨Z1133,Z5123,Z1133,Z1133⟩,⟨(R u121 Z2109 121),(R Z6270 u13 13),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2864,Z6945,Z2864,Z2864⟩⟩,⟨⟨Z512,Z3884,Z7847,Z512⟩,⟨Z1354,Z5410,Z1354,Z1354⟩,⟨(R Z2355 u38 38),Z6570,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z2980 121),(R Z7218 u85 85),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z711,(R (R (R Z4802 u8 8) u22 22) u72 72),Z711,Z711⟩,⟨Z1533,Z5628,Z1533,Z1533⟩,⟨Z2463,Z6755,Z2463,Z2463⟩,⟨Z3207,(R Z7368 u13 13),Z3207,Z3207⟩⟩,⟨⟨(R Z878 u85 85),Z4945,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1654,Z5982,Z1654,Z1654⟩,⟨(R u36 Z2664 36),Z6831,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3311,(R Z7493 u85 85),Z3311,Z3311⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3412,Z7545,(R u1 Z16 1)⟩,⟨Z930,Z5004,Z930,Z930⟩,⟨(R (R (R Z1813 u97 97) u100 100) u103 103),Z6034,(R (R (R Z1813 u97 97) u100 100) u103 103),(R (R (R Z1813 u97 97) u100 100) u103 103)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6869,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R (R u71 (R Z347 u69 69) 71) u72 72),Z3745,Z7771,(R (R u71 (R Z347 u69 69) 71) u72 72)⟩,⟨(R u71 Z1180 71),Z5184,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R Z2219 u108 108),Z6369,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2893,Z7003,Z2893,Z2893⟩⟩,⟨⟨Z602,(R (R Z4735 u8 8) u72 72),Z602,Z602⟩,⟨(R u91 Z1393 91),(R Z5458 u22 22),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2392,Z6618,Z2392,Z2392⟩,⟨Z3105,Z7267,Z3105,Z3105⟩⟩,⟨⟨(R u71 Z758 71),(R (R Z4847 u8 8) u72 72),(R u71 Z758 71),(R u71 Z758 71)⟩,⟨(R u27 Z1558 27),Z5749,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u121 Z2525 121),(R Z6778 u13 13),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3260,(R Z7396 u13 13),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3495,(R Z7609 u85 85),(R u1 Z43 1)⟩,⟨(R u91 Z982 91),Z5047,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1881 37),Z6082,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R Z2805 u102 102),Z6902,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z469,Z3814,(R Z7793 u116 116),Z469⟩,⟨(R (R Z1227 u8 8) u22 22),(R Z5322 u22 22),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R u44 (R u36 Z2237 36) 44),(R Z6430 u85 85),(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,⟨(R u121 Z2931 121),Z7028,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z668 u69 69),(R (R Z4760 u8 8) u72 72),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1430 91),(R Z5490 u22 22),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2421,(R Z6694 u116 116),Z2421,Z2421⟩,⟨Z3166,(R Z7302 u13 13),Z3166,Z3166⟩⟩,⟨⟨Z796,(R (R Z4884 u8 8) u72 72),Z796,Z796⟩,⟨(R u91 Z1598 91),Z5836,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2589 u116 116),Z6797,(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3277,Z7443,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3563,Z7666,(R u65 Z118 65)⟩,⟨Z1029,(R Z5090 u22 22),Z1029,Z1029⟩,⟨(R (R (R Z2058 u100 100) u102 102) u103 103),Z6224,(R (R (R Z2058 u100 100) u102 102) u103 103),(R (R (R Z2058 u100 100) u102 102) u103 103)⟩,⟨Z2847,(R Z6926 u13 13),Z2847,Z2847⟩⟩,⟨⟨Z497,Z3860,Z7815,Z497⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5372,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2313 101),Z6500,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2948 57),Z7194,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z699,(R (R Z4788 u8 8) u72 72),Z699,Z699⟩,⟨Z1506,(R Z5508 u22 22),Z1506,Z1506⟩,⟨Z2444,Z6725,Z2444,Z2444⟩,⟨Z3194,(R Z7344 u13 13),Z3194,Z3194⟩⟩,⟨⟨(R Z825 u72 72),Z4912,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1641,Z5956,Z1641,Z1641⟩,⟨Z2652,(R Z6816 u85 85),Z2652,Z2652⟩,⟨Z3296,Z7476,Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3619,Z7709,(R Z191 u100 100)⟩,⟨Z1137,Z5140,Z1137,Z1137⟩,⟨(R u44 Z2129 44),(R Z6284 u13 13),(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨Z2868,(R Z6955 u116 116),Z2868,Z2868⟩⟩,⟨⟨(R u91 Z548 91),Z3891,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1358,Z5415,Z1358,Z1358⟩,⟨Z2361,Z6582,Z2361,Z2361⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7229,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z715,(R (R (R Z4809 u8 8) u22 22) u72 72),Z715,Z715⟩,⟨Z1537,Z5648,Z1537,Z1537⟩,⟨Z2470,(R Z6760 u116 116),Z2470,Z2470⟩,⟨Z3211,(R (R Z7373 u13 13) u116 116),Z3211,Z3211⟩⟩,⟨⟨(R Z904 u22 22),Z4949,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1658,Z5996,Z1658,Z1658⟩,⟨Z2700,Z6836,Z2700,Z2700⟩,⟨Z3315,Z7506,Z3315,Z3315⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3418,(R Z7562 u116 116),(R u65 Z21 65)⟩,⟨Z934,Z5025,Z934,Z934⟩,⟨(R u44 (R u36 Z1823 36) 44),Z6046,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨Z2781,Z6873,Z2781,Z2781⟩⟩,⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),Z3750,Z7775,(R (R u71 (R Z352 u69 69) 71) u103 103)⟩,⟨(R u71 Z1193 71),Z5190,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u44 Z2224 44),Z6378,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z2900,Z7007,Z2900,Z2900⟩⟩,⟨⟨Z612,(R (R Z4739 u8 8) u72 72),Z612,Z612⟩,⟨(R u27 Z1399 27),(R Z5462 u22 22),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2402,Z6626,Z2402,Z2402⟩,⟨(R u57 Z3118 57),Z7271,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u71 Z765 71),(R (R Z4852 u8 8) u72 72),(R u71 Z765 71),(R u71 Z765 71)⟩,⟨(R u27 Z1566 27),Z5789,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2541,Z6782,Z2541,Z2541⟩,⟨Z3265,(R Z7415 u85 85),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3517,Z7634,(R u98 (R u65 Z65 65) 98)⟩,⟨Z1001,(R Z5058 u22 22),Z1001,Z1001⟩,⟨(R u101 Z1901 101),Z6092,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2819,Z6908,Z2819,Z2819⟩⟩,⟨⟨Z480,Z3820,Z7803,Z480⟩,⟨Z1238,Z5334,Z1238,Z1238⟩,⟨(R u44 (R u36 Z2241 36) 44),(R Z6446 u85 85),(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,⟨(R u121 Z2935 121),(R Z7032 u116 116),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z682,(R (R Z4764 u8 8) u72 72),Z682,Z682⟩,⟨(R Z1470 u13 13),(R Z5494 u22 22),(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨(R Z2432 u103 103),Z6704,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3175,(R Z7306 u13 13),Z3175,Z3175⟩⟩,⟨⟨(R Z802 u8 8),(R (R Z4888 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1614,Z5850,Z1614,Z1614⟩,⟨Z2618,(R Z6802 u116 116),Z2618,Z2618⟩,⟨Z3281,(R Z7457 u116 116),Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3572,(R Z7682 u116 116),(R u65 Z129 65)⟩,⟨(R Z1038 u116 116),(R Z5095 u22 22),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R (R (R Z2063 u72 72) u100 100) u102 102),(R Z6238 u13 13),(R (R (R Z2063 u72 72) u100 100) u102 102),(R (R (R Z2063 u72 72) u100 100) u102 102)⟩,⟨(R Z2856 u103 103),Z6934,(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨Z501,Z3873,Z7835,Z501⟩,⟨Z1307,Z5401,Z1307,Z1307⟩,⟨(R u101 Z2322 101),Z6514,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z2956 57),Z7199,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z703,(R (R Z4794 u8 8) u72 72),Z703,Z703⟩,⟨Z1513,Z5574,Z1513,Z1513⟩,⟨(R u44 Z2448 44),Z6729,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3199,(R (R Z7349 u13 13) u116 116),Z3199,Z3199⟩⟩,⟨⟨(R Z829 u72 72),Z4916,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1646,(R Z5966 u13 13),Z1646,Z1646⟩,⟨Z2656,Z6821,Z2656,Z2656⟩,⟨Z3302,Z7480,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z3663,Z7721,(R u37 (R u1 Z213 1) 37)⟩,⟨Z1141,Z5145,Z1141,Z1141⟩,⟨(R u98 Z2152 98),Z6316,(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨Z2872,Z6973,Z2872,Z2872⟩⟩,⟨⟨(R u91 Z557 91),Z4095,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1380 91),(R Z5431 u22 22),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2368,Z6590,Z2368,Z2368⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7242,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z719,(R (R Z4819 u8 8) u72 72),Z719,Z719⟩,⟨Z1542,Z5691,Z1542,Z1542⟩,⟨Z2477,(R Z6764 u13 13),Z2477,Z2477⟩,⟨Z3234,(R Z7383 u13 13),Z3234,Z3234⟩⟩,⟨⟨Z913,(R Z4958 u22 22),Z913,Z913⟩,⟨(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),Z6008,(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102)⟩,⟨(R u37 Z2710 37),Z6850,(R u37 Z2710 37),(R u37 Z2710 37)⟩,⟨Z3326,(R Z7518 u116 116),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3469,(R (R Z7584 u85 85) u116 116),(R u65 Z31 65)⟩,⟨(R u91 Z964 91),Z5033,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u44 (R u36 Z1827 36) 44),Z6058,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨Z2788,Z6877,Z2788,Z2788⟩⟩,⟨⟨(R u65 Z434 65),Z3763,Z7785,(R u65 Z434 65)⟩,⟨Z1206,Z5261,Z1206,Z1206⟩,⟨(R u44 (R u36 Z2228 36) 44),Z6390,(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,⟨(R Z2907 u116 116),(R Z7012 u116 116),(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4747 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1422 91),(R Z5477 u22 22),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2406,Z6666,Z2406,Z2406⟩,⟨(R u121 Z3138 121),(R Z7287 u116 116),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z777,(R (R Z4858 u8 8) u72 72),Z777,Z777⟩,⟨(R u91 Z1584 91),Z5811,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2559,Z6788,Z2559,Z2559⟩,⟨Z3269,Z7428,Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3524,Z7654,(R u65 Z69 65)⟩,⟨Z1007,Z5074,Z1007,Z1007⟩,⟨(R u37 Z1961 37),Z6198,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2829,(R Z6913 u116 116),Z2829,Z2829⟩⟩,⟨⟨Z485,Z3828,Z7807,Z485⟩,⟨Z1249,Z5350,Z1249,Z1249⟩,⟨Z2276,Z6464,Z2276,Z2276⟩,⟨(R u121 Z2939 121),(R Z7177 u13 13),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z686,(R (R Z4776 u8 8) u72 72),Z686,Z686⟩,⟨(R Z1494 u85 85),(R Z5498 u22 22),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u44 Z2436 44),(R Z6715 u13 13),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3181,(R (R Z7316 u13 13) u116 116),Z3181,Z3181⟩⟩,⟨⟨Z807,(R (R Z4900 u8 8) u72 72),Z807,Z807⟩,⟨Z1623,Z5854,Z1623,Z1623⟩,⟨(R Z2642 u116 116),(R Z6806 u85 85),(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3285,Z7462,Z3285,Z3285⟩⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3591,Z7699,(R u36 Z151 36)⟩,⟨(R Z1065 u22 22),(R Z5101 u22 22),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R u121 Z2096 121),(R Z6261 u13 13),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2860,Z6940,Z2860,Z2860⟩⟩,⟨⟨Z508,Z3879,(R Z7839 u116 116),Z508⟩,⟨Z1331,Z5405,Z1331,Z1331⟩,⟨(R Z2350 u38 38),Z6524,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z2976 121),Z7206,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z707,(R (R Z4798 u8 8) u72 72),Z707,Z707⟩,⟨(R Z1524 u22 22),Z5594,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u44 Z2452 44),Z6750,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3203,(R Z7364 u13 13),Z3203,Z3203⟩⟩,⟨⟨(R u1 Z849 1),(R Z4922 u22 22),(R u1 Z849 1),(R u1 Z849 1)⟩,⟨Z1650,Z5974,Z1650,Z1650⟩,⟨Z2660,Z6826,Z2660,Z2660⟩,⟨Z3306,(R Z7484 u116 116),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R (R (R Z271 u8 8) u22 22) u38 38),Z3689,Z7725,(R (R (R Z271 u8 8) u22 22) u38 38)⟩,⟨(R Z1145 u85 85),Z5172,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u98 Z2163 98),Z6330,(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨Z2876,Z6983,Z2876,Z2876⟩⟩,⟨⟨Z570,(R Z4343 u22 22),Z570,Z570⟩,⟨(R u91 Z1384 91),(R Z5440 u22 22),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2377 u102 102),Z6598,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u44 Z3069 44),Z7257,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z723,(R (R Z4831 u8 8) u72 72),Z723,Z723⟩,⟨Z1546,Z5733,Z1546,Z1546⟩,⟨(R Z2484 u108 108),(R Z6768 u13 13),(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3241,(R Z7387 u13 13),Z3241,Z3241⟩⟩,⟨⟨Z920,(R Z4963 u22 22),Z920,Z920⟩,⟨Z1765,Z6018,Z1765,Z1765⟩,⟨(R u101 Z2734 101),Z6854,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3355,(R Z7535 u116 116),Z3355,Z3355⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41293 ok41293)
