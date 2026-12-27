import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s39950 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326211) (lf 5682263785514463297550) (lf 57349)) (node (lf 15101075601) (lf 1035935127954047016) (lf 8781641079862801956934) (lf 15101075601)) (node (lf 1441222253865320496) (lf 9150422816960100646942) (lf 1441222253865320496) (lf 1441222253865320496)) (node (lf 136905372803303) (lf 108859637678148) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 92919001391241) (lf 3522871) (lf 9445723835731228196878) (lf 92919001391241)) (node (lf 12550774947) (lf 123158725681248) (lf 12550774947) (lf 12550774947)) (node (lf 7449747535) (lf 7822257252446690033710) (lf 7449747535) (lf 7449747535)) (node (lf 13503584176538181550126) (lf 17180917879) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 29139004497941) (lf 3441003) (lf 8781650059574266019860) (lf 29139004497941)) (node (lf 97318390276241) (lf 1008911879311720512) (lf 97318390276241) (lf 97318390276241)) (node (lf 14832853203) (lf 693629112828510216) (lf 14832853203) (lf 14832853203)) (node (lf 16712114405) (lf 8781442887394336833544) (lf 16712114405) (lf 16712114405))) (node (node (lf 981886983818403986) (lf 136352529252472) (lf 1071953475720052784) (lf 981886983818403986)) (node (lf 12953526425) (lf 6420178592157042720796) (lf 12953526425) (lf 12953526425)) (node (lf 1585337444088922204) (lf 1044933529370951694) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 17249050845) (lf 8707529812508821061644) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 1335443) (lf 3211535) (lf 8191048001141289992206) (lf 1335443)) (node (lf 6778429485) (lf 1035935128222482476) (lf 1044956066809086032) (lf 6778429485)) (node (lf 581699) (lf 7084387486198430908456) (lf 581699) (lf 581699)) (node (lf 9150666052579048063144) (lf 127555362160708) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1206988891270258698) (lf 3293509) (lf 8117261028144852451348) (lf 1206988891270258698)) (node (lf 15906218125) (lf 1008923977362178134) (lf 15906218125) (lf 15906218125)) (node (lf 184724396580942) (lf 1144046258828066868) (lf 184724396580942) (lf 184724396580942)) (node (lf 132507192107185) (lf 630578719186059272) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7822122132367603810436) (lf 3539315) (lf 999883785980379162) (lf 7822122132367603810436)) (node (lf 483379) (lf 1117015862554853472) (lf 483379) (lf 483379)) (node (lf 12839366271999406669852) (lf 1112518859460280328) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2023655) (lf 9127460872) (lf 2023655) (lf 2023655))) (node (node (lf 14832345243) (lf 131954482806808) (lf 13288128580) (lf 14832345243)) (node (lf 12953542829) (lf 1080958479038251036) (lf 12953542829) (lf 12953542829)) (node (lf 59930430971973) (lf 81371847065620) (lf 59930430971973) (lf 59930430971973)) (node (lf 141304358756543) (lf 8560081960708442816524) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 10000343173) (lf 3195163) (lf 9530015758) (lf 10000343173)) (node (lf 15503515811) (lf 1135014320159031342) (lf 140752253354076) (lf 15503515811)) (node (lf 8486430125394151096454) (lf 1117002670025932840) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846282987) (lf 1466448) (lf 16846282987) (lf 16846282987))) (node (node (lf 87420906365063) (lf 3293521) (lf 990873288056537108) (lf 87420906365063)) (node (lf 16040468655) (lf 1117018065000661092) (lf 16040468655) (lf 16040468655)) (node (lf 12544308434414017740820) (lf 1144037464077221984) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1007715) (lf 8559928836122088685576) (lf 1007715) (lf 1007715))) (node (node (lf 10671546503) (lf 3539325) (lf 120956614574106) (lf 10671546503)) (node (lf 417815) (lf 8264843990133075312664) (lf 417815) (lf 417815)) (node (lf 53332690034775) (lf 9395658764) (lf 53332690034775) (lf 53332690034775)) (node (lf 2056315) (lf 9445723832432693313544) (lf 2056315) (lf 2056315))) (node (node (lf 52231030431759) (lf 1008913529384468508) (lf 15838576708) (lf 52231030431759)) (node (lf 16980025501) (lf 9150395794262824747036) (lf 16980025501) (lf 16980025501)) (node (lf 1892455) (lf 1044919782925033498) (lf 1892455) (lf 1892455)) (node (lf 70926889394241) (lf 8560181039900245147660) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 10134610055) (lf 3359023) (lf 990869989521752078) (lf 10134610055)) (node (lf 97318121824393) (lf 131954483085370) (lf 8781695136252470034526) (lf 97318121824393)) (node (lf 1794253) (lf 9150449846254446313516) (lf 1794253) (lf 1794253)) (node (lf 139104396091565) (lf 140754065293392) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 11879456905) (lf 3318163) (lf 999880487445594132) (lf 11879456905)) (node (lf 35737416622125) (lf 109961632940060) (lf 35737416622125) (lf 35737416622125)) (node (lf 122609976631447) (lf 9298276029010826690656) (lf 122609976631447) (lf 122609976631447)) (node (lf 1859795) (lf 7305604282303086018568) (lf 1859795) (lf 1859795))) (node (node (lf 12416393365) (lf 107212988088350) (lf 11811717168) (lf 12416393365)) (node (lf 9076653869361316282518) (lf 8264952076524132401176) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 140202699612319) (lf 1112485874513608718) (lf 140202699612319) (lf 140202699612319)) (node (lf 70926889607261) (lf 78074720927756) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 10671595665) (lf 1116999920575774750) (lf 1153052355081388100) (lf 10671595665)) (node (lf 8523341871) (lf 1080987066340999196) (lf 8523341871) (lf 8523341871)) (node (lf 9076843046387410583718) (lf 11812134960) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 141304224686273) (lf 140746884644876) (lf 141304224686273) (lf 141304224686273))))) (node (node (node (node (lf 155655) (lf 3383707) (lf 666610815545278478) (lf 155655)) (node (lf 1008911880251736208) (lf 1116985074618228776) (lf 8781650087062056714310) (lf 1008911880251736208)) (node (lf 1581247) (lf 9298167906335885885470) (lf 1581247) (lf 1581247)) (node (lf 136904835915945) (lf 7986610244) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 6198790635083801870468) (lf 3506491) (lf 9445732842930482954254) (lf 6198790635083801870468)) (node (lf 128655344107682) (lf 16107765955) (lf 128655344107682) (lf 128655344107682)) (node (lf 5302181903) (lf 1144024268192858158) (lf 5302181903) (lf 5302181903)) (node (lf 140203907735759) (lf 1071977664975962163) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 46732801187861) (lf 3244397) (lf 8781713109969049321492) (lf 46732801187861)) (node (lf 106114751733905) (lf 1135012668878323776) (lf 106114751733905) (lf 106114751733905)) (node (lf 16846151899) (lf 135798813392904) (lf 16846151899) (lf 16846151899)) (node (lf 16980549845) (lf 990866690986770440) (lf 16980549845) (lf 16980549845))) (node (node (lf 51129237069845) (lf 878288798956634136) (lf 129754184122416) (lf 51129237069845)) (node (lf 16711622809) (lf 8264852999531353325596) (lf 16711622809) (lf 16711622809)) (node (lf 17248821469) (lf 1071955127135223822) (lf 17248821469) (lf 17248821469)) (node (lf 16980484317) (lf 7305604284502109274124) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 1089541) (lf 3326223) (lf 9445426598155821203470) (lf 1089541)) (node (lf 10773348927599102148612) (lf 1116999921515298860) (lf 1044957166320730192) (lf 10773348927599102148612)) (node (lf 1728707) (lf 9297996775047603634216) (lf 1728707) (lf 1728707)) (node (lf 1925227) (lf 130853897093188) (lf 1925227) (lf 1925227))) (node (node (lf 112711552868493) (lf 3227975) (lf 792714902841458708) (lf 112711552868493)) (node (lf 15906218125) (lf 1135024766928781398) (lf 15906218125) (lf 15906218125)) (node (lf 5839167571) (lf 9150620990736868098106) (lf 5839167571) (lf 5839167571)) (node (lf 141303419347177) (lf 8559919828922833928200) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 7822230220957885309060) (lf 3424633) (lf 1153006175592677402) (lf 7822230220957885309060)) (node (lf 1532083) (lf 138554572406908) (lf 1532083) (lf 1532083)) (node (lf 139103053766869) (lf 806229005090111500) (lf 139103053766869) (lf 139103053766869)) (node (lf 13872528070710259515496) (lf 1062924286098538504) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1286285) (lf 878288799225069596) (lf 1062958370958917700) (lf 1286285)) (node (lf 12550840477) (lf 7895990175650529263644) (lf 12550840477) (lf 12550840477)) (node (lf 7852630117) (lf 1112518860265586708) (lf 7852630117) (lf 7852630117)) (node (lf 9445881521099733975230) (lf 76971183210508) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1006706695) (lf 3375389) (lf 1062927584633323534) (lf 1006706695)) (node (lf 1384489) (lf 1008913530995081268) (lf 140752387571806) (lf 1384489)) (node (lf 15570903238) (lf 9150593959243499175976) (lf 15570903238) (lf 15570903238)) (node (lf 1941613) (lf 122052099571763) (lf 1941613) (lf 1941613))) (node (node (lf 927837190414786694) (lf 3490133) (lf 1071938082557165588) (lf 927837190414786694)) (node (lf 131404458762415) (lf 1117019164512288870) (lf 131404458762415) (lf 131404458762415)) (node (lf 120960574963860) (lf 1144039663100477540) (lf 120960574963860) (lf 120960574963860)) (node (lf 111830139851395718072385586) (lf 5682263782215928414216) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 13745439023113) (lf 3441023) (lf 130852219371546) (lf 13745439023113)) (node (lf 1564857) (lf 6198817661073102192664) (lf 1564857) (lf 1564857)) (node (lf 69825498701855) (lf 990890333708189708) (lf 69825498701855) (lf 69825498701855)) (node (lf 8523833403) (lf 9445732839631948070920) (lf 8523833403) (lf 8523833403))) (node (node (lf 10671579287) (lf 1116999920441557020) (lf 1044956066809086020) (lf 10671579287)) (node (lf 1135012671697354908) (lf 8264979100320919928860) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 61029808136231) (lf 1071941381091909658) (lf 61029808136231) (lf 61029808136231)) (node (lf 141304359002353) (lf 9395896332) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 13356032135) (lf 3211569) (lf 1071934784022380558) (lf 13356032135)) (node (lf 128105521225897) (lf 109964250579008) (lf 9445795942803289505896) (lf 128105521225897)) (node (lf 1925327) (lf 1035937877001551916) (lf 1925327) (lf 1925327)) (node (lf 9298240007368016167084) (lf 16577691740) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1812127763) (lf 3514795) (lf 1153002877057892372) (lf 1812127763)) (node (lf 11215908654132681343016) (lf 109962438246440) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1108007568553951382) (lf 1144052859924365436) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2007157) (lf 8191047997842755108872) (lf 2007157) (lf 2007157))) (node (node (lf 1269787) (lf 107214464483380) (lf 1062946276330995760) (lf 1269787)) (node (lf 8120639541) (lf 7822257240352062128152) (lf 8120639541) (lf 8120639541)) (node (lf 9371954918371161194702) (lf 1112497969141694478) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 14020088513050675347548) (lf 8707502790911056789516) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 15100797081) (lf 878297596123529256) (lf 1044943972181082182) (lf 15100797081)) (node (lf 12819325103) (lf 9150620974244193681436) (lf 12819325103) (lf 12819325103)) (node (lf 66527500755045) (lf 999895880608145456) (lf 66527500755045) (lf 66527500755045)) (node (lf 141303419248833) (lf 8781641047976964751372) (lf 141303419248833) (lf 141303419248833))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326217) (lf 8781316789903305113614) (lf 77978150488493595035746308)) (node (lf 1368227) (lf 878297596391964716) (lf 9445795924111591833670) (lf 1368227)) (node (lf 1581233) (lf 6862972514117985091624) (lf 1581233) (lf 1581233)) (node (lf 132506789388457) (lf 974916) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 7379454317793767399558) (lf 3408193) (lf 8781713106670514438158) (lf 7379454317793767399558)) (node (lf 7315267629) (lf 963886881576763476) (lf 7315267629) (lf 7315267629)) (node (lf 14966972615) (lf 8486340042399976734772) (lf 14966972615) (lf 14966972615)) (node (lf 9372026984762366017742) (lf 1112518865231642718) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 99516071190675) (lf 3211631) (lf 792718202181648410) (lf 99516071190675)) (node (lf 7084346957107568115856) (lf 125357748519012) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 9224371956933029675162) (lf 135798813491208) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16443416757) (lf 1071931485487398920) (lf 16443416757) (lf 16443416757))) (node (node (lf 1279072873654468620) (lf 878300893584719896) (lf 8560280138883256778800) (lf 1279072873654468620)) (node (lf 11585104751532957909018) (lf 6641584557038233780252) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15504023779) (lf 806229005626982420) (lf 15504023779) (lf 15504023779)) (node (lf 70927023595583) (lf 8559982881516640485388) (lf 70927023595583) (lf 70927023595583)))) (node (node (node (lf 4630585349) (lf 3227925) (lf 96766553096206) (lf 4630585349)) (node (lf 3154452519) (lf 878307492130979886) (lf 1153049056546455632) (lf 3154452519)) (node (lf 11953940565910645915652) (lf 9150449844055423057960) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449960547) (lf 108857020432435) (lf 7449960547) (lf 7449960547))) (node (node (lf 918828892453732493) (lf 3244363) (lf 8117360107336654782484) (lf 918828892453732493)) (node (lf 61026184060943) (lf 131956429316192) (lf 61026184060943) (lf 61026184060943)) (node (lf 14698586323) (lf 1117024661869101120) (lf 14698586323) (lf 14698586323)) (node (lf 1153054011731837160) (lf 5460875831733246869512) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 2080563219) (lf 3539321) (lf 8781541976481743814682) (lf 2080563219)) (node (lf 11363716797751741530132) (lf 1144052853481914492) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 139103322218653) (lf 792710508217499660) (lf 139103322218653) (lf 139103322218653)) (node (lf 13872528070710259417144) (lf 127552476479496) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 121506572181645) (lf 783712101566103580) (lf 120952453726276) (lf 121506572181645)) (node (lf 16980074653) (lf 9150368772665060474908) (lf 16980074653) (lf 16980074653)) (node (lf 130307766132963) (lf 98416626008090) (lf 130307766132963) (lf 130307766132963)) (node (lf 70927023841401) (lf 1044912086343778316) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1543626759) (lf 3408159) (lf 108861181181966) (lf 1543626759)) (node (lf 3825606697) (lf 1116999922052169780) (lf 130857722298476) (lf 3825606697)) (node (lf 127556839325832) (lf 1144046258022760488) (lf 127556839325832) (lf 127556839325832)) (node (lf 1639370194860933164) (lf 127555362160720) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 9731956877) (lf 3473751) (lf 8117459186528457113620) (lf 9731956877)) (node (lf 12819226767) (lf 138554572824700) (lf 12819226767) (lf 12819226767)) (node (lf 134155184283796) (lf 138554572865660) (lf 134155184283796) (lf 134155184283796)) (node (lf 2007251) (lf 666607517010395144) (lf 2007251) (lf 2007251))) (node (node (lf 1261038683667218452) (lf 3342721) (lf 8707863086577828479002) (lf 1261038683667218452)) (node (lf 1466535) (lf 8264852997332330070040) (lf 1466535) (lf 1466535)) (node (lf 105784551419033653416149022) (lf 1062926485121556492) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 16980599003) (lf 8781713103371979554824) (lf 16980599003) (lf 16980599003))) (node (node (lf 10671546511) (lf 878296495940796446) (lf 1044957166320730180) (lf 10671546511)) (node (lf 4362592315) (lf 1080969474154692636) (lf 4362592315) (lf 4362592315)) (node (lf 128108608643271) (lf 891811144321777712) (lf 128108608643271) (lf 128108608643271)) (node (lf 141304358969537) (lf 1062926485121794060) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 1188963496369373188) (lf 3391797) (lf 127552879132686) (lf 1188963496369373188)) (node (lf 1044936280432255142) (lf 1026927930309902400) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1053962173398220994) (lf 8265096202707324796972) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 9298240007367613317292) (lf 15570108467) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14161191059) (lf 3408231) (lf 129752305074196) (lf 14161191059)) (node (lf 1369129474381414440) (lf 1008900884195442732) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1794139) (lf 98418102820912) (lf 1794139) (lf 1794139)) (node (lf 8121131061) (lf 792708305771692040) (lf 8121131061) (lf 8121131061))) (node (node (lf 32437673615379) (lf 116561319952468) (lf 8117459201921619902512) (lf 32437673615379)) (node (lf 3825541145) (lf 9297996766251510611992) (lf 3825541145) (lf 3825541145)) (node (lf 9371954918370892693662) (lf 9529876494) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 139105067180253) (lf 6493920523659648335884) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10537345169) (lf 864783491928686632) (lf 120959567364166) (lf 10537345169)) (node (lf 17114325167) (lf 8412471989217083588638) (lf 17114325167) (lf 17114325167)) (node (lf 1621361843598311524) (lf 1044933531652653104) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 9482770506746634698944) (lf 8781650055176219508748) (lf 9482770506746634698944) (lf 9482770506746634698944))))) (node (node (node (node (lf 1597573) (lf 3260685) (lf 7305604285601620901902) (lf 1597573)) (node (lf 6778363939) (lf 954870334929666092) (lf 15838576720) (lf 6778363939)) (node (lf 17248559289) (lf 8264952085320225423400) (lf 17248559289) (lf 17248559289)) (node (lf 136905372803273) (lf 120954265763908) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 221195) (lf 3178821) (lf 693635711039127572) (lf 221195)) (node (lf 11879686285) (lf 131955624009812) (lf 11879686285) (lf 11879686285)) (node (lf 14966972559) (lf 8265096207105371308084) (lf 14966972559) (lf 14966972559)) (node (lf 9372026984762097385646) (lf 5239505895649074839560) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 117108257235077) (lf 3482023) (lf 891797393312874522) (lf 117108257235077)) (node (lf 8855301943827497287824) (lf 1026937272937513044) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 53332555767837) (lf 990866690986631176) (lf 53332555767837) (lf 53332555767837)) (node (lf 974951) (lf 8191246156226359771144) (lf 974951) (lf 974951))) (node (node (lf 14832345243) (lf 954870333587488792) (lf 8707863098672456384560) (lf 14832345243)) (node (lf 1532059) (lf 7822176177757792567324) (lf 1532059) (lf 1532059)) (node (lf 8634112179769926238370) (lf 792714906264010772) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141304358985967) (lf 7305703363693911605260) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 172037) (lf 3424537) (lf 8707655914397899292686) (lf 172037)) (node (lf 6912532487) (lf 1026927929101942830) (lf 122060555403356) (lf 6912532487)) (node (lf 98531217821735768159698950) (lf 1008916278968844328) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906726115) (lf 999907980940656710) (lf 15906726115) (lf 15906726115))) (node (node (lf 9961593097067773902854) (lf 3178833) (lf 8781442893991406600212) (lf 9961593097067773902854)) (node (lf 91277957943850287122137102) (lf 1135030264486920288) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 51132995625029) (lf 131955624050772) (lf 51132995625029) (lf 51132995625029)) (node (lf 1153054011731804336) (lf 639585919246123016) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 10268893319) (lf 3391869) (lf 1044919782925271066) (lf 10268893319)) (node (lf 1098979476296319124) (lf 6641530511643681980440) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9298167940976811278492) (lf 891789700019830796) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 9445854497302812360888) (lf 8191345235418162102280) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 17044242358287) (lf 878307490923020316) (lf 130849266335812) (lf 17044242358287)) (node (lf 12953428125) (lf 7896017197248293535772) (lf 12953428125) (lf 12953428125)) (node (lf 129757943210210) (lf 98416626106394) (lf 129757943210210) (lf 129757943210210)) (node (lf 70927023808577) (lf 891789697402585100) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 9597689991) (lf 3227941) (lf 8707754993589701623822) (lf 9597689991)) (node (lf 7046766601) (lf 109964250529850) (lf 9445732885811436437596) (lf 7046766601)) (node (lf 876635) (lf 900815594528817196) (lf 876635) (lf 876635)) (node (lf 139104396091627) (lf 130849266335795) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11879456911) (lf 3277149) (lf 8781541973183208931348) (lf 11879456911)) (node (lf 131404458745999) (lf 1144052856904466556) (lf 131404458745999) (lf 131404458745999)) (node (lf 12618104422856248672278) (lf 9298185957018279116896) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2023603) (lf 8707529810309797806088) (lf 2023603) (lf 2023603))) (node (node (lf 10268893333) (lf 123158389325835) (lf 8781713113267584204826) (lf 10268893333)) (node (lf 2023615) (lf 8264898033328603856920) (lf 2023615) (lf 2023615)) (node (lf 123710025162911) (lf 666610813599121422) (lf 123710025162911) (lf 123710025162911)) (node (lf 17114816699) (lf 6493893502061884063756) (lf 17114816699) (lf 17114816699))) (node (node (lf 14966841503) (lf 954870333990141982) (lf 1062977062656868420) (lf 14966841503)) (node (lf 4228341807) (lf 8265096193911231774748) (lf 4228341807) (lf 4228341807)) (node (lf 131407143526599) (lf 96765009854512) (lf 131407143526599) (lf 131407143526599)) (node (lf 141304224751857) (lf 122055186694156) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 84122371432583) (lf 3359031) (lf 8191345238716696985614) (lf 84122371432583)) (node (lf 1044936280432255112) (lf 1135014321366990912) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 129757137707148) (lf 9372062976718496792620) (lf 129757137707148) (lf 129757137707148)) (node (lf 69826438291503) (lf 15972810803) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1220629) (lf 3539303) (lf 8707854076080038838292) (lf 1220629)) (node (lf 97318524493969) (lf 131953073455150) (lf 97318524493969) (lf 97318524493969)) (node (lf 6241869851) (lf 806221308240166920) (lf 6241869851) (lf 6241869851)) (node (lf 7852564565) (lf 8117360100739585015816) (lf 7852564565) (lf 7852564565))) (node (node (lf 120409073901723) (lf 126456924602470) (lf 990888681219424304) (lf 120409073901723)) (node (lf 12416622761) (lf 9150593950447406153752) (lf 12416622761) (lf 12416622761)) (node (lf 70925010329693) (lf 990890333842407438) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304224719069) (lf 81373255860236) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 15101075613) (lf 954870334661230632) (lf 130855172161606) (lf 15101075613)) (node (lf 70922862534705) (lf 9150395795362336374814) (lf 70922862534705) (lf 70922862534705)) (node (lf 132506789404901) (lf 1071955129416925232) (lf 132506789404901) (lf 132506789404901)) (node (lf 3195139) (lf 9445777877827245113356) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 155653) (lf 3416479) (lf 6493920524759159963662) (lf 155653)) (node (lf 864778000343957648) (lf 131952670171176) (lf 9445723866517553774662) (lf 864778000343957648)) (node (lf 11806492703664705568816) (lf 9297996769550045495326) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 132506789404873) (lf 135802974158916) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 110511187435657) (lf 3359035) (lf 8560289127390813863950) (lf 110511187435657)) (node (lf 102266259734690) (lf 125357748158475) (lf 102266259734690) (lf 102266259734690)) (node (lf 5436465167) (lf 8412553062806469427246) (lf 5436465167) (lf 5436465167)) (node (lf 140203907735787) (lf 17181892736) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 46731190542357) (lf 3539307) (lf 9445732846229017837588) (lf 46731190542357)) (node (lf 132503030833321) (lf 1026926277821235264) (lf 132503030833321) (lf 132503030833321)) (node (lf 16846135515) (lf 792708304630841352) (lf 16846135515) (lf 16846135515)) (node (lf 16712114389) (lf 891787497708224520) (lf 16712114389) (lf 16712114389))) (node (node (lf 981886983952621714) (lf 138551552508028) (lf 120958090969136) (lf 981886983952621714)) (node (lf 16711688377) (lf 6641539521041959993372) (lf 16711688377) (lf 16711688377)) (node (lf 141302345490653) (lf 1112516660839645198) (lf 141302345490653) (lf 141302345490653)) (node (lf 139104664527069) (lf 8781316788803793485836) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1597587) (lf 3244303) (lf 8559982882616152113166) (lf 1597587)) (node (lf 10773132750418941853700) (lf 131952938418187) (lf 1062970465587003472) (lf 10773132750418941853700)) (node (lf 680003) (lf 8264979106917989695528) (lf 680003) (lf 680003)) (node (lf 8855486620552901755048) (lf 135805256138820) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 9887652997285959254020) (lf 3342661) (lf 8559982885914686996500) (lf 9887652997285959254020)) (node (lf 11879686285) (lf 1035945575126450262) (lf 11879686285) (lf 11879686285)) (node (lf 22549241934) (lf 9298276004821570879540) (lf 22549241934) (lf 22549241934)) (node (lf 141303419363561) (lf 630578719991365640) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 7822230220957885309074) (lf 3252619) (lf 1044919782925172762) (lf 7822230220957885309074)) (node (lf 417827) (lf 1144037460319125600) (lf 417827) (lf 417827)) (node (lf 12839492374438441861148) (lf 1071955126732570632) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2023639) (lf 990866690986868744) (lf 2023639) (lf 2023639))) (node (node (lf 10537312397) (lf 1116999920173121560) (lf 990900775847247940) (lf 10537312397)) (node (lf 12953542813) (lf 6641611578635998052380) (lf 12953542813) (lf 12953542813)) (node (lf 7315726437) (lf 9932529684) (lf 7315726437) (lf 7315726437)) (node (lf 140204578824415) (lf 8707655913298387664908) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 10000375941) (lf 3244315) (lf 990869989521653774) (lf 10000375941)) (node (lf 15503581351) (lf 878307492533633076) (lf 127558247841886) (lf 15503581351)) (node (lf 8486466154191170060422) (lf 1135017068535447592) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958123) (lf 974928) (lf 1958123) (lf 1958123))) (node (node (lf 96217938927759) (lf 3342673) (lf 999880487445495828) (lf 96217938927759)) (node (lf 97318524477583) (lf 1135032463510175844) (lf 97318524477583) (lf 97318524477583)) (node (lf 121510330785941) (lf 1035953272043389028) (lf 121510330785941) (lf 121510330785941)) (node (lf 1007699) (lf 8707502788712033533960) (lf 1007699) (lf 1007699))) (node (node (lf 14429708439) (lf 3359103) (lf 122056126218266) (lf 14429708439)) (node (lf 516119) (lf 8486204919017992585240) (lf 516119) (lf 516119)) (node (lf 53332690034719) (lf 12013633548) (lf 53332690034719) (lf 53332690034719)) (node (lf 8523849851) (lf 8560289124092278980616) (lf 8523849851) (lf 8523849851))) (node (node (lf 10551816850382935736334) (lf 1026927927893983260) (lf 15972810820) (lf 10551816850382935736334)) (node (lf 16979959965) (lf 9297969746852769595420) (lf 16979959965) (lf 16979959965)) (node (lf 57731273482311) (lf 1062934181702950938) (lf 57731273482311) (lf 57731273482311)) (node (lf 70926620958785) (lf 8707754992490189996044) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 11208351879) (lf 3440943) (lf 999877188910710798) (lf 11208351879)) (node (lf 128104984289447) (lf 1116999922454822970) (lf 9445777922907221852254) (lf 128104984289447)) (node (lf 1925325) (lf 9298023798844391161900) (lf 1925325) (lf 1925325)) (node (lf 132507057627309) (lf 14764703795) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 792713258540826760) (lf 3342687) (lf 1044916484390387732) (lf 792713258540826760)) (node (lf 35737416622121) (lf 131951865495580) (lf 35737416622121) (lf 35737416622121)) (node (lf 118211661586583) (lf 9372063005305799114848) (lf 118211661586583) (lf 118211661586583)) (node (lf 1859763) (lf 693629114774667272) (lf 1859763) (lf 1859763))) (node (node (lf 101715094446217) (lf 107213659177000) (lf 990888681219326000) (lf 101715094446217)) (node (lf 4362543157) (lf 9150395792063801491480) (lf 4362543157) (lf 4362543157)) (node (lf 140202699579599) (lf 98415820701710) (lf 140202699579599) (lf 140202699579599)) (node (lf 70926889492573) (lf 8117206980551277395980) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 15100797085) (lf 1135014319085289502) (lf 13288210502) (lf 15100797085)) (node (lf 8523341855) (lf 9150593952646429409308) (lf 8523341855) (lf 8523341855)) (node (lf 9076870068535266164902) (lf 16577331248) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 141303956250849) (lf 8191345237617185357836) (lf 141303956250849) (lf 141303956250849))))) (node (node (node (node (lf 286727) (lf 3178761) (lf 81373390077966) (lf 286727)) (node (lf 1008911880251703440) (lf 1116999921246863400) (lf 9445732873716808532038) (lf 1008911880251703440)) (node (lf 12953575601) (lf 1144046257351671838) (lf 12953575601) (lf 12953575601)) (node (lf 128108608430249) (lf 16576544836) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 7379382255801213173892) (lf 3522875) (lf 8707908115977032499214) (lf 7379382255801213173892)) (node (lf 128655344124066) (lf 136352865214584) (lf 128655344124066) (lf 128655344124066)) (node (lf 7449862223) (lf 1144046258425413678) (lf 7449862223) (lf 7449862223)) (node (lf 140203907735727) (lf 1153042459476811868) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 83417800140907063963435012) (lf 3309933) (lf 9445804903823055896596) (lf 83417800140907063963435012)) (node (lf 132504104607913) (lf 1144019868133081152) (lf 132504104607913) (lf 132504104607913)) (node (lf 14967070875) (lf 891787497708085256) (lf 14967070875) (lf 14967070875)) (node (lf 16980549813) (lf 999873890375729160) (lf 16980549813) (lf 16980549813))) (node (node (lf 51129237069837) (lf 878294296514854936) (lf 130853695766576) (lf 51129237069837)) (node (lf 9150449853405299277976) (lf 8486213928416270598172) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 140752589668572) (lf 1112519959374577678) (lf 140752589668572) (lf 140752589668572)) (node (lf 9445872513900345131228) (lf 693631313797922828) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 872488965) (lf 3358995) (lf 792711604306575374) (lf 872488965)) (node (lf 10773348927599370584068) (lf 1135014320024813612) (lf 1071978764487606352) (lf 10773348927599370584068)) (node (lf 1859779) (lf 9371783751342576058408) (lf 1859779) (lf 1859779)) (node (lf 7449976939) (lf 135805658841156) (lf 7449976939) (lf 7449976939))) (node (node (lf 774704907479523460) (lf 3293511) (lf 7305703368091958116372) (lf 774704907479523460)) (node (lf 1433647) (lf 1144031966183538774) (lf 1433647) (lf 1433647)) (node (lf 5704933395) (lf 9298276008120105762874) (lf 5704933395) (lf 5704933395)) (node (lf 132507057856689) (lf 8707493781512778776584) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1237015) (lf 3449251) (lf 891797393983979546) (lf 1237015)) (node (lf 1466531) (lf 139654084034686) (lf 1466531) (lf 1466531)) (node (lf 121510733455517) (lf 1112473779751305228) (lf 121510733455517) (lf 121510733455517)) (node (lf 113643749955258445950943288) (lf 1152996279988125704) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14832345229) (lf 878294296783290396) (lf 1071965570347876420) (lf 14832345229)) (node (lf 16980074677) (lf 8264925057125391384604) (lf 16980074677) (lf 16980074677)) (node (lf 7315693637) (lf 792718200235491354) (lf 7315693637) (lf 7315693637)) (node (lf 9445881518900173848766) (lf 9395798028) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 1543577607) (lf 3440925) (lf 1071934784022282254) (lf 1543577607)) (node (lf 3288670247) (lf 1026927929504596020) (lf 129757942218856) (lf 3288670247)) (node (lf 13490503816) (lf 9298167911833444024360) (lf 13490503816) (lf 13490503816)) (node (lf 68726792478821) (lf 122057803939920) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 927837191354318991) (lf 3359063) (lf 1153002877057794068) (lf 927837191354318991)) (node (lf 131403519221903) (lf 1135033563021803622) (lf 131403519221903) (lf 131403519221903)) (node (lf 1098999269653364884) (lf 1117019164847833190) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2023669) (lf 6493920521460625080328) (lf 2023669) (lf 2023669))) (node (node (lf 31337759285257) (lf 3506559) (lf 140747824168986) (lf 31337759285257)) (node (lf 1515687) (lf 6420178589958019465240) (lf 1515687) (lf 1515687)) (node (lf 69825364451359) (lf 1112510063635562508) (lf 69825364451359) (lf 69825364451359)) (node (lf 8255266875) (lf 8707908112678497615880) (lf 8255266875) (lf 8255266875))) (node (node (lf 10671579279) (lf 1135014318951071772) (lf 1062970465587003460) (lf 10671579279)) (node (lf 1135012671697289372) (lf 8486340029205837201436) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 108203214782563847118798886) (lf 98418102403120) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304359002337) (lf 990868890010124300) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 7305658333200028598407) (lf 3309873) (lf 1152999578523009038) (lf 7305658333200028598407)) (node (lf 128104984289417) (lf 954870336271843392) (lf 9445804952201567518828) (lf 128104984289417)) (node (lf 1794243) (lf 131954818514988) (lf 1794243) (lf 1794243)) (node (lf 8855504637150434525356) (lf 14898937907) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 82814444134824463330082835) (lf 3391845) (lf 120956211920916) (lf 82814444134824463330082835)) (node (lf 1369121227842879528) (lf 1008898685172187176) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1108003719927611542) (lf 135798813253640) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8389599349) (lf 8559982879317617229832) (lf 8389599349) (lf 8389599349))) (node (node (lf 17044376608787) (lf 107214867136570) (lf 1071953475719954480) (lf 17044376608787)) (node (lf 4362543145) (lf 8264979098121896673304) (lf 4362543145) (lf 4362543145)) (node (lf 8265145767599913156766) (lf 78070694699022) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304224768237) (lf 8781289767206029213708) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 12953313425) (lf 878300894658461736) (lf 1062958370958999622) (lf 12953313425)) (node (lf 12819325087) (lf 9298194926834138529820) (lf 12819325087) (lf 12819325087)) (node (lf 57731273498665) (lf 999897535378866224) (lf 57731273498665) (lf 57731273498665)) (node (lf 9482770506747171700960) (lf 9445723834631716569100) (lf 9482770506747171700960) (lf 9482770506747171700960))))) (node (node (node (node (lf 1106053) (lf 3178765) (lf 9445399576558056931342) (lf 1106053)) (node (lf 1859747) (lf 878300894926897196) (lf 14764703824) (lf 1859747)) (node (lf 17248559281) (lf 8264925063722461151272) (lf 17248559281) (lf 17248559281)) (node (lf 136904835899593) (lf 2023492) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7379454317793767399556) (lf 3440961) (lf 9445795893325266255886) (lf 7379454317793767399556)) (node (lf 59926672416781) (lf 1008922877850550356) (lf 59926672416781) (lf 59926672416781)) (node (lf 16040714439) (lf 9150422829054728552500) (lf 16040714439) (lf 16040714439)) (node (lf 9372026984762366017710) (lf 1062977067421630568) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 117108257235091) (lf 3285391) (lf 96767358402586) (lf 117108257235091)) (node (lf 8855301943827497320616) (lf 126457260146790) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1810525) (lf 9127223304) (lf 1810525) (lf 1810525)) (node (lf 9298276040562678857908) (lf 1152996279988027400) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10537361557) (lf 878304192119652376) (lf 8707854091473201627184) (lf 10537361557)) (node (lf 1414197357163462682) (lf 6862945485923151052828) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 15772459235) (lf 693635714461679636) (lf 15772459235) (lf 15772459235)) (node (lf 115457138711704186634747998) (lf 8707556834106585333772) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 1409392645) (lf 3277077) (lf 8117360104038119899150) (lf 1409392645)) (node (lf 6912548903) (lf 109964250431534) (lf 1071986461069115472) (lf 6912548903)) (node (lf 1630279) (lf 9298023796645367906344) (lf 1630279) (lf 1630279)) (node (lf 8255299691) (lf 108863664291910) (lf 8255299691) (lf 8255299691))) (node (node (lf 918828892453707908) (lf 3260747) (lf 8191147083631627206676) (lf 918828892453707908)) (node (lf 61026049777679) (lf 1117015865977405536) (lf 61026049777679) (lf 61026049777679)) (node (lf 14698602707) (lf 1135039060378615872) (lf 14698602707) (lf 14698602707)) (node (lf 9445818464107210014896) (lf 5682236760618164142088) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 5838725143) (lf 3187075) (lf 10335420442) (lf 5838725143)) (node (lf 12416622741) (lf 5829873772398985314328) (lf 12416622741) (lf 12416622741)) (node (lf 9298167940976811344076) (lf 98415686483980) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 141303956283625) (lf 129751499767816) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14832345237) (lf 878297595318222876) (lf 122052099571780) (lf 14832345237)) (node (lf 12953493677) (lf 9297942725255005323292) (lf 12953493677) (lf 12953493677)) (node (lf 134706081112293) (lf 135800021352474) (lf 134706081112293) (lf 134706081112293)) (node (lf 70927023841377) (lf 1062926485121695756) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 2617368583) (lf 3440927) (lf 8117459183229922230286) (lf 2617368583)) (node (lf 3288670217) (lf 1135014320561684532) (lf 140753327095916) (lf 3288670217)) (node (lf 15570903176) (lf 9298275998224501112872) (lf 15570903176) (lf 15570903176)) (node (lf 1639378441399517228) (lf 135805256138832) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 97316511015053) (lf 3490135) (lf 8191246162823429537812) (lf 97316511015053)) (node (lf 16040583343) (lf 139654084452478) (lf 16040583343) (lf 16040583343)) (node (lf 1761367) (lf 9298167936022699835476) (lf 1761367) (lf 1761367)) (node (lf 2007219) (lf 81372987424776) (lf 2007219) (lf 2007219))) (node (node (lf 10330428896601853558792) (lf 107212987154443) (lf 8781650062872800903194) (lf 10330428896601853558792)) (node (lf 1466519) (lf 8486213926217247342616) (lf 1466519) (lf 1466519)) (node (lf 105785658228184424664121374) (lf 1062926485860220940) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 16980598971) (lf 9445795890026731372552) (lf 16980598971) (lf 16980598971))) (node (node (lf 14966579351) (lf 878300893987373086) (lf 1062971565098647620) (lf 14966579351)) (node (lf 4362592303) (lf 954873082634993692) (lf 4362592303) (lf 4362592303)) (node (lf 131407277777095) (lf 891809491229130800) (lf 131407277777095) (lf 131407277777095)) (node (lf 141304358904033) (lf 1071933684510752780) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 1188972292462395396) (lf 3424565) (lf 129751902421006) (lf 1188972292462395396)) (node (lf 1044931881915957384) (lf 1035935129564659776) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 15906611405) (lf 9150539918246993887276) (lf 15906611405) (lf 15906611405)) (node (lf 1957999) (lf 16577790056) (lf 1957999) (lf 1957999))) (node (node (lf 10403111059) (lf 3424615) (lf 130851816718356) (lf 10403111059)) (node (lf 97318524526761) (lf 1026915282704957484) (lf 97318524526761) (lf 97318524526761)) (node (lf 6376104027) (lf 135802974158899) (lf 6376104027) (lf 6376104027)) (node (lf 8389566565) (lf 7305703361494888349704) (lf 8389566565) (lf 8389566565))) (node (node (lf 85232590831888008332066826) (lf 117660831580246) (lf 8191246178216592326704) (lf 85232590831888008332066826)) (node (lf 8120639529) (lf 1026930676404617240) (lf 8120639529) (lf 8120639529)) (node (lf 9371950412022486253726) (lf 12013649934) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 16980599021) (lf 666609715228344332) (lf 16980599021) (lf 16980599021))) (node (node (lf 12953297049) (lf 878307491728326696) (lf 122059079008326) (lf 12953297049)) (node (lf 17114325151) (lf 8264925058224903012382) (lf 17114325151) (lf 17114325151)) (node (lf 1621353597059760168) (lf 1062946276330856496) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 9482770504547611443392) (lf 9445732841830971326476) (lf 9482770504547611443392) (lf 9482770504547611443392))))) (node (node (node (node (lf 1204359) (lf 3293453) (lf 693632413309550606) (lf 1204359)) (node (lf 3557138473) (lf 963877534184423468) (lf 15972810832) (lf 3557138473)) (node (lf 17248559281) (lf 9150395800859894513704) (lf 17248559281) (lf 17248559281)) (node (lf 136905372803241) (lf 135804450734148) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1155085) (lf 3195205) (lf 7305604288900155785236) (lf 1155085)) (node (lf 15906250925) (lf 1117009268907638868) (lf 15906250925) (lf 15906250925)) (node (lf 16040714383) (lf 8486511179185817124916) (lf 16040714383) (lf 16040714383)) (node (lf 9372022478413690945710) (lf 5460866824533992112136) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 117110136316053) (lf 3359091) (lf 84667764604954) (lf 117110136316053)) (node (lf 8855301943827363070096) (lf 131955623592020) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 68725987057693) (lf 1112510063367127048) (lf 68725987057693) (lf 68725987057693)) (node (lf 974935) (lf 8560181037701221892104) (lf 974935) (lf 974935))) (node (node (lf 10537361557) (lf 1008913529116033048) (lf 8781650074967428808752) (lf 10537361557)) (node (lf 2056379) (lf 8264898035527627112476) (lf 2056379) (lf 2056379)) (node (lf 1876069) (lf 98416223354900) (lf 1876069) (lf 1876069)) (node (lf 141304358985951) (lf 792710505600253964) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 4630683653) (lf 3490073) (lf 8781442890692871716878) (lf 4630683653)) (node (lf 11745435815) (lf 1035935128356700206) (lf 127558113624156) (lf 11745435815)) (node (lf 127008023060679) (lf 1026930677478359080) (lf 127008023060679) (lf 127008023060679)) (node (lf 16846266603) (lf 1112511167039520838) (lf 16846266603) (lf 16846266603))) (node (node (lf 9961593105863866925062) (lf 3211601) (lf 891794094777991188) (lf 9961593105863866925062)) (node (lf 11879702695) (lf 1144037463741677664) (lf 11879702695) (lf 11879702695)) (node (lf 64327672045637) (lf 1026938376207237206) (lf 64327672045637) (lf 64327672045637)) (node (lf 1153054011597586608) (lf 78074452492296) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 14429659287) (lf 3416479) (lf 1062934181703188506) (lf 14429659287)) (node (lf 466995) (lf 6862891440528599253016) (lf 466995) (lf 466995)) (node (lf 9298154428528259072156) (lf 1112497969007476748) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 1153058410315284664) (lf 8560280116893024223240) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 34636696870927) (lf 109964250284060) (lf 14764703812) (lf 34636696870927)) (node (lf 16980123821) (lf 8264952078723155656732) (lf 16980123821) (lf 16980123821)) (node (lf 134155989721314) (lf 10335182874) (lf 134155989721314) (lf 134155989721314)) (node (lf 70927023611969) (lf 108861046964236) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 10134560903) (lf 3309861) (lf 8781541969884674048014) (lf 10134560903)) (node (lf 31339370061833) (lf 1008913531397734458) (lf 8707908158857985982556) (lf 31339370061833)) (node (lf 12175328519692063621130) (lf 1080959579623637036) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 139104396091621) (lf 130853897093200) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9731940489) (lf 3342685) (lf 9445624759837960749076) (lf 9731940489)) (node (lf 8781505959783715618958) (lf 109961364504600) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12618104419007622332438) (lf 1117024664016584800) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2056419) (lf 8781316786604770230280) (lf 2056419) (lf 2056419))) (node (node (lf 84122774184073) (lf 107212585435160) (lf 9445804907121590779930) (lf 84122774184073)) (node (lf 1368215) (lf 6862972505321892069400) (lf 1368215) (lf 1368215)) (node (lf 140202833862815) (lf 693632411363393550) (lf 140202833862815) (lf 140202833862815)) (node (lf 9372081034554964132026) (lf 639588117464072204) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 122606218043535) (lf 963877533244899358) (lf 1071984262045827140) (lf 122606218043535)) (node (lf 4228341791) (lf 9150539909450900865052) (lf 4228341791) (lf 4228341791)) (node (lf 131407143297191) (lf 135801497845808) (lf 131407143297191) (lf 131407143297191)) (node (lf 141304224751841) (lf 127552744914956) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 110510650499205) (lf 3408183) (lf 8560280120191559106574) (lf 110510650499205)) (node (lf 11745468579) (lf 1144021520621748288) (lf 11745468579) (lf 11745468579)) (node (lf 1695823) (lf 9372080991117006307372) (lf 1695823) (lf 1695823)) (node (lf 13503584176538450182222) (lf 15973376110) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 15944596496403) (lf 3211625) (lf 8781641052375011262484) (lf 15944596496403)) (node (lf 132503030849705) (lf 109963243552820) (lf 132503030849705) (lf 132503030849705)) (node (lf 8255168603) (lf 1112466082901360648) (lf 8255168603) (lf 8255168603)) (node (lf 7852564533) (lf 8191147077034557440008) (lf 7852564533) (lf 7852564533))) (node (node (lf 837756402579759250) (lf 16107307019) (lf 999895880608383024) (lf 837756402579759250)) (node (lf 12416622745) (lf 9298167903037351002136) (lf 12416622745) (lf 12416622745)) (node (lf 70925010329681) (lf 1112510063769780238) (lf 70925010329681) (lf 70925010329681)) (node (lf 17249050869) (lf 8117234002149041668108) (lf 17249050869) (lf 17249050869))) (node (node (lf 12953264273) (lf 963877533915988008) (lf 140750776959046) (lf 12953264273)) (node (lf 1441187619047669808) (lf 900822190659158046) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 136904835916005) (lf 1153018270220443696) (lf 136904835916005) (lf 136904835916005)) (node (lf 3227907) (lf 8781713105571002810380) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 286725) (lf 3514795) (lf 666610814739972110) (lf 286725)) (node (lf 1008893188419813520) (lf 131954482937896) (lf 8560289158177139441734) (lf 1008893188419813520)) (node (lf 1441222253865271344) (lf 1008916278297755678) (lf 1441222253865271344) (lf 1441222253865271344)) (node (lf 132506789404841) (lf 5369266227) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 110512261177481) (lf 3391803) (lf 8707863079980758712334) (lf 110512261177481)) (node (lf 128654538801314) (lf 125357748936804) (lf 128654538801314) (lf 128654538801314)) (node (lf 6375989319) (lf 8486340039101441851438) (lf 6375989319) (lf 6375989319)) (node (lf 140203907735783) (lf 999920071542030428) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 29138736029701) (lf 3178861) (lf 8707908119275567382548) (lf 29138736029701)) (node (lf 132504104607917) (lf 131954281414720) (lf 132504104607917) (lf 132504104607917)) (node (lf 14832853147) (lf 806241099449761800) (lf 14832853147) (lf 14832853147)) (node (lf 16712114357) (lf 74772159954952) (lf 16712114357) (lf 16712114357))) (node (node (lf 1286173) (lf 139651064135806) (lf 122057602613296) (lf 1286173)) (node (lf 12416524441) (lf 6862900449926877265948) (lf 12416524441) (lf 12416524441)) (node (lf 15101321437) (lf 1062947927880466446) (lf 15101321437) (lf 15101321437)) (node (lf 16980549869) (lf 6493947545257412608012) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 1597603) (lf 3260687) (lf 8707556835206096961550) (lf 1597603)) (node (lf 10773348927599370633250) (lf 131952938606636) (lf 1071977664975962192) (lf 10773348927599370633250)) (node (lf 811075) (lf 8486340035802906968104) (lf 811075) (lf 811075)) (node (lf 9150634525732254580904) (lf 129754385449028) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 95117487743109) (lf 3162439) (lf 8707556838504631844884) (lf 95117487743109)) (node (lf 15906250925) (lf 131955758227542) (lf 15906250925) (lf 15906250925)) (node (lf 184724396580942) (lf 8412670162993851039802) (lf 184724396580942) (lf 184724396580942)) (node (lf 132507192074417) (lf 76974940848136) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7822230218758660702340) (lf 3375481) (lf 1062934181703090202) (lf 7822230218758660702340)) (node (lf 417811) (lf 131956697333860) (lf 417811) (lf 417811)) (node (lf 12839492372788973043740) (lf 806222408020246540) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2039929) (lf 999873890375827464) (lf 2039929) (lf 2039929))) (node (node (lf 1286293) (lf 1135014318682636312) (lf 999907975236206660) (lf 1286293)) (node (lf 16980123835) (lf 6862972507520915324956) (lf 16980123835) (lf 16980123835)) (node (lf 7047258181) (lf 12013699092) (lf 7047258181) (lf 7047258181)) (node (lf 9445881521099734106334) (lf 8781442889593360089100) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 81373256810629) (lf 3277083) (lf 999877188910612494) (lf 81373256810629)) (node (lf 15503515783) (lf 109964250480692) (lf 129757271130206) (lf 15503515783)) (node (lf 8486466157489704943750) (lf 1144024267790204968) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925347) (lf 2023504) (lf 1925347) (lf 1925347))) (node (node (lf 783713206245908614) (lf 3162451) (lf 1044916484390289428) (lf 783713206245908614)) (node (lf 131403519221927) (lf 1144039662764933220) (lf 131403519221927) (lf 131403519221927)) (node (lf 134705007206549) (lf 131956697792612) (lf 134705007206549) (lf 134705007206549)) (node (lf 1007667) (lf 8781289765007005958152) (lf 1007667) (lf 1007667))) (node (node (lf 7895918115861830975622) (lf 3383707) (lf 127553684439066) (lf 7895918115861830975622)) (node (lf 93696104730989123072213014) (lf 9150287705672744402968) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 69825498701911) (lf 9396215820) (lf 69825498701911) (lf 69825498701911)) (node (lf 8389615675) (lf 8707863076682223829000) (lf 8389615675) (lf 8389615675))) (node (node (lf 10551960982613777399830) (lf 1035935127148740636) (lf 17180917828) (lf 10551960982613777399830)) (node (lf 864793395117523100) (lf 900822190524940316) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 61029942616135) (lf 1062934182441615386) (lf 61029942616135) (lf 61029942616135)) (node (lf 14167680482238421270592) (lf 8781541968785162420236) (lf 14167680482238421270592) (lf 14167680482238421270592)))) (node (node (node (lf 13355835527) (lf 3506479) (lf 1044913185855504398) (lf 13355835527)) (node (lf 128104447402121) (lf 1135014320964337722) (lf 9445804944504986124382) (lf 128104447402121)) (node (lf 1695939) (lf 9371810775139363586092) (lf 1695939) (lf 1695939)) (node (lf 139104127590573) (lf 14765416540) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1204243) (lf 3440993) (lf 1062930883168305172) (lf 1204243)) (node (lf 35737416605737) (lf 1134992877669023772) (lf 35737416605737) (lf 35737416605737)) (node (lf 122609976533143) (lf 1135043461646352504) (lf 122609976533143) (lf 122609976533143)) (node (lf 1728691) (lf 84671522357256) (lf 1728691) (lf 1728691))) (node (node (lf 12416393353) (lf 107213927612460) (lf 999895880608284720) (lf 12416393353)) (node (lf 3825639465) (lf 9297969744653746339864) (lf 3825639465) (lf 3825639465)) (node (lf 140202699579551) (lf 135799216046094) (lf 140202699579551) (lf 140202699579551)) (node (lf 14020102025499227619436) (lf 8190993956846249820172) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10671562897) (lf 1144021518340046878) (lf 990900775847329862) (lf 10671562897)) (node (lf 12953575599) (lf 9298167905236374257692) (lf 12953575599) (lf 12953575599)) (node (lf 9076870067985174806694) (lf 990888681219186736) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 141303956250817) (lf 8560280119092047478796) (lf 141303956250817) (lf 141303956250817))))) (node (node (node (node (lf 548871) (lf 3211529) (lf 8559955861018387841038) (lf 548871)) (node (lf 1008911880117485712) (lf 1135014319756378152) (lf 8707908146763358076998) (lf 1008911880117485712)) (node (lf 17248559295) (lf 8412490009113151242280) (lf 17248559295) (lf 17248559295)) (node (lf 136905372803301) (lf 557107) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 7379454313395251101828) (lf 3350935) (lf 8781695092272004923406) (lf 7379454313395251101828)) (node (lf 1417261) (lf 138551888470140) (lf 1417261) (lf 1417261)) (node (lf 6375989263) (lf 7822257255745224917044) (lf 6375989263) (lf 6375989263)) (node (lf 132507191861423) (lf 1062971565098647603) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 83418980732527781374738436) (lf 3342701) (lf 792718201376342042) (lf 83418980732527781374738436)) (node (lf 132503030800529) (lf 116561655496788) (lf 132503030800529) (lf 132503030800529)) (node (lf 14698569883) (lf 74772159815688) (lf 14698569883) (lf 14698569883)) (node (lf 16443547861) (lf 1044909887320522760) (lf 16443547861) (lf 16443547861))) (node (node (lf 51129237020685) (lf 878296495538143256) (lf 140749300564016) (lf 51129237020685)) (node (lf 1531963) (lf 9150296715071022415900) (lf 1531963) (lf 1531963)) (node (lf 6913040483) (lf 1153057303823384590) (lf 6913040483) (lf 6913040483)) (node (lf 2089087) (lf 84671790792716) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1409359877) (lf 3391763) (lf 7305703364793423233038) (lf 1409359877)) (node (lf 10773348927599370633220) (lf 1144021519279570988) (lf 1062977062656868432) (lf 10773348927599370633220)) (node (lf 1459212463387459588) (lf 900825489865179176) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7315742819) (lf 140746078847027) (lf 7315742819) (lf 7315742819))) (node (node (lf 918820095555379332) (lf 3162443) (lf 792714903646765076) (lf 918820095555379332)) (node (lf 26941189316623) (lf 1026943873429831776) (lf 26941189316623) (lf 26941189316623)) (node (lf 102157552558725185994768402) (lf 131954818678848) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 141303419347121) (lf 8781280757807751200776) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 2080579607) (lf 3473785) (lf 108861986488346) (lf 2080579607)) (node (lf 1466515) (lf 1135043455203901560) (lf 1466515) (lf 1466515)) (node (lf 139103322218709) (lf 792710503654096908) (lf 139103322218709) (lf 139103322218709)) (node (lf 13872528070710259515448) (lf 120955406614536) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1810589) (lf 878296495806578716) (lf 1153030364848504900) (lf 1810589)) (node (lf 12550774941) (lf 8486285986010308657180) (lf 12550774941) (lf 12550774941)) (node (lf 7852564549) (lf 806241100657721370) (lf 7852564549) (lf 7852564549)) (node (lf 9408965512754617893054) (lf 990868890010025996) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 2617319431) (lf 3490077) (lf 1152999578522910734) (lf 2617319431)) (node (lf 2751782921) (lf 1035935128759353396) (lf 130857453863016) (lf 2751782921)) (node (lf 127556839325832) (lf 1080989266169593896) (lf 127556839325832) (lf 127556839325832)) (node (lf 68726792429613) (lf 122053777408080) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 927837191354310790) (lf 3408215) (lf 891794095449096212) (lf 927837191354310790)) (node (lf 11745419407) (lf 1144040762276560998) (lf 11745419407) (lf 11745419407)) (node (lf 134154714497172) (lf 1144040762612105318) (lf 134154714497172) (lf 134154714497172)) (node (lf 2056437) (lf 666607516205088776) (lf 2056437) (lf 2056437))) (node (node (lf 10330428896601853558792) (lf 3539327) (lf 8707854079378573721626) (lf 10330428896601853558792)) (node (lf 1515671) (lf 6641539518842936737816) (lf 1515671) (lf 1515671)) (node (lf 69825364418591) (lf 1044933529236733964) (lf 69825364418591) (lf 69825364418591)) (node (lf 17114833147) (lf 8781695088973470040072) (lf 17114833147) (lf 17114833147))) (node (node (lf 12819095707) (lf 1144021518205829148) (lf 1071977664975962180) (lf 12819095707)) (node (lf 1135009372759752860) (lf 9150422815860589019164) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 108203214755541699262988326) (lf 135801497747504) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 141304358969585) (lf 999876089399083020) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 1122313) (lf 3326257) (lf 120955809267726) (lf 1122313)) (node (lf 128105521160329) (lf 963877535526600768) (lf 128105521160329) (lf 128105521160329)) (node (lf 1925315) (lf 1117002670294368300) (lf 1925315) (lf 1925315)) (node (lf 9298240007368015970476) (lf 14899142750) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10134659219) (lf 3457381) (lf 122055723565076) (lf 10134659219)) (node (lf 1369129474381430828) (lf 1026913083681701928) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1108007568553853078) (lf 135799215906830) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8121131109) (lf 8707556831907562078216) (lf 8121131109) (lf 8121131109))) (node (node (lf 32437673631771) (lf 107215269789760) (lf 891809488611885104) (lf 32437673631771)) (node (lf 4362543129) (lf 8486340027006813945880) (lf 4362543129) (lf 4362543129)) (node (lf 9371954918371161194654) (lf 98415820800014) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304224768221) (lf 9445372553860781031436) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 15100797073) (lf 878304193193394216) (lf 1071965570347958342) (lf 15100797073)) (node (lf 17114325179) (lf 1144046257217454108) (lf 17114325179) (lf 17114325179)) (node (lf 66527500754985) (lf 999895882286219312) (lf 66527500754985) (lf 66527500754985)) (node (lf 9482770506747171700928) (lf 8560289126291302236172) (lf 9482770506747171700928) (lf 9482770506747171700928))))) (node (node (node (node (lf 1204357) (lf 3195149) (lf 6493947546356924235790) (lf 1204357)) (node (lf 3020234787) (lf 878307491996762156) (lf 14898937936) (lf 3020234787)) (node (lf 2105537) (lf 6862999535715749363752) (lf 2105537) (lf 2105537)) (node (lf 136904835899561) (lf 120952453627955) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 106507) (lf 3522881) (lf 9445804900524521013262) (lf 106507)) (node (lf 7315234829) (lf 1026937276360065108) (lf 7315234829) (lf 7315234829)) (node (lf 13893165199) (lf 9297996781644673400884) (lf 13893165199) (lf 13893165199)) (node (lf 8855513644349823500462) (lf 1112518865902731368) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 117110136283283) (lf 3309935) (lf 8191147086930162090010) (lf 117110136283283)) (node (lf 8855234388183685070992) (lf 16107765904) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 68725987057755) (lf 12013600776) (lf 68725987057755) (lf 68725987057755)) (node (lf 991351) (lf 108860778528776) (lf 991351) (lf 991351))) (node (node (lf 10537361549) (lf 878307490654584856) (lf 8781641067768174051376) (lf 10537361549)) (node (lf 1564859) (lf 7084306414808068325404) (lf 1564859) (lf 1564859)) (node (lf 15369789603) (lf 792714901700608020) (lf 15369789603) (lf 15369789603)) (node (lf 115457138711704186634747966) (lf 9445426597056309575692) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 106501) (lf 3375385) (lf 8191147080333092323342) (lf 106501)) (node (lf 6912532515) (lf 954870335063883822) (lf 1153051255569743952) (lf 6912532515)) (node (lf 12027664488512300269574) (lf 9371810772940340330536) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13355992209000642732130) (lf 108859637760070) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 1171471) (lf 3293515) (lf 8560081965106489327636) (lf 1171471)) (node (lf 61027123585039) (lf 1135030259721961483) (lf 61027123585039) (lf 61027123585039)) (node (lf 14430134419) (lf 1144046259633373248) (lf 14430134419) (lf 14430134419)) (node (lf 1085498367919587504) (lf 6493893499862860808200) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10268893331) (lf 3219847) (lf 990876586591518746) (lf 10268893331)) (node (lf 16443187381) (lf 6198808653873847435288) (lf 16443187381) (lf 16443187381)) (node (lf 8265136760400524181660) (lf 135799081828364) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 141303956185273) (lf 130851011411976) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14832345229) (lf 878300893853155356) (lf 127550328799300) (lf 14832345229)) (node (lf 12953493661) (lf 6862999529118679597084) (lf 12953493661) (lf 12953493661)) (node (lf 1099008067021611234) (lf 891797393312735258) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 70927023841345) (lf 1071933684510654476) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 4764852231) (lf 3490079) (lf 8191246159524894654478) (lf 4764852231)) (node (lf 7046832169) (lf 1144021519816441908) (lf 140753461313646) (lf 7046832169)) (node (lf 745551) (lf 9372062974519473537064) (lf 745551) (lf 745551)) (node (lf 13429788191944845590572) (lf 129754385449040) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9731956873) (lf 3539287) (lf 8560181044298291658772) (lf 9731956873)) (node (lf 16040452239) (lf 1135043458626453624) (lf 16040452239) (lf 16040452239)) (node (lf 52232641470535) (lf 9150621006130030886998) (lf 52232641470535) (lf 52232641470535)) (node (lf 2023651) (lf 8191020976244990836744) (lf 2023651) (lf 2023651))) (node (node (lf 1261038683667218440) (lf 107213926793227) (lf 8707908122574102265882) (lf 1261038683667218440)) (node (lf 1564839) (lf 9150296712871999160344) (lf 1564839) (lf 1564839)) (node (lf 105785658228184424395685918) (lf 1071955127001006092) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 17114816747) (lf 9445804897225986129928) (lf 17114816747) (lf 17114816747))) (node (node (lf 12819095695) (lf 878307491057238046) (lf 1071978764487606340) (lf 12819095695)) (node (lf 4362592287) (lf 1026930676673052700) (lf 4362592287) (lf 4362592287)) (node (lf 131407277777063) (lf 96762392371248) (lf 131407277777063) (lf 131407277777063)) (node (lf 141304358904001) (lf 1152998479011381260) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 1188972293469052934) (lf 3506485) (lf 130851414065166) (lf 1188972293469052934)) (node (lf 1044936279962468488) (lf 131954483134528) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 14832738445) (lf 1144046258291195948) (lf 14832738445) (lf 14832738445)) (node (lf 61030076833839) (lf 15839158380) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14161240211) (lf 3457383) (lf 140747421515796) (lf 14161240211)) (node (lf 132503030849709) (lf 131952939237420) (lf 132503030849709) (lf 132503030849709)) (node (lf 6241869907) (lf 1466487) (lf 6241869907) (lf 6241869907)) (node (lf 8389566549) (lf 792708306576998408) (lf 8389566549) (lf 8389566549))) (node (node (lf 85232590957988797898440714) (lf 123158389719136) (lf 8560181059691454447664) (lf 85232590957988797898440714)) (node (lf 8120639513) (lf 8265105198911463276568) (lf 8120639513) (lf 8120639513)) (node (lf 1843297) (lf 16577052686) (lf 1843297) (lf 1843297)) (node (lf 16980599005) (lf 7305577262904345001996) (lf 16980599005) (lf 16980599005))) (node (node (lf 12953297041) (lf 109964250382376) (lf 127556637229126) (lf 12953297041)) (node (lf 1581121) (lf 6862999530218191224862) (lf 1581121) (lf 1581121)) (node (lf 1621361843598311464) (lf 1062947930162167856) (lf 1621361843598311464) (lf 1621361843598311464)) (node (lf 9482761497348356702400) (lf 8707908114877520871436) (lf 9482761497348356702400) (lf 9482761497348356702400))))) (node (node (node (node (lf 1335431) (lf 3326221) (lf 84671925010446) (lf 1335431)) (node (lf 6778363945) (lf 1008913530458210348) (lf 17180917840) (lf 6778363945)) (node (lf 1597507) (lf 9297969753449839362088) (lf 1597507) (lf 1597507)) (node (lf 132506789159081) (lf 122057803939908) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1206980094170578948) (lf 3227973) (lf 693635711844433940) (lf 1206980094170578948)) (node (lf 1417357) (lf 1135023667417153620) (lf 1417357) (lf 1417357)) (node (lf 1071978770998018190) (lf 9150593965840568942644) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 132507192107241) (lf 5682227753418909384712) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 117110136283269) (lf 3391859) (lf 10335322138) (lf 117110136283269)) (node (lf 1466419) (lf 131955757809750) (lf 1466419) (lf 1466419)) (node (lf 68725718556701) (lf 1044933528968298504) (lf 68725718556701) (lf 68725718556701)) (node (lf 2040055) (lf 8707754990291166740488) (lf 2040055) (lf 2040055))) (node (node (lf 121506572230805) (lf 1026927927625547800) (lf 8707908134668730171440) (lf 121506572230805)) (node (lf 16845856923) (lf 1080956280014962716) (lf 16845856923) (lf 16845856923)) (node (lf 6778806341) (lf 135799618699284) (lf 6778806341) (lf 6778806341)) (node (lf 141304358887647) (lf 96766418878476) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 565253) (lf 3522841) (lf 891790796243107854) (lf 565253)) (node (lf 15503532199) (lf 131954482987054) (lf 129757136912476) (lf 15503532199)) (node (lf 8486466157489772093634) (lf 1035937876733116456) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1941739) (lf 1153030368271532102) (lf 1941739) (lf 1941739))) (node (node (lf 9961593105864873598986) (lf 3244369) (lf 81369229721620) (lf 9961593105864873598986)) (node (lf 12819243183) (lf 1035953271707844708) (lf 12819243183) (lf 12819243183)) (node (lf 51132995510293) (lf 1026943873765376096) (lf 51132995510293) (lf 51132995510293)) (node (lf 958547) (lf 8117206978352254140424) (lf 958547) (lf 958547))) (node (node (lf 10671546515) (lf 3441021) (lf 1071941381092147226) (lf 10671546515)) (node (lf 516153) (lf 7822122132363240767512) (lf 516153) (lf 516153)) (node (lf 9298167940976408625308) (lf 98415686582284) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 1121531563521933496) (lf 8707854069482969071624) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 52228882915343) (lf 954870333855924252) (lf 14898937924) (lf 52228882915343)) (node (lf 12148121757) (lf 8412526031313100505116) (lf 12148121757) (lf 12148121757)) (node (lf 134156258156770) (lf 990876586591281178) (lf 134156258156770) (lf 134156258156770)) (node (lf 70926889590881) (lf 8117459182130410602508) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 11208302727) (lf 3457321) (lf 9445624756539425865742) (lf 11208302727)) (node (lf 57727649128457) (lf 1026927929907249210) (lf 9445804943405474496604) (lf 57727649128457)) (node (lf 1695949) (lf 7822284272944942678060) (lf 1695949) (lf 1695949)) (node (lf 132507057823917) (lf 135805658841168) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 97316510998665) (lf 3162463) (lf 9932767252) (lf 97316510998665)) (node (lf 1450033) (lf 131951597060120) (lf 1450033) (lf 1450033)) (node (lf 12618104422856248573974) (lf 1135039062526099552) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2056403) (lf 6493947543058389352456) (lf 2056403) (lf 2056403))) (node (node (lf 10268893321) (lf 85771571191836) (lf 891809487940780080) (lf 10268893321)) (node (lf 2023591) (lf 9297942723055982067736) (lf 2023591) (lf 2023591)) (node (lf 140202699612375) (lf 1112473779885522958) (lf 140202699612375) (lf 140202699612375)) (node (lf 2072701) (lf 7305550241306580729868) (lf 2072701) (lf 2072701))) (node (node (lf 8191210140077751713934) (lf 1008913529518686238) (lf 1153049056546455620) (lf 8191210140077751713934)) (node (lf 8523341883) (lf 8486466129995403804700) (lf 8523341883) (lf 8523341883)) (node (lf 9076870068535266394310) (lf 11811577904) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 141304224751809) (lf 129751768203276) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 92919001325701) (lf 3424567) (lf 8707854072781503954958) (lf 92919001325701)) (node (lf 12550791341) (lf 116561655914580) (lf 12550791341) (lf 12550791341)) (node (lf 5436465223) (lf 6862999539014284247086) (lf 5436465223) (lf 5436465223)) (node (lf 13503516619794991923246) (lf 15972884590) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 46730922074131) (lf 3309929) (lf 8560289130689348747284) (lf 46730922074131)) (node (lf 132504104607919) (lf 131953476108340) (lf 132504104607919) (lf 132504104607919)) (node (lf 6376087579) (lf 806222407751811080) (lf 6376087579) (lf 6376087579)) (node (lf 7852433461) (lf 8560081958509419560968) (lf 7852433461) (lf 7852433461))) (node (node (lf 981871590655615122) (lf 16107307075) (lf 1044931877553176624) (lf 981871590655615122)) (node (lf 16711622837) (lf 9298194924635115274264) (lf 16711622837) (lf 16711622837)) (node (lf 70925010313297) (lf 999877188910473230) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304224653533) (lf 8191020978444014092300) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 15100747921) (lf 1008913530189774888) (lf 8191345269503022563398) (lf 15100747921)) (node (lf 11806492703664705568816) (lf 8264979101420431556638) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 128108608659657) (lf 108856349327411) (lf 128108608659657) (lf 128108608659657)) (node (lf 3252619) (lf 9445795892225754628108) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 90119) (lf 3547567) (lf 7305577264003856629774) (lf 90119)) (node (lf 1008911880251736216) (lf 1116985074618007563) (lf 8707863110767084290118) (lf 1008911880251736216)) (node (lf 12953575601) (lf 8265105202209998159902) (lf 12953575601) (lf 12953575601)) (node (lf 136904835915977) (lf 12013142084) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 110512261243017) (lf 3440955) (lf 8781650056275731136526) (lf 110512261243017)) (node (lf 128655344124076) (lf 126457260564582) (lf 128655344124076) (lf 128655344124076)) (node (lf 7449731143) (lf 9150422825756193669166) (lf 7449731143) (lf 7449731143)) (node (lf 132507192058031) (lf 1044956066809086003) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 46732801155093) (lf 3195245) (lf 9445777882225291624468) (lf 46732801155093)) (node (lf 132503030833297) (lf 1116998270368809024) (lf 132503030833297) (lf 132503030833297)) (node (lf 14967070931) (lf 98415418048520) (lf 14967070931) (lf 14967070931)) (node (lf 16980549861) (lf 9127362568) (lf 16980549861) (lf 16980549861))) (node (node (lf 15944730714125) (lf 878287699444989976) (lf 127555160834096) (lf 15944730714125)) (node (lf 16711622825) (lf 7895918118056491204636) (lf 16711622825) (lf 16711622825)) (node (lf 17248821471) (lf 1112518859862933518) (lf 17248821471) (lf 17248821471)) (node (lf 16980549853) (lf 693631312992616460) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 873787397950718084) (lf 3293455) (lf 8781343811501069385742) (lf 873787397950718084)) (node (lf 10773348923201055637508) (lf 131954482970668) (lf 1153042459476590672) (lf 10773348923201055637508)) (node (lf 1630403) (lf 9150422822457658785832) (lf 1630403) (lf 1630403)) (node (lf 9150666052578913616040) (lf 135805524607044) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 95118293082253) (lf 3211591) (lf 9445426601454356086804) (lf 95118293082253)) (node (lf 130304007577741) (lf 1117010368419266646) (lf 130304007577741) (lf 130304007577741)) (node (lf 22549364817) (lf 8486457139288823463994) (lf 22549364817) (lf 22549364817)) (node (lf 141303419363505) (lf 8117197971152999383048) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 7822230220957683957892) (lf 3408249) (lf 1071941381092048922) (lf 7822230220957683957892)) (node (lf 1482931) (lf 136355549151352) (lf 1482931) (lf 1482931)) (node (lf 12839492374438441811996) (lf 806225706555179020) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 70926621024313) (lf 1044909887320621064) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 14832345237) (lf 1144021517937393688) (lf 1044943972181000260) (lf 14832345237)) (node (lf 12550840493) (lf 7822203199355556839452) (lf 12550840493) (lf 12550840493)) (node (lf 64328745918533) (lf 9933086740) (lf 64328745918533) (lf 64328745918533)) (node (lf 9445881521099734106302) (lf 891789696731480076) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1105927) (lf 3326235) (lf 1044913185855406094) (lf 1105927)) (node (lf 8486285992611741450374) (lf 954870335466537012) (lf 130856782774366) (lf 8486285992611741450374)) (node (lf 128106595147913) (lf 1080987067146305576) (lf 128106595147913) (lf 128106595147913)) (node (lf 2056427) (lf 120952453726259) (lf 2056427) (lf 2056427))) (node (node (lf 927828394321764486) (lf 3391829) (lf 1062930883168206868) (lf 927828394321764486)) (node (lf 105015240155279) (lf 131956831969382) (lf 105015240155279) (lf 105015240155279)) (node (lf 134155184283858) (lf 1117018065336205412) (lf 134155184283858) (lf 134155184283858)) (node (lf 679987) (lf 9445372551661757775880) (lf 679987) (lf 679987))) (node (node (lf 1253401) (lf 3408255) (lf 129752707727386) (lf 1253401)) (node (lf 1515699) (lf 9297861658262689251352) (lf 1515699) (lf 1515699)) (node (lf 53332690001951) (lf 16577036300) (lf 53332690001951) (lf 53332690001951)) (node (lf 8523833435) (lf 8781650052977196253192) (lf 8523833435) (lf 8523833435))) (node (node (lf 10551960982613777367054) (lf 131954482839580) (lf 999920069864292420) (lf 10551960982613777367054)) (node (lf 1135012671697354924) (lf 7822257242551085383708) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 61029808365639) (lf 1112518860668239898) (lf 61029808365639) (lf 61029808365639)) (node (lf 141304359002361) (lf 9445624755439914237964) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 13355901063) (lf 3178801) (lf 1062927584633421838) (lf 13355901063)) (node (lf 101716705222793) (lf 1144021520219095098) (lf 8781713156148537688168) (lf 101716705222793)) (node (lf 1794255) (lf 1026930677746794540) (lf 1794255) (lf 1794255)) (node (lf 9298240007368016167116) (lf 14764925020) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1812111379) (lf 3490145) (lf 1071938082557263892) (lf 1812111379)) (node (lf 11215908654132681343016) (lf 774711504548495400) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1108007568553951430) (lf 1144050660901109880) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9224480056518695862450) (lf 8117261021547782684680) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 828746454143238280) (lf 107214061830190) (lf 1044931877553078320) (lf 828746454143238280)) (node (lf 3825639449) (lf 900822190256504856) (lf 3825639449) (lf 3825639449)) (node (lf 140202699514015) (lf 891811142040076302) (lf 140202699514015) (lf 140202699514015)) (node (lf 14020102025499227619420) (lf 8559928838321111941132) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 12953313433) (lf 878296496611885096) (lf 999907975236288582) (lf 12953313433)) (node (lf 17114341567) (lf 9150611967044938924060) (lf 17114341567) (lf 17114341567)) (node (lf 1908841) (lf 990890336124108848) (lf 1908841) (lf 1908841)) (node (lf 141303956119745) (lf 8707854071681992327180) (lf 141303956119745) (lf 141303956119745))))) (node (node (node (node (lf 286739) (lf 3227913) (lf 8707529813608332689422) (lf 286739)) (node (lf 1335331) (lf 1144021519011135528) (lf 8781695123058330501190) (lf 1335331)) (node (lf 1581241) (lf 1080958479843557416) (lf 1581241) (lf 1581241)) (node (lf 132506789388489) (lf 1466436) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7379454317793297612932) (lf 3375425) (lf 9445777878926756741134) (lf 7379454317793297612932)) (node (lf 3288702989) (lf 139651400097918) (lf 3288702989) (lf 3288702989)) (node (lf 7449731087) (lf 8264979113515059462196) (lf 7449731087) (lf 7449731087)) (node (lf 140203773452463) (lf 1062971569863491678) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 83418980840616371454885892) (lf 3162479) (lf 7305703371390492999706) (lf 83418980840616371454885892)) (node (lf 132504104607889) (lf 123158725263456) (lf 132504104607889) (lf 132504104607889)) (node (lf 16846119067) (lf 98415418146824) (lf 16846119067) (lf 16846119067)) (node (lf 16443547829) (lf 1062924286098440200) (lf 16443547829) (lf 16443547829))) (node (node (lf 1279072873654468628) (lf 878297595049787416) (lf 8191345257408394657840) (lf 1279072873654468628)) (node (lf 1414197357364863026) (lf 6420223628153316507676) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 7181492323) (lf 693635709898276884) (lf 7181492323) (lf 7181492323)) (node (lf 70927023726687) (lf 8117261023746805940236) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 73733) (lf 3522835) (lf 792711605111881742) (lf 73733)) (node (lf 1368103) (lf 878300895061114926) (lf 1071984262045827152) (lf 1368103)) (node (lf 1459221259480481796) (lf 8265006128515753967656) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 8255283307) (lf 140754065293380) (lf 8255283307) (lf 8255283307))) (node (node (lf 918828891648401540) (lf 3195211) (lf 96766955749396) (lf 918828891648401540)) (node (lf 34637904994319) (lf 1035951072684589152) (lf 34637904994319) (lf 34637904994319)) (node (lf 14430150867) (lf 1080987068756918336) (lf 14430150867) (lf 14430150867)) (node (lf 141303419314353) (lf 9445363544462503018504) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 5838675991) (lf 3506553) (lf 8707755000186771390490) (lf 5838675991)) (node (lf 1482805) (lf 1144050654458658936) (lf 1482805) (lf 1482805)) (node (lf 123709890928797) (lf 806241099718197260) (lf 123709890928797) (lf 123709890928797)) (node (lf 13872496543863466164280) (lf 122054918258696) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10537312397) (lf 783712100156669963) (lf 655428) (lf 10537312397)) (node (lf 16980074669) (lf 1080959578549895196) (lf 16980074669) (lf 16980074669)) (node (lf 107598678076773038304280644) (lf 792718204798894106) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 2105473) (lf 999876089398984716) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4764803079) (lf 3359007) (lf 891790796914212878) (lf 4764803079)) (node (lf 26940786663433) (lf 131954483036212) (lf 140753058660456) (lf 26940786663433)) (node (lf 127556839325832) (lf 1135039058768003112) (lf 127556839325832) (lf 127556839325832)) (node (lf 1639378441399517284) (lf 135804584968272) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 79724190736521) (lf 3424599) (lf 108861583835156) (lf 79724190736521)) (node (lf 16040452263) (lf 136355549569144) (lf 16040452263) (lf 16040452263)) (node (lf 1098999269653364884) (lf 136355549610104) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2007267) (lf 7305577260705321746440) (lf 2007267) (lf 2007267))) (node (node (lf 1261021641035644936) (lf 3309953) (lf 8560289133987883630618) (lf 1261021641035644936)) (node (lf 1564851) (lf 6862900447727854010392) (lf 1564851) (lf 1564851)) (node (lf 105785658228184424664186958) (lf 1112516660705427468) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 16980599019) (lf 9445777875628221857800) (lf 16980599019) (lf 16980599019))) (node (node (lf 14966579355) (lf 878294296917508126) (lf 1153042459476590660) (lf 14966579355)) (node (lf 1135012671294636188) (lf 9297996768450533867548) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 131407277777123) (lf 891809487940640816) (lf 131407277777123) (lf 131407277777123)) (node (lf 141304358969569) (lf 1044912086343876620) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 9740061028098481635332) (lf 3375413) (lf 122055320911886) (lf 9740061028098481635332)) (node (lf 828759099802173576) (lf 1008913531800387648) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1925339) (lf 1144024268058640428) (lf 1925339) (lf 1925339)) (node (lf 9298226494919463764140) (lf 16577708126) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10403094675) (lf 3359079) (lf 127553281785876) (lf 10403094675)) (node (lf 1369129474381430824) (lf 131952670801960) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 9076798001593970114710) (lf 135801497608240) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121131093) (lf 8781343808202534502408) (lf 8121131093) (lf 8121131093))) (node (node (lf 50031738724379) (lf 13423370384) (lf 108863462883376) (lf 50031738724379)) (node (lf 8120705081) (lf 9150422813661565763608) (lf 8120705081) (lf 8120705081)) (node (lf 9371954918371161129118) (lf 135799216144398) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 17249050875) (lf 5682263784414951669772) (lf 17249050875) (lf 17249050875))) (node (node (lf 15101075615) (lf 864783491727163403) (lf 1153030364848586822) (lf 15101075615)) (node (lf 12819226783) (lf 6862945487022662680606) (lf 12819226783) (lf 12819226783)) (node (lf 66527500738601) (lf 1112511165563125808) (lf 66527500738601) (lf 66527500738601)) (node (lf 9482770506747171569856) (lf 8707863078881247084556) (lf 9482770506747171569856) (lf 9482770506747171569856))))) (node (node (node (node (lf 1335429) (lf 3244301) (lf 693632412504244238) (lf 1335429)) (node (lf 6778331171) (lf 109964250415148) (lf 15570108496) (lf 6778331171)) (node (lf 12953526449) (lf 7084360464600666636328) (lf 12953526449) (lf 12953526449)) (node (lf 128108474212521) (lf 120958292295748) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 122891) (lf 3547567) (lf 6493947549655459119124) (lf 122891)) (node (lf 1450157) (lf 1035944475614822484) (lf 1450157) (lf 1450157)) (node (lf 16040845519) (lf 1026930678283665460) (lf 16040845519) (lf 16040845519)) (node (lf 9372026984762365821102) (lf 1112519965414375528) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 99516071190661) (lf 3342703) (lf 8560081968405024210970) (lf 99516071190661)) (node (lf 8855301943827497320592) (lf 139651399680126) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 68725987057749) (lf 16577003528) (lf 68725987057749) (lf 68725987057749)) (node (lf 1040503) (lf 8117459179931387346952) (lf 1040503) (lf 1040503))) (node (node (lf 1286299) (lf 109964250251288) (lf 8560289146082511536176) (lf 1286299)) (node (lf 12819325083) (lf 900812294920142876) (lf 12819325083) (lf 12819325083)) (node (lf 15504007331) (lf 806241100255068180) (lf 15504007331) (lf 15504007331)) (node (lf 115457138711704186634616894) (lf 792710504794947596) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 4630618117) (lf 3408153) (lf 8560081961807954444302) (lf 4630618117)) (node (lf 6912598055) (lf 1008913530592428078) (lf 1153052355081388112) (lf 6912598055)) (node (lf 12027736546106338197510) (lf 963880282695057448) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040960235) (lf 16577511494) (lf 16040960235) (lf 16040960235))) (node (node (lf 9961448981879698046982) (lf 3342667) (lf 8707655917696434176020) (lf 9961448981879698046982)) (node (lf 11142328850567662002214) (lf 1135030259721961539) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1744981) (lf 1026937276695609428) (lf 1744981) (lf 1744981)) (node (lf 1153054011731837104) (lf 639585918440816648) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10671562903) (lf 3375485) (lf 999883785980477466) (lf 10671562903)) (node (lf 16443154581) (lf 6420169582758764707864) (lf 16443154581) (lf 16443154581)) (node (lf 9298167940976811344028) (lf 891789696731340812) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1153058410315284712) (lf 140746616209416) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1302559) (lf 878304192388087836) (lf 129749620490308) (lf 1302559)) (node (lf 16980123829) (lf 7822230220953321111580) (lf 16980123829) (lf 16980123829)) (node (lf 1099008067021611234) (lf 84667764465690) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 70927023808609) (lf 1152998479011282956) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 4764917767) (lf 3195173) (lf 8560181040999756775438) (lf 4764917767)) (node (lf 3825541129) (lf 878307492936286266) (lf 8781650099156684619868) (lf 3825541129)) (node (lf 876623) (lf 9372080988917983051816) (lf 876623) (lf 876623)) (node (lf 1639378441399468076) (lf 135805524607056) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 97316511015049) (lf 3195229) (lf 8707754996888236507156) (lf 97316511015049)) (node (lf 131403384938639) (lf 1144050657881211000) (lf 131403384938639) (lf 131403384938639)) (node (lf 52232641372183) (lf 1080989269927690336) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023635) (lf 8559955857719852957704) (lf 2023635) (lf 2023635))) (node (node (lf 1261038683667202056) (lf 13423370251) (lf 9445777885523826507802) (lf 1261038683667202056)) (node (lf 1564823) (lf 6862945483724127797272) (lf 1564823) (lf 1564823)) (node (lf 140202833862871) (lf 1071933685114978316) (lf 140202833862871) (lf 140202833862871)) (node (lf 17114816731) (lf 5460875833932270125068) (lf 17114816731) (lf 17114816731))) (node (node (lf 14966579343) (lf 109964250300446) (lf 1153043558988234820) (lf 14966579343)) (node (lf 8523358271) (lf 131954818383900) (lf 8523358271) (lf 8523358271)) (node (lf 128108608413863) (lf 98418102501424) (lf 128108608413863) (lf 128108608413863)) (node (lf 141304358772929) (lf 120955675049996) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1188972293469052932) (lf 3522869) (lf 140747018862606) (lf 1188972293469052932)) (node (lf 8560118009301034123400) (lf 1116999922857476160) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 15906480269) (lf 9298276000423524368428) (lf 15906480269) (lf 15906480269)) (node (lf 69826438324271) (lf 16577822828) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 7748434236364146507923) (lf 3506535) (lf 8560280123490093989908) (lf 7748434236364146507923)) (node (lf 106114751783081) (lf 109962840899630) (lf 106114751783081) (lf 106114751783081)) (node (lf 8255152219) (lf 135804450734131) (lf 8255152219) (lf 8255152219)) (node (lf 8389566517) (lf 96766150443016) (lf 8389566517) (lf 8389566517))) (node (node (lf 85232590957989897410068490) (lf 125357412974692) (lf 11811815472) (lf 85232590957989897410068490)) (node (lf 12953526453) (lf 8412724187497681911832) (lf 12953526453) (lf 12953526453)) (node (lf 53332690051153) (lf 990869989521514510) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304224719085) (lf 666609716033650700) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 15100780689) (lf 954855485616971816) (lf 129755660517446) (lf 15100780689)) (node (lf 70922862583857) (lf 8264952079822667284510) (lf 70922862583857) (lf 70922862583857)) (node (lf 1621361843598295080) (lf 1062946277069520944) (lf 1621361843598295080) (lf 1621361843598295080)) (node (lf 3162371) (lf 8781695091172493295628) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1597575) (lf 3162383) (lf 8117261024846317568014) (lf 1597575)) (node (lf 6778429481) (lf 1026927928967725100) (lf 999920069864292432) (lf 6778429481)) (node (lf 565315) (lf 9371756729744811786280) (lf 565315) (lf 565315)) (node (lf 136904835670185) (lf 135804584968260) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1206988890263601156) (lf 3260741) (lf 84672327663636) (lf 1206988890263601156)) (node (lf 1941677) (lf 1144030866671910996) (lf 1941677) (lf 1941677)) (node (lf 184724396580942) (lf 9298167918430513791028) (lf 184724396580942) (lf 184724396580942)) (node (lf 141303419363565) (lf 6493884492663606050824) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 6641530511650192507012) (lf 3424627) (lf 990876586591420442) (lf 6641530511650192507012)) (node (lf 434227) (lf 131956428898400) (lf 434227) (lf 434227)) (node (lf 12839492374438441861204) (lf 1112516660436992008) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2089207) (lf 9445624753240890982408) (lf 2089207) (lf 2089207))) (node (node (lf 10537361549) (lf 1035935126880305176) (lf 108857020432452) (lf 10537361549)) (node (lf 12953542837) (lf 9150341751067296202780) (lf 12953542837) (lf 12953542837)) (node (lf 64328745951333) (lf 81369229582356) (lf 64328745951333) (lf 64328745951333)) (node (lf 141304358887615) (lf 8191147079233580695564) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 9463472261) (lf 3162395) (lf 78070694838286) (lf 9463472261)) (node (lf 11745419427) (lf 1116999921649516590) (lf 130856648556636) (lf 11745419427)) (node (lf 7896134315035445444742) (lf 131954818482216) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040943843) (lf 655411) (lf 16040943843) (lf 16040943843))) (node (node (lf 81605370723245044522893318) (lf 3260753) (lf 9932668948) (lf 81605370723245044522893318)) (node (lf 11879702671) (lf 131956697751652) (lf 11879702671) (lf 11879702671)) (node (lf 12544308438262509879316) (lf 131956429357152) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 958515) (lf 8190993954647226564616) (lf 958515) (lf 958515))) (node (node (lf 14429642899) (lf 3473789) (lf 1153006175592775706) (lf 14429642899)) (node (lf 466967) (lf 7895909108658213191704) (lf 466967) (lf 466967)) (node (lf 1826911) (lf 135799081926668) (lf 1826911) (lf 1826911)) (node (lf 1153058410315186360) (lf 8781641045777941495816) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 52228882882575) (lf 963877533110681628) (lf 15570108484) (lf 52228882882575)) (node (lf 16980025517) (lf 8486313007608072929308) (lf 16980025517) (lf 16980025517)) (node (lf 134156258181349) (lf 999883785980239898) (lf 134156258181349) (lf 134156258181349)) (node (lf 70926889590849) (lf 8191246158425383026700) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 13355786375) (lf 3522857) (lf 9530114062) (lf 13355786375)) (node (lf 89464347826477860678582280) (lf 1035935129162006586) (lf 8707908159957497610334) (lf 89464347826477860678582280)) (node (lf 1679555) (lf 1080969475228434476) (lf 1679555) (lf 1679555)) (node (lf 139104396091597) (lf 140746078945331) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 11879456909) (lf 3277151) (lf 990873288056635412) (lf 11879456909)) (node (lf 26941189365801) (lf 756690508969213980) (lf 26941189365801) (lf 26941189365801)) (node (lf 122609976631495) (lf 1144046261780856928) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056371) (lf 693629113969360904) (lf 2056371) (lf 2056371))) (node (node (lf 10268876937) (lf 107212853870620) (lf 96762392510512) (lf 10268876937)) (node (lf 2023575) (lf 6862999526919656341528) (lf 2023575) (lf 2023575)) (node (lf 122610245099679) (lf 806241099852414990) (lf 122610245099679) (lf 122610245099679)) (node (lf 70926889607277) (lf 639588118269378572) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 10671595673) (lf 131954482855966) (lf 1071986461069115460) (lf 10671595673)) (node (lf 4228243487) (lf 8486511165991677591580) (lf 4228243487) (lf 4228243487)) (node (lf 9076870068535266394278) (lf 12013928496) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 141304224686305) (lf 130851279847436) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 110512261111941) (lf 3473719) (lf 8781641049076476379150) (lf 110512261111941)) (node (lf 15772016813) (lf 117661167542358) (lf 15772016813) (lf 15772016813)) (node (lf 6376005711) (lf 8264952088618760306734) (lf 6376005711) (lf 6376005711)) (node (lf 13503584176538449985582) (lf 16577839214) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 46731190509587) (lf 3342697) (lf 8707863083279293595668) (lf 46731190509587)) (node (lf 132503030849681) (lf 1135009370343440442) (lf 132503030849681) (lf 132503030849681)) (node (lf 14967087323) (lf 666607515064238088) (lf 14967087323) (lf 14967087323)) (node (lf 16980582645) (lf 8707655911099364409352) (lf 16980582645) (lf 16980582645))) (node (node (lf 981886983952629915) (lf 16107724944) (lf 1062946276331094064) (lf 981886983952629915)) (node (lf 12953526441) (lf 1144046256949018648) (lf 12953526441) (lf 12953526441)) (node (lf 1585320401457348688) (lf 1044913185855266830) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 17249050861) (lf 8559955859918876213260) (lf 17249050861) (lf 17249050861))) (node (node (lf 15101075609) (lf 1026927928699289640) (lf 8560280150977884684358) (lf 15101075609)) (node (lf 1441222253865320504) (lf 8486340030305348829214) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 128108608659625) (lf 108863664209988) (lf 128108608659625) (lf 128108608659625)) (node (lf 3318163) (lf 9445804899425009385484) (lf 3318163) (lf 3318163)))))))
set_option maxRecDepth 524288 in
private def p39950 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24cc49a883f101a05cc004807290d74f14485939d08fe120c22b939f10d646f29e4c1ad04194f1e06c93bd85960322435d3bd10d6019482053bda77a46ea435c45d208247040eb80c7019a036406a82ab22c221ac783539fa73e47129d5c1d727554f169cf93a2921711f48d0486b852600ac04f881b11c2242c43586530f820bb29e1c02b00e54f061cc817ea77f04841da8124908b244c42253bd88ea3eaa9d4c79d0add4e7e241939f20811dbe3b7877b0dcd4e7e2ba93a908c211749cf879d03ae15ba9ddc25525b54ee6231845d0d46174c34853b784a60baa20cd3b1013d1036206841906c14ed622f93b3865a0cac01353b1a51a194a9d7c25304454eb6241906ea7570b5406653a988fe46f29d3c7f50d161fba9d2c2d501914e7623e847f0902120c23b8473274a4e749d3904523aa471c8d28faf00ca1a7c58a82d524f6072c0f0912103162f5a9d3d3a5273a120c2ba846308c211749cf869f0f3a2c542b78697018641029d2c47323764e8e2be91c4a73b11fc9ce91bca7432384435539d88fa120c2ba846308c211749ce939f0d3e1e742b786910876075c81e539f8902470a9cec481090615d4230845d0ad615a43ce81d720954da601b9368a73711dc059539984da058c04752c788e64b1a9cbc1d103aa0d829cac23324d94e4e01980a3251a19422b8c8e1121515b62b884670ad94e46344868308e14e3e09f84e8a6431c7c1f693208f531c7c3d4538d870e09da9c5c071103f207c499880aa7130d341a481dca70f161429c48b7916e116a9c2c89b11754e0e01b9381813e4dfe250937d903a223446144d18e3a1342407c923101d1cfe38e83830c321cfa9a0c71d0e7d250e9a08942a6f724d448352ab8e3a4aaa992d32506614dd630d937487230c840b68390a6f30c841c85377928a250a9bac71d070e1ce29b9c4fd037a05ca9b8d367013d226e49a889aa6df05cc9b6d29110254da69b4809c89a3187c268536b895e13aa9b4c42d26cf207444688a2a6cb22a44918822a6c7237449988b8912b225444b894090e724ac4395361820e0cc2441c94511054d7e0c59098a6bb18149adc23d0bc121c699483309007200c4388330a6b316c43735357820e43129aac1330952136a99bd33706614c7638e838726394d4e080932fa65e0cc29a8c71d0c2a1ce29a7c71d26394d3619083db02da1c541ba812d10ed4d2e383865b0f154d261f88694a68f1c5437792810e5e232e9a088caa5d71c2c19c4877838a0d149758852900f201c43b4331863e0cc29a2c71f0e9a1e929a1d33902a521e61a2872f10f24d064a2892490bb0dcc38a885ca67f042428c816d21414cf64498929925624a299dc15526732014497485d84be1cbc42e891912594cde9918926a66b0c1c35d5333900e225241cc92b1071234646888f5923223d2993c71d0e024c9c1a58738a6631c74382837d0e714cbe9948150a65b24ec41b491b906a0542404c80912361b22995d30f10694ca69918836a64f16442f0532591224c8e49d8870a6431d643d4531f901221e41a248ef928a23ba94dc151068a4a6c41a531d8dfe1ce298dc70f06714c6644783fa90773b8c0c58f22900b201441d531786521c7c3ac86e686730c9c19c531587b24c4e3a2838ea62323bc4a28834a61f2514465530d8e9a1e9a985c1a704194c1e1c29306a61304d40b353078276059a419c91310654c1625784cca60714140be530186de0da460b52ff8e4604ec25784e8a5fb1c7438092e499cb1c74672440388060d1494d888ea5bf1c7496f45bf8e4209042cb85de89971b3436e84ca8b7316e436785be99cf30d461787b7186133961c387030e7932c66588ce50f6a339a97dc1cf25f303bc0be52f78e1a16d297ac1a325e7010c05652f1a5a2168447ec8a10be61ffe3ff88fc9213242444ec9231139137638d84dca5df11d402181b101594bb61c1873e85730ae41a2886325d724ac43e4441884e1102974c71d09a30e1c39f44c989921b4426852e78d9a1b742634279847a178a139c273069609e2972c3870e794b8e08d84cca5c30e2439f52df87121cf296ec7010e6d4b6e01a828f013e4b6617592d7902a24d443452d5818e0324046808b02860fbc1c2927ca5a70b0434a52d1883e1684018842e8ffb027c40b87fd113a10ba967c819259b244c46c52cb883e16ac01e842ea59300bc12c8072a58f18f423852c58c6e11c2961c2a10cd54b060af811ea57f228442dc8e110b54af625e8524a577141c37352b9872e07340bd52b780aa4ad615880baa567142c238528b806a4a2c04fc095013d4ac601e92af84a64ab60278072a5571bfc39d40bb812e02ea954c03d04aa169411352a7857e0322952c01d002e09ac04652a3870a09c2950c4d90d92233494fc93b1239229649988a4a53b0d14437929b928a21e294cc055017549fe1f9874d24fd4a5e40992959266207a949c15d06c14a46499883ea51f210449a8820a51b242c470881aa517089c42cc81712462162944c5a30ca14a1e19f834307fd4a1628b86f50ecd239e47488e6a5070f441c7c321071d4a0625484d8a4ff1c7c2ad87cb0f5149f6390823d06c149ee24d80cca4f31c7c34792778486179293ac23d0bbd49ce09d84e8a4e309a4131836099ab1c6438d8cd4a4df0d8c1fe526d8b1a172a394c7150e512d8e1b1836d16c5) (ReplayFast.packedGroup 6 0xd82a39c0490171517e14993d0a89f05640b08360a847124c21f541b81b20b2c24d80caa81b012405d540b88d20a12a02c49500ca03329f2c0ef02414f6e2ea8246a753027c00080baa73f0ac494c5399837a248400480b8a72b008408f53938c560ac433f538f8ba611029b9c26104ce0d829b4c49500ca031a9aac04910264a5405d532d871a4b8e24d940a91fb107c47e52d580b24b52940c09526d149be04a93928ffb00dc3fe526d80664dba4a7c47d0945251620f941a92770a4c9ed4939883e517a49ac49b284524ce02093989257125c9d449238e364d52490c09926e5247e38c9394923b1c4497149198e3249b22e6c7190b99172e38c85ca885b107c2164431883e10c2217c41f085d136638d84d8921f1c6c940472d8e2a1cb2398c7150e611cae38a872a8e5f1c5439744db8e36136a3cbc7170f2d1e4e38b87928f2b1c5c3ca4439884210e21c9c321072505de04c817682eb02640ba4437884210da0b9c09902e502f604b80bc816f025c05b40bf812e02fa05cc097017110d6210843492070f44937409d812a0272050c0950141028e04a80a2920322c4a0248e989365032458c47d2659225e24b93e4905b225c416488b912e222a42fc89710bd20f644b883c911b24ac458482f925620ba400c88d1001211e446884690532234414487f926a21fa008c9350021215e49a885691a723a446948c991d22322426c8e9109923b648c88ec91d724ec48e47f992761fe2470c93b1271237649d88ea910b24ec44240eb928a03aa430c94510c1213e4a2884e918b23844a747fb92461fea454c923115112b649984ac90f724cc43d47f792661fda45ac933121d22ce49988dc8d93248436448b1923e1b2231ac9030c6922be4808634895b2314256445b9166116a456c8b108b521fe457845a90fb22d422d487b915a116a1a2c87f068920be43e8344905721ec1a240eb905603aa416c82f01d51fe641680ea80231fe40084801900200423fdc7fb00211fde3fb8010a6bb107c2d08031289d4a66244809725311cfe3f2873ea6b71c849ad53518e424d7225ac4b5271d4c3638f930ca64f0e1c9a845fb8bf64c9a980c37326014b8638e92e0a5bb1c7496e52ed8e3a4bb2972c71d25c909e63908278888b109c222443d884e10f23d2c71f0f492d8e1b78b628f5b1c7c3d647a78e3e1e9a39ec71d0e791ce638e87388e6f1c7439b47ab8e3e1eaa07bc32d01ed1cee38e873a8bc31c842f052778e4249da2f2c7210bc9177639085dca4eb1c8493a45df8e42177a2f1c7210bc5110e2138442887f109c21f459988561662939c72324e5139e39184e689df1c8c27744e98e4613a2276c72309d90b5e24d82d68db31b649cf52fd8c2a4bf266ac71519a951c625b8534a8df0364489c065092a4a9a46fc91311bd4dbe04a818701ce4dbc051546d91362032a35c49308e150f6281943ca8d3099c13081cd03920d8217bc0d902be509c1338261272e0bdc101546788ba119c29a546585860d8248ac8e11229518e3c7867ea77b126c9de42f7a72e036420582f706c20184062545182be5142a30c41728ad517e01b82950b561ff2a2ec7530511515e02d9456a8b71704311545981be11d40d582990161512e06d944aa8af01741b05451a8a204829e9c47527a551561a2887d1256218c15b5453892e13fc2c2856aa8a3006c044544f885e51364848650a89711d40d59449807e02b2a22c037288920464468810a88b5114251544783324c0aa22c8bb102a0272a21c2ab0509024e13580918122004c04954418c860b04142543f809e4f0a94fc3450d924a7c43d42d780c60b5c064543d8a021b9aa02d405090a121c915543b84da0d82440c345112e2202420c93510814ffe32293fea8731ccc3fa543789861b9aa1ac80d102b24d440a5433885211c2a18ca6f14f61edc53b48d991b2244c44f542f897a402a9f5c68b27d550b63ab87a8921700ac485542b98a6312c3db8c56a8530b441b0542780b250960208088a8471e7c16c8696a8430b5493d4a1193ce28541718a1096032c2c58087b7160d13ae39184ea91e724ac479541f8c860a1a436c88d10d9507612e92ac923b2474364540b85aa190ca05485591d22152a0dc0370b421ff2a0cc8d71175241e4838935117501de25b853a80eb01dc0008074a82f47cc2469050a82b043c418c9231061239649488e4907f20fc4998898919f24ac46754138426009aa08c6450dcd503e02c80cf0191503616a93eca70f13fc9c3536b8e464daa31fc6410c7e1b9aa05c28b003a0332a04c40d06c21cd43fa5407871a0a2aa02d32d23da122c8f3532d890211fc90448c7a65a231a9ebc1cf27ad500e0118470a803142c0bf53ff84260a2a9d4c58727514ff63ce8696a7f726a40f589b8a7f310ac37353f7832a02b4230817ca7eb057c04553f3802a060240ec88d10394fc602c80cf2749235e49a88d6a7df094c03953ed8c861a5a9f5c6430516009423853e981a24f5400980c6a7cf190c23853e589fe1e742c1856ea7c7120c82853e180b2033c06353df81de4c0a9eec05901aa031a9edc02b27994f66321828aa7af142c0be53d588ea03449e9c1ab01594f46015809ea79f4e8446053cd88ae10629e5c7230e3e15ca9e2c7230e3e15a29cfc3510dc6177a9cec0310b4a096447ec8fd085d242e04e8813102a)) (q (ReplayFast.packedGroup 6 0x1a8424d8694ac33120425156178b464a2ab0ad5e7253122aeb0994848be717cc3ff88aaac2757544a7561187e61eb2b07c57d093d58363ae866cac1721ec482865289ef013c27984f6a4e31a9493856098d8e1362b03c46f0cd558160cc85050a69580e1559298ac0311bc29a55ffa67a0ff2a64c583299157f6aed84a0aaaf06acaab54c9892e5322afdd4c31015116e22d92cd0a3d4bee0c992faabf31c7431055f78ff6205aafac49903ae031aaf9c1d7041157c63be85890a7211bc33355ef91761282af6c41b063557ae2b88650abd3530c45c55e18906578425055e79052230aaf2c87b1171578e06f92f4abc322e494a9472abbf00bcaeed567129e576e40888c2abb300443fc882aab8b571421b55d78efa14caaeac8a91179574e9be809caba31944946d28d013d573e01595cd929e572e9be809eab9313e443f541b83ae506aae3c033013d57162f592acab870bac05e95c1a52a219aadfc5d706c156f62488440ab774a5495055b98c6e1a5aadbc829116d54a63219528844f10bc45088a310b6204411395b5801601ca323c0310c8d21f6148887cab6711dca85487d8c5621f4ac952bfa57e089aad7c0d3053256baad8c81100e55196a3281db83b6031aad7c2bf015e0324231801d0509191e95885ab29691426284864690fb15c443e55ad910224c2ad5c03d0b5610c2950c055091202e227bc4f709ea00c421a8071025e4a82ad4c883071d4a86216842f086a10dc25d858d2541569e9f083ef281d569615880bca5ab125402f844125aa10fa95ac48f2569568e1b4872aab432004451842eab3f1d64acec3ed0f4d51b6a3694f7807653daacdc8e10ec9566606e9597854e02ba323c64708e1565614c80aeab2716acac4558d80b2035ca3293732b1956462e78770ab1f11cc335558d82c6509aac5c14309d956263158650aafb0164abe543b84ca50eaac3c0d7057e541aac2c4ff258d560e245887aa8cb031ca3280c8ab0354d405144d789ae4a7aabfc4c30c7150a61669428a8cb0fbca32557d81ae4a9aabdc19d01de0602abcc80d102a5202abbc4fd02e555d62df844480c701840318360a90b121ca42557381ca0432a90c4272a4155c60348360aadf18f414d86ab0cd555b605c9297013955ae2398783098a14ea959c637256555a60108284aacf09649565565809201c2ab1d53501395586142828904760fa416d538f89264e3aaafc5790a3d556623b9558aabb00fc06d80acaab703445745559854202caaabc47701be0a9c0585555a6ce523aaa9c28f013d55461098598aa9f1c14a91554d837a49b231dc63b2531024e0708092aa970aec1425549891a06f405e5547823e1c440905545a63e550e41a8154aa83075c24c93dc85af035424d82d7272e4f72a9fc0d500b24e9624d93a4aa7b162429c53c789364f1aa9dc037051e54e62d29537813e54d69b3842e8c77208440a809e8c7318ec31c86e6aa67039c0c38920aa63084c2dd552f8efa19b2a96c4370556170434a552ba87a1b9c31d8470aa530b5414554cb890e532aa93c24900e5549614d866aa8f318dc249869d28f1543e246950eaa470df439d55218c6e51aaa6dc43726ca4a62094d4db00e1048e09480150245547e14782532a3b4f44a1a93c2aa3718f414d8284aa33002c945551780560964a67946d278554560e580cca8671434373527181b2506c16582d703aa07449cb9271082e0c623b8c4730cce1e0c3b8943d28661b9aa89c28f256250d49e85511831a12f494054cd9136203ca6693d0aa1f06f405c550d88ee00fc06d950b854202baa84c49b27c1541e14d826b0d560c5256dc42d15b6041c57d54ef89360b54a775505a52e4a62a81c8150145540606a805903be07540e894ffa6e60222a7ec7770dcd53ee23994f98efa199aa7bc4bd085953d60db83f504155386a708666a9e7204c05154f18fea1fcc3a687aca9df03240f080cca9db0fb43ac87aca6b316cc9ac54eb8b22177aa74c45d08d219aaa73c8f50689539615582eaa9c7031c0308360a9c31d7429254df895e13a2a54c48f2951537631b869d0cd5536ea36842ca9b313e40ba529382ca4a4aa6bc4e50289535645194d3903a0272a65c5a5299553464528898a99f169421754cd806e50fc10e842ea99710bc2e28899114a10daa52c41b0b0e0c5c18d82bd26e605740e994a4a95b229440554a7807652b2495c6a312561e74a5354c98f3a15a2a63c0e7031205caa62c13d0282009aa61d29501712c662648b18a9831d8c32b54bd81be0a64a5e8017015552fe3258524a97b0a64a2054bb8ba610f2959c497256552e615580ba817f4a3c05f54b780be009a421c285050e083c1c687fb108605d2a03c20f280d52d6a36842ea967126c9f454b188ba02b2a57d457011152b63288909291d52ae14c80aaa953012495a54a788de1a42a52c41b01c2082aa51c8eb11e152860c992f8a93f0af41b0549d81c209ac18c44398d3615b42e084d30871526e24a806505560332a4cc88b1299525e0c6803301454f960c993e4a92b005c14254938a1624aaa48c1bf1101523e25e8430a91b1e743f8548b82ba4dcaa44c4f9290f039c0ba54858b8a10daa41c88b071d510ea219298a8c3102ca30548180560272a3fc78d09a615b2a12c15f284951f6321947b892651e62e98694a8ef13f493654758576) (q (ReplayFast.packedGroup 6 0x3132b6fcd851ada33f4b198d62ad6f504cae7c5012ac706b43c084cd0a6d540e19383c8a8271de4381939d835a14da9ccc8b909494dbe2d585a31f614bc69489295091a4e62422c845117d49b645d84a29f67106c35387f49d3b16842174c398d3e58a261bd5a9124901ee0d6807a96e709541298ed691ff021413945298b6250f21a6d5492d6e2084001950284f700dcab1411d8656084ca1e40c184f65ad203dc07b023a1404282846b082a1e0414e820d040e14dc06a80c1036e07441a68711098a0f2407b80450502009a1a6c7810a6e0a5c14e829f05aa09ec146850109fe119cb5a8329071a0e9c140943d069a13a447d88ff0a523f6c7528fc92bbe3eea294c53711fe12dc29496c71e0d14a6233850109fe13a447d85292d5d23fe23784670d46173c34a48fb8bb21112294c5e704e614dc25b846f08a25b1c2f385b92aa21a1461f825d22c10d3625b82d50a02141427f84f108de11ac23388e90fde1a6c35187250b8216442ec84ef08a214a407c834d2d5e5b1c5b985a323810d362288fdb1d4a0d347d9841f27390d36139834d04ba4bc46228c39186e15147d7452989de03dc01380290a523f7447d936f21ae4394ae78ed891f744ec77695cf225d17c64228819014514a622882730a5249b474e85f111f623fc40a8811013e0d3412e92ad188a30e461b85451f7d3a7674e88fb0be13a7640a8841013e3a740738176a4db17c447d881524da027c74d526d8b46096461d45f18b4617c2294cfdb228a49b4877434d9f423a7c7cd95df1f3109ee23784670e421c7c34d411d85aa14042378467050a0a1c00e832b0426032493d81eb0f020f3c29b8711287a4c5c38e87ee80f75a8428284ff08d601ec08e827b07d60a04a6281dc827b04f4013427b823a01ecb50827b0ef214a429b427b8a0a13fc235834d03ba0d7c0a0813d2d6a09ec01345298a52105438883c8823b01ecb50850509fe11ac20a8781079e0f2c29b83270e220fac0ee835f028204f4a09943c80f713fc28296a1271201ec20a8781079e14dc08e96b38e220ce203dc297053a0a3403d84150f02083429b850106b65acc26656dd8b563fd2b59c50509fe13c438187f50d46490c83891452d663f6ab6dc7790e1a14da05bc049016d01ee03d96d98f0214dab6ac545121d0d361ac83ef2d6901eeb50850509fe01ec1a681dd06b20fbc1f596b4869b5a842f3807b082a083429484ff0a0a5b541a656d7890602f2b6ac46b027a05041af8353287a084c01385010d4e0d6c2664cc98b4630ea5b9ccbd16e6325c65d8cc90a8a59821adc0410086038a1a6c7f50fe21cf43cf834d03b901ee29496a10a0a13fc235870d0e061c442f38415079e0f243f787f5041a0a7418383eb05021a1407181dd00b60d341ad813d004e09c403d8c3cada746cc0de903eada3120c25156cfa70a128ab66c03b085959be251803b2cdd5b2e23784610d3e199aad1c6f12b455b264418936ad8f00dc9b8842cad8b11bc23396c38e421c7c34856c1805e5afe0248072ad7b11bc23080b3002e0a22b5dc0492c595ae6235835300d64ecab5bd54912434a3c49056b5a7b24ffc195943cad67553487756b1a8ae023ab57d24b230e46fc798864723e95ab6315848110f55aae02494c310255aa60cb96788aab06dc2698554ad4f0a4c32956a5836e15aab51c37102a15a8620a8206aae7051cab9569f831613e40b9569d902a59b2b4dc18d2ce25a669678520ad2f22ec44d94f6ad2b0a2414283e9059e0d82b49c4f308fe21fab48c817102a227445d842d094212dc2ba8536ad1f120ca39453d80aa10da29bc53708c214f20bcc46f02f20a2ab46c141026e022a951c08b011a08ec9515599807e5662b45c78f0aa54ec69d880a2ad13015421a54c789f2531ab43c2a12d0b18f4144568389364f72b40c8d90a4959fe42388daa5e711dc979567d82c60ccc08f54ff81c253fab3dc81b104e027c00080b8acf3118c2309677873259d60c0967380420a22b38c033031a02720ddc04f086906e6018841f09f2026445d88b9117a226c43f9295101e10b4316862f017201c403984bb097223ac0dc81bb06e208c4415566fa70a10b2b36c18b2cd700dc04e54b18116023409b9372a81f00fca58940eacd303bcb33c3990301566623b9598accb126ca0756638f561e941a486cd0e7519c630f92e48cd319a42318670acc304bc1b38151106a20dc987932309b21af4198423f804e4ecc11f8360acbf04b40aa474f8e9e1d44238565d87c21e5216cc2d903aa032ab2dc0d901aa3bdab2cc44700be4e3ab2bc475035614d2b2ac7f30fe21bfc9725653806a168cae847fd883e1ff2b28c74d0f961e2ab27c6f10e5d59363a49378ac97019424a80c8ac931d0c3ca530d8f920fc4345930cac8f1bbc0a893390e5959163da964387ae0ffa1abc6cd0da2155c27483570f51590634287aaac7f0f541ff563da7221e9aaffc6cb0dae1332665d5ff0e59331e0968cc3820e054261eccc3188230f42f48c3a9987331c2f785ed1985331e66585eb198d58ee24f93630a9d58e61ea96378f7e0dbc3969635a67a0ffab19d2d126ba2274b18c4572c5f22f4251562d8906128cb15d5e7017558a631b866cac4f1d343d455b7812e06f427e95b70171589606f80b0ac4706aca5e562189fe125c238561f806a587614a809eac37) (ReplayFast.packedGroup 6 0x5d262479748af4b579caa4485990b208aab1bc6eb2c6d5e8e2c28206ae5313e4b94936d01415e863c08538af3f1d243cb557980560124abc8072af3b0de498d537d929e4df4050579b8b3609eabccc7490a921e5abcac7052f295e5e0288053105d5e561be873caf271224a4a57918d5a1dfc336578f8afa3f82bc6c7890cd95e2e2ba84a4af1306247c648ad913a22b2bc3c42708525ad24bac975004d5e163e392aaa7ef072c0ca93f7015a006c22e80c6ad1b0234b46943aaf071c0c96f578184860b6abbfc7a103b215ba9b2d36529095df641488e2a79f4f3c176566585aa5992b96c03f01b65cb2b0ad615129d5dee175836b05d95de614e8670aeef022c30e8088aeeb00d4aa957398906012412e9738aee71e1c37353c18a0a06849e0577184a60a3c178576f873205ea0b9c0e9025a05cab34c19b2cd1237646e85aeaedb0194013572b8f025caabb5c5390a6a11c43c3877509864fe2bb4d4a9056257023c1c48d0f055706ae082eaaecf06d423a804302715d96236869aaec7576c253573b809e5cec4a757618932075c9f448038df6200abafc4af02495d76321869aae4b01944609725122a116433d5749ae9202eabadc05f01195d662698444aeaf0164a0781df01895d562318288a833506429157538c1e16e2a30c0e10082057c0448047017602e415581b728c20c44101828d030a0282af2d5e5093d034e14c80d2aea3012401584a3117622e445e8815252a203ca4080b900e206140db8147040d5d3e1f384990f555d3607794a10a1a4c0cba5d547098e0482ba4c827122a19faab3c02f2acd5d1e2439708ae8b017c22045918b221772ba1c28300420602ba0c14700e95cfe0db820b828e15d4105573d89060124251973babb601cab9cc4a32bb64f0ab9bc94f2bb650fab9ac45d015d0ae61e982b8a55b013c95694ad29095cce02c826704c24e5c06253c988224f22b98c1a9295503ce07981c902f95cbe14e972d835202aa9c7c065271d5cae0d28415079d5ca60c58172ae4f4dfcb385725892a230445c89151166154c2a781b709a6033422282ab0b821a020f1c1f703c64da2b91c0cd03da0322b90c57708fe1292435c4a310d6129ab8fc41508221ae2b8ec48108fe4752b03c4612c0d5c6e24094f7270a583ab8cc32107b62202b8bc2330b1a1732ae2c031117622e445e889b114a203cae2842eae2b1204252571387320a1aa01c50f073a500ab44c4892d1156be31b84732c4250b4238552d92921e5a74ed6cf1d39525602a9295114a54b405d40d381a60afca4a80af0026005ca0580c8a92b0afc22e8463292a56bab88c477055202c2b87c03108595a9601b842ca94716342d0862f29462462b44c8a5252a0154b4480b909a65a92b86c049043a4f0ab85c0492a2d1966239846f0cb214eab84c04f086d5c1e149809ea8e30614a3853cd85264f32b82c42d2e07236428f54d3828613a246dc52329a6236ab80c0d12dff075c9b456fd8efe19a2aebc4ff0b06575ab7dc48121e5330e1b38cc282af04cc487414f82ae0cfc0a747938e861e4ab7cc3690e595bde01596e8aae3019cab856f580660274b79d37d129d5bc69788812addf24c439756ed83ca15aab75c0490906204c40b9295101e02ec05c807317e204b41ef823106e24a6ab74c049090657f6afe8070adcf008400b8124adcb12a425f56e3a6fe0272a35c42728d55b2e40a88bb094d5ae6024848328e6207c5f8529f8b1a4a7ab5bc065092a10fab5ac13b09d5237639788dd124d500ea018180ad67575425156af87a256b2afdc61d04e5573e2449688ab7b120c2504783837a51ca3bcc7830ef2494aab1c475035602c2a5dc7890f0e16d2a1cc1b30245504e377872ca71714b4384878aa5ef156c1f987aa9f673ecc2d285ab21153ece82485a3208d19c623a81b5016517c627595bd09d114ae38a8375025a20ba1c0c0492bf601ca140c0e7006617c40ba413586520c9cb7140f78ef250e2060c1ad079501163c0804480fb04dc0ee407b806252d45f8404580f65b642958045070201ac20a838480d7046cb59404587025b64338806b00f611bc20a87f50fde4e9c34f86a30e3e1e7c34280c1008a50f42dc9550808b14ac280850508d61c4426283cf050201140ae929328ae03dc123807d004d0116022813502cd030629583c90e2203021c2c29d079d0e06b6c84ff00f601ac1c087f50d46059422984670a0249cc3f78685087a0e1434f81612b9e1b3c97b8c3d1f665aba09cc29d016504d62358139026a009a338c6d30652030416a82ab00f6051c3388e411ae6120c02480bb1046203c5f88e0e9b734e142504bf1806201c2338c6d300f614043389562926b00dc04f467182be34522eac48301750b4e241812980924e2c05d406b80f6051c280850509fe11bc23584670e3a0e24a09811d2d6e069c0af81590e7a49cc35196b90a6e12dc08c8113004e011c2ea893500d6174ca5d86950ce2184c15582c105a65b94b6581dd17e236e467e802f025133f6b168cfc9b7358b46b14bf19caa343c7038d6d1c9636e46eb8253037a16ac5f8493588de0b5449a96b506520d822eac46f08ce17541678694ad731a8c38e846f08ce1f743e388e90d2e1a4416782c105a65b942e981dd2d720d6c10456e5859e0b4c1b056d9835a5b62b71c1ad082a1e041e456e184aa)))) (q (q (ReplayFast.packedGroup 6 0x33cc23987890cde166c115841f012e0c9419188591a0533ce20f8097064a0c8c6f28e87307e3462598c84502160a7c31e8037083e025c1928323303211cc3c4866f0cda166c3508e7929b2343442cc0492b412116085829f0c7a2114c1c84730f1219bc2cd822b1a064f7c6ea4845853e18f4355978d3071042e01b810b053e18f43c484730cde166c5988859045611cc31e866f0b36373c4228e7929b23752422c42708e65884a358c391bd2141424688451b55216608584730c7a0a7c3c4866f0b3600dc67b410b82162cc42588de51d0e1694115410b96620a7c31e8037307211cc3c4866d0cde1aa4307869d0b3617e473c848f19ee042c42c805f08821244115884499df4a3c0bb422b806e08aa422c325064237546fd8de9037a13f42bd8177108a129242cc03706460c7c6e7828f10b2554a085c03716620a7c31e983908e61e24336866f0b361a7473c8cf70bf218442d985b10c1e107c677982b008e33cc0858441088601040d984670922023c97f853a99e70c746798db5287a0684b3b4cef863a33bc6e78dab287a59a40854cf7883e025c192832300aa5682598c29f0c7a00dcc218cf708e61e24336866f0d5a1a842cd8e7929b2397c0708411035a4e1c1e78e492fae4cc4597c78f16172cbc58587bf166136f67188da395ca128a67bd843053e18f4258803719ee3a1cc228dbd1c8e120c01b831d06460c7c2d2827b085e061c45088991146368c42d9295103a08a41249460b08b3a1cb8982c10b4a39e4a6c8e46af1b11ccbc65843853e1aac135984181c2104418d583f80920974c1ec7f7101601cac0cc4b11a325c2c7435303891e503257fd4d91b6d2b969c2842e95b71244213958486770a342cd866e82170cec08546bf8a0a066429c433b8962398c6dd81990a0a11cc3c493c103da14e2085c05f0c92368c258810b030a0cec0468091002a398c6dd8473260614143c481e90a710cee258833b06f20ce497587111cc636ec2399818868307349e0433b863e2bea085c06d006e0d0419d8325063e59ac40b8831113a042c0a38155012220dc4708adb0d8a1afc190837925d61da457283a915fd60ee0db93c0b07312c473158378f126062c16c63d0f1219ba115d553051e206c42d822aa9b310bc685d3852c3133fe239878919d718f433644b1896233fc44f8833305a368a258ccff11324a44a6c8dbb19d633fc451881d2cd6061428980ef0082057c9f29547098e12c4b334ceb99fe228c40e841f006e025c192832311321fdc0248055252253646808d0b19d6554c681583589e61542c19c62b0cf960ae04b8325064660aa67fccff282a368ab39c3992ce605eac18c4f30aee19dcb9093630aa533fe01b936d19fe36ec9f297d9896e10b2675c42719d608fe07792b90822064cb348399052e11bcbec8289078a0a1c0e4801d002e0ccc11f582f8ff6208ac16c4bd29fd60ae3fd8823256960a625b93e4a9b3062ca6c44e38276138cba558278e1e16d2c12c2c1062d608ea27811eaedf5dbc21656cfa7ca57de25b8d13ad9e10b267fce3f2bee4db4a0a8cff1a263402afbc483006e107c04b8325064601243fb95f7113222e4b87976f8a321282689ce3f006e344c0c980ef0906107c04b832506461fec41180b9036e5dba9b6c18b2cda4db4a6c582185825c4a689c0491a254f96020815f27c95366192832129b157de1928323006e57dcb355349a6921a42c0fc033013953fe192831f0066063408752f981de5dba079c0ef03024be41f5804102be03cca7f5415806e0c9418f9671097a5052aaac0372aaa59c2115c323063e00d41155415831a505440b5471ad4a51c4b35581d883e4a029efc483083e025c1928323009200c42518801118506760ce93dea75f0c8c18f93ae97e3013c5f8581b88fa5c22ac9c2912b25606628281a10a754ae60cb92b8a9176064045948b0119606602e805b25264dcc0485815839e6052c0bc297072a0af414158158a16065c0be58138c7a0e5414353f589e65a6a9b2c04127e94ade02a848926ca4adac08c2b125b5603e9b39496b01b0e2439d580b83aa50eac04c5c511f951460209450b00f00941425805807e0a6406e80aab00705f423380c6b00303441509562afff0aaca0657fda86a01d2088c111004d563e31e958eaff712dcb634945852625129fcc42927f15fe612e95b125a15fde4048936afeb00bcbf9c2532e755fc63818736afdf5e4c40557ed8c861a9496957eb884213cc242887a8c831a5434983f30c825fa62ad87a8a5f7142c97d57e781b25bfabf2c63d05095f8e12c97e1805e5cf295fd2bf085d5f7e129973cafbb53dc0a857db891a02e2ab4c63d2ad156c6ad888a2ab0713ccac1549980b2035c9de469987ba1d241c794990f291a4e34c84690d255f66077817aafaf1eac99083e707955f563a287668df71bec19857d3830e06247f357d18a8e055abe7c6ed0bde5f361b9872aaf970dd4a09579987ba5e62be4d30f126d5f1e0a181dcaf8b04bc0a857c391064c4abe0c88310dd14c629883c490e30404438814caf7f1bdc19857bd912a1d92974c61b25d11f763ee838325555be637896f8af771bfc39b57b98e8a4de2bdbc3f10f555ed63da97b38e861e5abd8d02903164202bd7c1d303b253fab55d6ab29015eb63038690af570f5cb1b57a98e5a5e9e3b388e1124d) (q (ReplayFast.packedGroup 6 0x21eaadac62b090e21fa95fc031259616ac148825311464afc40895b4a65b06dc996587f87ce1eaac3ec481231561ee44e88bd129d61e62ed8444b0ef114c22048e9921e234448f410b89360b54474810b019961d6a148284b0c30264c3058738ba61112c38c62b0ca503f607e87f6b0df3e74b188fdcb0db5f3c496c8f5125961ae04c94e2b0d3114c58a586791d623c448f586591de2494397575d89361c7c39082d52eb9618ea6c8f8ab0c313e4b56585f8c566162c2ec5710cad616e6dc92cab06300f42d59830b0b300f42d582910c89615e23e847f22e561560678b252cca1ad2c29c03b1d396146c2790f0962f19e458b584fa9ee48f2c26c4491629612e0d780aab09301040ad80ed0241611e4a79385a70a535ac22c47d3072128a0cdc19b030160fe0ad80ed028960e69c292caac634b2c01e85ab05222274b188644b06318ac32255bf888e24ccadf8440a93706dca4d579f892a5e7ab05c62b2c1560b610893da90fb107c43e53f3802e4f620cfc29d0732067cb3c96bd27e602caa6cc09929b155ee1cc83caa59f1414abd41db806e062cc1592cf0145018603081dab05713e40c58522b033169489c5813834a5f5ac07c427089a25babebc411079d5ed6230846f0cd95e7e390872300ca1112bbfc4730cd21964337574d895e131a8add1530af6456ab99c0a326ce10b2163c0d9058e0754062573180fe0242b7fd4f7107e531aa32c48108fe495a939c0d92c960b1c16196ff092a019403f8447088210fc048872124e61b949494f498aee15f47a44417863651941064269882e09a418d4e659cca12f46d2572982be509a16cc47d08fe3c620a0c0d90596032c16c863709361a8434b8141062e1b7c20d87a8ae2f0a94ac75673b01e53daae5c0372a4b572c251527d8c7a5492079c07f01ae592c16382c326d212542138059008203cca1393b302c6563457d813d8e42111203fc0d72c960b1c9b48495293201641358267027a01fc220843f0db2050c93e413d84ce09ac06b964b058e0b0c9b48495084e526402c93b325aa2bec22287210b7e04f2afcc449011954ae152978caa2311cca954b3188ba2cc2a71c47f29b313f443d5465828e092403a5463809e5212a0ac4f909e644da9d7c49900b2035ca32536d8c7a0afc14352f98a46115425052a9864e0ca41e64e87865a0ca40c04d718c5221ea085c1b70f1a154a03bc29f021601dc6b84e5f8a0a59a272cc28f2551391e38684cc9a030164115c0d526c901de680859b00ee08ac6ee4de5902a3702680ce591a0136de2168d8fa70a129a680cd011c8e4db46f28db69a0334046f28e6326da50546c74de5832e072c6dfc63d2ce53466010817a9a0301dc72f8de51a324db414797751036205442d88bb275e5c8468095411b7d34661928323063e00dc20f8095051e5dd440d881310b61fdc9d78223008e346412480d5284937966d5936d1bc9397e0d281cb25f13966239982c9b931184237866e9b8322ecb904077821601dc6b84dbdaafe14ea065c49903ae032a6bfc789079535f636686db0b750c569cb94e282830b2c24d86372a224ef434b8315062e032c0a083f306fe49f257dc72302860d82489c77f2c4d09d639095f880ef01dc15f839701b2244c226863d050a084403b831f08220c4413a837915f50e5e31e82bf050a007435580d9072e03226bbc7f7101535ae31e95310511356e2398789035a4e1a6acc48b28c504f602c937300fe04f2676c7070b750e5e22e8cec81e7056ca13407781e611cc08580370f120e5c3508d591cf235acb0c94d91176166c40a889b0cde0274216846f00ed35661cb86ad0d421aac079878908e600dc06b957d08f611a424a84990cde166c6de8d5915fe397c724878f04f60614b278449162d2bfe01b8afe9ab3396457fcae5129d0e5e67f80f3872e042c6ac8d5b0d562bfc6bf85a501e52bfe1cb8d591ab61a84355936d006e55f423482bf2e2637046e485a515fd356e6bb8e8681e74db46ad803701e635ac2858d7d2db310bc744d3852e413a1e0858d709aef035c6764d59821600dc6bb94991d1235643558e871c8e59f62d294d89ab3042c6bb80d7072e33b631e82bf0cda0a1c1d28316872f042cb3e40f3a6da555418e8ced1ab2356c0cd80ef030255441cb945701e559f6230845d2afa35dc9b694151ab659a46ac44e388ae60c209fc13f09c5522e070948aa57f00f495f567783265d32b29c0d52e6556de24695b6ac9f4d14beb53a989064ea2b26c18b2e51553627e954c8503061c14055f188e657c2b23c3752c8d331e1b38cc6ac731bacb1c561b852a594aad0c4812c1d532e01e94ca9257125c49553af805e4ebaaa9c5872efd5546020967c808b162402255118596586aa6bc03d299d524e01794ce80cf019ca6b548f883e5442075c32501d520b6192882c8ff30c943fc44ad884612b2a44c03b291d518614f9812a7ef03449fb544d87ae5ed2a07c0df2e6114f6244853ca6d70f74bcf53278bd65c5a47dc49311f537ee2c496d89bd3033ca074dcf86d2593a686c3dd2c990b6624d82d89a07073ca494cf78312522248fc5eb123d1916a26842e86f71914aa8406b86f601aa09dc13b26d512d639184b499e71c049934b3188d219b242cc42f108b4e14b684077830a01da258c5750a71042e25880370c7a0a7c08588451662) (ReplayFast.packedGroup 6 0x123c01b841f012a062c6bb8f2c9187123c01b841f04320874ca2914d1dda44ec02480731022228c461976eb28b02540c58d771e79650e11f991b0e421c7417c82ff0c416506146859b127264dc355993dac0e59a4c9e57b1af6264fec9f961920c164fe0c595a1203564ce31e812307560a240109932b27b41b40c5901cb26f361c83e823f03164092c98c59b051a64c410c821d326d64ee24799351aee64e6b0c8f28b26f64bc49c8095083e00dc2478e5f326a35dc79959359dda5cf489d568b891e13f40de968a9aef01241c0807302d635daa1ec123066e639ca1e9937079614ec1cd84630dce64d4142593782460cdc3ba83ab0dce0a0cc9ac0f13267005c0905931851a166cc978939006e64ac216889d117a5864833592f8d56563ac95c28d034a166c25b90732fa31e24bbf48d18a7a573c9509299046e246446897d0858b0b14c95592d8da61cea203c2bd080e0c42969c64325a564ae1648360b2530aacc725927806e574ac92c1b731c9574eae996d0b2474aac39d87030a75648616093d8b23f1e749f6c2c127d964762418e9cb23759a42379712b2330afca024797a6ee1e5a590c7db2a9d104e3578413062d2c063c68b010f721eec590591788360364c70549d88361abca4e565586520cac14552e5a9e2595497286cd0f595cc63ae83c68db30164163949901b21254bcf964b2e62110416186d92525645614a98b6b2272454c88c8c12c31643e1249736b21b51bc900590b81b2642615f80cab20f15ec24f5367a92e4d9ca44528da51a195ac79c29731e5529e2d594a6a5d70f2c97583c4b20b123443d59038ec661c2c80d24f1e6e59648fd58ff85820a5c18958fd852e5102c7dc009021d6176c2e881ab1f30a54ae8c0370b565742af5c81b0c5657aa221c05f08850dee2e8837ab1ef347c68e8360b1eb55c42728444b1e70aec18858bd809255949e181470492080cc5e8310b1e31c7c34958ef89e6147aa1bd547286e048211fd66908d608fac76c57d305563ae44d88bd085e203cb8658e9802e049ac73c32706520f12c72c4832da2579c05e58e3903e5032c70c297062159ce76896731e45609614b9824b1bf057c04958258d4a6092c6ed00b2ce641b2c6dc03731a550d69e894352ac954de2cd9536b1b31c7438f87f2b1af16249e481ad1bf601acbeb58d580be1122c69c4832a4950060e7819707325002946c037251904de1068137041163461468185082d633e315935cb19b484c25e90dcb1974ffc37358c98b8214f2c63c1b704115d6e223975aa617057c98554c3836e530ac62c0373187027c40b889d2b56630625b8dfab17f083c14558bd836e0aac05b58a1836e081ab99c4930ba65fb2a3ac815113651c26bccd791af651d238bc0370a6614e425b81852e6519ee38b87190cf51916c508645231162ee0c3809cb17301ac1e7464592721912ae8c62b2ba162de2409524b16b4afc790575f896a5d7c27458b3888e62c61368265272e0314a1498afb07e62b627384af034a6122a79c18730de53cabfec2532ffa5dd2c53c24929c9628632298a1314b24e490c58a1b1421914c52828f314d6296b188037051e5494ae6847f23ee629492280651e664f84c55c25331530aac96d58a7806e027ca9296c7102a120425b88bb24a2129c9e685750a2e1d749ce923eb14b5504b2c91f2a71b08ec9c658a1ac6219141478645006e027c40b889d312f10bcc4ac5a5249518ce20a8197040d03f607e807089f718cc27d887ab1231c1c2de52d9a5b25c1ac19c4813065600e01b8e9ca99b22eca6688bcabeb181435a547f86520cac9ec487d8666048a322c87d0c8a624489993f7b0064fda43ec64531220344c5080132bea625cc4a947f013221f427e9214b12b62440689895314121f690a887d24356286c4d9890b12f191490c58918c8a3f22c37c48b29b1614607884c6a8ff107c8bd9181091651fa43ec48b10f94f8624c81d701991a3e345868f0c414cb6c2f967f298d229ea63932d19ed1916c3780d127c200c4c289897313a229c00998032bea191423f841f2226462ca3fc09909fa18acc4848a7b0a2625cc4e93f727aa62849ea93f730a2625cc4e80d1083e075cb8080cb0556444c8c5918322de026427c84810c566184ada88b9114e244424f81bb0cfe15d4a3f5897ac626146c4d80130086625c92896191176226cc2898a381a20a74ab14645883e466c88a92cb0b5618ac44c864530c20a34ab1918e91b353dc46c985eb13f134c0db9834b007004c00a80d103960654c01585f89f212f40c48520a7c361bcc4f8ef7313a4f84c4f985f1e6962868c19185083e5c8445c911330c2462ac4fc03f31354f867999541313e491423f85772bde512c44d984f01a239d473b90f125ea5ca4a6b845d2496569c9f081d12875627ea25923cb13b0344c4a989b81a25cbac4cc5b9164915b6391871f0ad9625e06893a487170ccc1c5589580264e92c49c49508824da42eb81d503a250ec9498090a783072c9e05891915a4b2ac47c57d094d225644a83fe91ab235441e97dcb11b075c16a9404a623247c98897dc91d3013c01888e900e5622e097890e91d306ec21b8bf1025e23a2c44c0312fe54eae24c93aab10f072ca234db99b7253dac42d4290189620e11d8270b103241c32b4909833e444232ac42f12121952243c62b090e))) (q (ReplayFast.packedGroup 6 0x2b7c40a866911761a84b0c908c81d71e24239866e81cb0394075812904c603ac14686ab08220c5c1558037034a10bc451881111324a54c5e889d117a17fc688841708f517fe24195bd017a15d4c634263806e10bc451881111324a541468939034a1044c5e88451e5104a601b842f11462074408889d117a04a413d828d11863574355841106360614c128d8b0cd20f2c30a83991b1a1fd43f6858729d904a649c8ec320ce1044a408129304a634484885752e2903ae01b842f04f603ac13188c308f700dc217827b04c61aac20888a31022226494a828d08f6346c2ff82492d7e20ea2ffc31331fe0aac2ff818b0dad346e20881a51146204444c9295047e36fc68881b7016d1b5e7719303227917fe7919303244911ee01b885885771b5c2634263913a22f44518811113224e413188451cae488c11f818b2275098e94a8939006e107c04a96d11e520124b5f847b1cbe02e410a913b02d61fda075c27b006e10bc44e88bd051a03ac4618d5d0576098c17c82490d56069420898e704f600dc217889d117a228442d863d1a36518414285ff0042083c00b8229065e5f5c08f8d8b31e2513a6aecd6f20c208fc0c5901a85771aac208831311860694c73863d31fe0aec15e8d1b0b6216cc6c58b310cda604c1e597b52cf20ccc1cd8d8d1af2062cb908d5d20421b9c1b0858703a61386270856a9af335ec83f8d79289e12042508575040e1fc40e987ac9b1b3714b0c907e9b171dfc6de823f1b1635ecad08d8c9b7b1dfc6de8dc5831640a4c9f90269b7b5864ca04d1b8d5624e433499430efe5ec4c9b48c38d5618f4a9544178d56069420898e7325e54ac3c484730b6611bc6de40eb806e10bc44e88bd1146204449c8ec320ce105c124943f20b25ccc075441782521044c7f80ea82531a94075d61921210396094841701ca03ac35588c281d724e401b95d31b8903960948417051a166c075992f0d56581c33496690432087435581850822639cc12831b062e098c15582bd01ca346c79f818b1ddd346e2478d1b2ede3b8a68dc185328e346ca2799250405039601b804901ca01cc24798e281d7087410c8411127200dc20f847b01d6651475e8d21047e3bb275ec18500920e0403981b7101e082445e85751d7356f490c40eb927211ec07c8037012a144c0758f32917f1874575447b891e5c3220bc59b051a11ec20b86ab0cd2581cc97875d0efe08748a88eb91d8e3af42be966908223accc12982b1d8a4b3445f95a0a2a3166c355828d0cd2069456fc037083e02749408817096e203cba0993291870694571441788f60a3449c8ec320ce06942089481043a609440b881515c22b7c848880f11761874240978b082d11ee2cd9495051a1aacc97993c8253166c1468939006e107c094847b25f252b4461809d2502204c40a9295114a22ec6e284a13256234410e95791ea25ccc78e4dc59e52370e10e957891870a342cd92f9043a0864233845d08f603e449c8037083e650ca1b88c3328a4534776913b1b8a370c8ac9733092e5bac8979151299a5c82a1bc1a50822639c07c8939006e0254289947101d63d4469082c12882507c01080170422084c1cd8395289e50da075c41f009203ac039880d11360044255842ca8e300dc20f809530463bb4c9d88bb1172205444d88b328e215d42c485851ea65a2c7a2543d834a1044c7382ff2c320a1c14288bb072a0844109889b2879608e6bb9934a95b0a342cd92f9292b24e483952f98d5653a2094c12931d200dc04e8819259a205c407841f250212dc0d2859b051a650cc9592f9292a1aac334875d0efe64cc0a395651e6e608c77298ed1e41525601b809d102624e4b86821d2af23d4435297330c86525478e52f9851a166c01b809d102a22ec40c92cd127252b435586690eba1dfcca0907720be15f497c592b806e027440a88bb102e203c20f928132560874abc96191e4164ae146859b096e069449c821d20e61aac3349933028e01d4b0c8eb8b1d30a342cd992f006e027440a88bb1026229494a841f250224e4c7494ad043a55e47948f512b7a5ccc4688f1cb1d3107c940828d0b3664bc01b809d102a22ec49c992b043a55e4c9c40b7809202dc03982ab04920c4a094c12932620a340d2859b1272650cc9b98e90d5619a410c821d01ca608cca3c18b1dc9608e0d2841131ce3cfc68d982281cb00dc0248073101a226c21684b701ca122424191e32e66486ac74c939006e107c04a970d04320874ca298e91dd964de0d2841131ce64dc35586693282062c8138d5d304565060d2841131ce41fc6bd982385825104a0f94610042005c10883ab304564c6146859b325e069420898e7127200dc20f8095328652b410c821d2e1a63a46908f510d4a5ccc32182c128823c74a0f8211042652541ca8899287b513c21684b7287963a60248d7700e6456440586a52e66190ca4a912eae1b122424192332e6647aa075c04900e6203400883811aee04c40c780eb109152b68488ec320ce5cccbf6821d20b21704a1f847d295a5c22094c1a50b360a3449c99313282650c46186ab051a230c2cd8669091e00dc10c821d025212dc21688a3113a204445e96192ede5c34771576f806e107c04a818b1aee3c8a094c48f2ede3b94072d933028e18f401b841f012a0124ab28129101a0aac0088287050a03941d598e8aedf) (q (ReplayFast.packedGroup 6 0x35c6bb43eb80b2035c062829b26da5f941f5801729611dd63ba97729aef016495280c908d235be14b828481e3130c07881209a371c3426386e10b750b4e02e82d3006e54e2660c4bd2479227e02a94ca85a701742f382d304f624e4c4a42d385a6360ca478939247a0614146841131ce0174a4a82d31b06061c44f8939051a395c6b7489f8bce24e401b8845312d20ce0de90fe9003062c8a342d3a92a017449c803705a603840af8e5f0aea200444e88bd1d7120062f3989685a70174a4a89392e163ca40adc84529ad03eeb54815b0cd5017602e80fb05a62002105d4f7113e4b3441984bd2dfe039cc2f81b704160432400d0ef291e48ea1c5c20f0fed0b4e07d880105a6485c01b98d32da20a3445d8815013a06141c548c3885e10b436bc59b096e5dfa20bc1ad08220a943c483cf2e2e5e74c2042d381f641c2131c78f198103ee07d98431001086623e84a081eb03d426640fb81f62004355805d006e027c40b889d085e166c16982192e2e59ca10cc26305a600dc07d809f102e227421796c700ba107c10c90dc85a703ecc6d826381f6200402e826331b9086604f8817101e204c04a821881f70b4c4008d871b4e230c355948f1e461b5c0c39135030a0a3401b863d2cf219ac2cd80fb085d0b4e6c388011b4e0a3420882d30d5635dca4780372ba618f40c281871dce5c4c68d8dbe85a70a343558037083e02540248e77030a105c216810301fe5594169880d0556004410797e49b4f523c461906c9b0f361c400805d1b4d35deb8b8d77071539de2419579290209244098313252a5ffa729c42f043a5afa6d3c8c321ba104403b80371da6369c87596eb1ca60274ade81850a32105c2164e53806e63ac45d4dc588e619a4bda8d770a71361e02e900a9b0b0e64ba1480180ba525449c8d831b0a5254c52828d127200dcb6888bb102a226c04e984f030e39d473b91470822189a10cc0492d7e085c07e42158432004207dc049006e107c04a88a310225594b5f821501f620026c1c93921e1105e02488991146227494a8811117a105a6b7c627227524ce44d81030859189e28281ad073203040c087750f0e008407a94110511056e31e8d6e816f062c978405d816e394c02e98db242d02de05b8d871ca6017401b953702b609ac35582a50cd200dc04f8813252a2294c6d91e3253214f415585c106261f74310415b8d5649f4355826b088e189c020805f011e056c31185d7126609d49da836105360af433487dd062502de6e28d871ca6017475e80b71e410b161b88049281a02e41188d82816f00dca1a81472d8e4f444099295102e203c44e842f0b361aac01b96bf049209d425b82a5034a10446e183130246639c05b82ab066606dca069299040e123c2c591e3058a486a75ece5300ba636a74acf491e7215ec7a04e93885e166cb8b4e539ca641c272fc1a51cab10441064e5380ba00dc04f88151176417c729894f20a1394e01b809f102a22ecb99961920e9371601b805d013e205c44e842f0b3604a46c342c589221aac31b85d3058a4d24c7a4dc3854a5bf2162c6ab0c6e174c16286949b7b11bc29d4263806e027c40b889d04c610ba6c7c481210d361e02e8d872929363618182fb05090c2e185820c9b17166ca2d4d8792723616c6d92189b0704b41ef929a9af708441454d79918e05426bbc1852f3535be1cc866d0f0a35aa430c0ef0f5b064c08f447b8b3649f21c5c03708f6166c42c40e5888e10fa02ec38b01ca0174146893910c248b47288e53034a03840af84110406083468f8d6f1aee0c5c15e82c126e661240e98ce525ce162c3d6877f0fd935de07081a502be104410682030d5a0beca30937303a6162a6b7c63d0f1254ac075981305f60cdca9897e49a3f057c020809131aa0222430cd1f10c1357615e94609a3f120c020828d006e0694070815f0822080c10681b70aea56f445d88b911364a5421680bd096e0aacab4812090c301041468939006e3a5474981a501c2057c2088d1f041a15d4ade88bb113610b425b984902424dcc010981680bb09ac14689391aba21840208e551cae0694070815f08220c4404482030036017402d83ef2aa20d826aed927030a09ac1468d1f81c2057c20882030622346e0db9928871703941c5907095bf363c217438b92720384146826b07162186355984087170a3413580411b0a361c20398df02be1044c2094af0c320e2a41dd6070a1a4d6236bcdc304f517fe3b586e68963054441a8861056d098e2cd81298d565c5a072c03701ca04a48388263085e09ec451881111324a540c2828d006e104442298bd1e4d04a60728939006e107c04a81a5082204a4131842f04f62264451889d252a204445e84b1108a394c793823f00925afc89c821503161fdc910816b0f1211cc05c9387091a48a2258cf4b245a012420bd565090656f405c81470aea6282131c28d0b36098c20b8e531e4e08fc10e863d303255e4075818b2441105e01b95d3082e098a23dc78908e603acbe8846f096e12c46db44178b360a3431e80eb043a105c68f8f3b047e062c7754417806e5cf2131c939006e107c04a8f4b1d2a48b42418219043a55e411f8d7722a904a60d2828d127200dc760908b20ca360c31e823f204604a413d818b20f654ac350943d211904a68118939211618f4146859b043a03ac83d818b2cda) (ReplayFast.packedGroup 6 0x47041488f96ab83570405d586f85f6620ac33c0412ced618e0de94c7251e4a82c27c07330830b14ab2419b8a1e066aa9ec77d2a7903f601680fcb057125c34d86950f3a1aeac12c64501c5608e1548670b033010c0d19558b02f00dc20f809509f221ec4099672b02700ac40a9672b013125cc8f57ff871a33daa46c58729195f6e154877f18715ec60c59480af37166c14f8668abaf11ccaeb45978482165c2f0578b80c20172276d8ad09d95bbe09697192ddd5dfe198818f109a21d2bb9c7e50c1a1ce2bb7c3830e021f9c39d576d8c1a4b72babc7190b1a619a15dc6cb05755d1e37286d3098d5d0e2bd9716ae835cd4920857724392c263d88b08ae6b15e42bd9212ae2f492490a857d24715c4616a9478ae1b013c23e95c5ab8a128ab73c8bb102a5dd207ad447033a03d2b48d2b52bce129ab43c0c907de031ab42c749071d59f6239877d187159e60d1955cace7062c04e565585325892b29c0492fb55876381873aac2700d4c6955edac26606aae9c035052a586c22b9524ab77019424a84408f5b01043d652ef80864bbc0d195968f5b0c9c196815f0f59565e36986e5064e0cb42638126ab1b120ca0652c180824b02ac3cae5094155f624b93fcaad31e249ce554588ee034497a553983525c42a94d6192bce52a2a88c25325b5542e195832d084e5db2846c1992119540631b84732c4153ce1b39544a9cb018432254b786520c9c15194b682f70ca4196817aa9a3197457754cd806a5732a5bc411078951fe155947ea9630ca419681cb02f7065c0bd54afa86e39d2130c329065a0982a56c25329ca4f829fac57727e952663228e0ea92b094c68a547186560ca4a945467917622e440a92952751516eb16800131a550f601b827b013e0614b485435851a50d2a1bc29f286b0cac1949684a8230a74a05c351069e0cac19482830512190c16d53af805a4db612e973a9a47094c691530386560ca4b4352f98056549289ac03f22694b4645c9714a5530cac1949920a54b4a046ef51598366456294dd5bb10254a06195832905365a12939c2ab27b1488eb85805ca2b31e24954515588e654828a8ce75065632f289dc0332dc544d6195832d084e52da481d3251205424637b97d4a11b1414743505988ee00fca8550218b6654427a0c2952bd6587a1cec007001a5ab20cdc0ef073a066a794c76f1d713b163ba853a9d7b24e48d74eb98fea1fc439a87a106c13a5e40a8c6c9d2300acb0e4e7784b201d272bd4df0a75371e38786e69b83618445c4da9ac3222ec40a961e9b4f00d404f45298b6614a26c3c02b32293616233853a9b0733b47ee42678086099a6bfd6931b8135deac48571322131b645d961898cf1c64b8446b1805e62da2f9c4992b09104e14b841287d711dcacb431981de066a17bd2d129a2518a163c5c504b2168c2f99746858714140d08d8480ff0e6406b406180c201fc709406180c201fc70742618396031c233818281e7168c592406180c2098206bc29b26d90186030804101e6016406b82c72e520bdc9b99501315d018606b849900c24ebc1a4958c84c3016406b82c7063200fc13082c30111098602c82c704c24dca18cd54118ce01fc02c80d7063251bc15f8449234a0314b2990bb1f4e31b40db81cb28ee446218ccc6701ae526421982bf2ca61124048991707d61ac418c4d2b88220a946bf4d0b806a53ca423c84711c533162408cbb806a5492541ca13043e287a161d29305865d5a327c41117a90c6602c82c725260b0c18c4311806a00e47b942678546612a130c26104ce00fc02c82c701ae0d4c1af9653062a0bccb9a407f81a601fa045c03d2cf901fe03f949901163f7a03fc3111a164b2c44c862b0b5601fc2dc95410116107c02c80d7293251bc15f8901089203140e881cb09da32ec3278fcd30de3e2a327c41f0c564b2c44c85ab0b722a0c43d889d117a22842b898310c9e127c662828d0eba14542a086b131ae3f8a188d5410116107c02c80d7293209ac93989011a1618ac9658899057e03140e5831130c63f32188c05901ae03140e592cb113a22f444c862b2a82022c20f98311f1a127c146986f30c215d418893c91fc5342e03f808b1fb933b668592ca8dab1b542dd407f99da09ac03f84490116566415f863d2caa351c1f54ced99da55f2694cd2b1a520d82676c49501ae0164ac395f9002e32f615f951a992f10ac22f846d0cda33b43354c6f8b4a6022634d4d71fb51b66240847f1fe1022e04586d918cf035c208826b17ab0afcc7046d9a8de112218cc05901ae03140f383188daf00dc40a889b013a10bc21681850dad09e61528c66845716ec387870d2dcd022e15f80591aee09e4636826701ae03140648469051a08ac6349655002e084cb29808b0d9657fc0f481df067216eca338c6f0b4a1b645ea4c6f81ae09e402c8d7718da032423496551ce6594a636c28d00b2035c046801718d10c4602c80d7018a079c1884c69aafa0afca054bd5997a2f5465b8c598a3243aa36ccc9717aa042465b42799aee1b6402c822b2a8224e406b94992afa0afc23480c52caa06dc0e58c6904f2594c62c8e911b8e51dc6d44c6980b2035c15f957d08d2023400b8d6e98cf1ab4af64c5981ae0164064849908d2526414d936d2caa0fac62c8c6929da1b2c36a871d18de16ec636867918ce17a474b4d77857e))))) (q (q (q (ReplayFast.packedGroup 6 0x4a6494a88b909464aa46eb56bba8b6077ca1b80db295e1b8c36985b52d76168c14e8af2ad773944b188e20a8e326143dc8980a8b7077ca388d4328b635b46c094af2d76115cb0d56bba95e600c6b1545b83be516c6a196bb1ca251fc9dd56bb9a865b44195832924e6519aa84d2732d75541624192f8a8b752bca3881df2552375c6af8df11a5e120cc018dcaa8930d441a7834706a6168cc7b5411a8e2502a9dac06129ca372a68ac25306a20d3c1a3835304aa63da0efc6a503be3904a388ddf1a2a35cc241804906560ca41299363a4e6570271ec2ab252a175271cc4832b811a3623f857b094a4d8c2a841df8d4a1a3401f941100b2542406793b52eee077ca244907920e12926b3d4e51a651a3635286a328b65964a57832b06524f64a3882ab0d1a1a2ca828d432c3e205445d8813252a0cac19698bd1c7a359c24185d5017a129402381b70aea15eccc4856f1c7162f6c908813252a4a646b155059bae34f471998bd1ad9516eb2c94af06560ca401493d928e20aaca2d8dd71a7a38cc6b695052e0d516ea2d8dcb1a6637fcc5e8d62a8b7516cb188d2ea8b7516cc908d66b34315941f981430f521b74277599f80620874b9e599d87be04b498f58418092120c04f98412a3901ee024807ab3371a543d35999885611b42dd85bd0d5266529b8c03726e210c2ccbc42908be14e4267599588be19b42de4dbd9b7a5e32cc9c3e70f5166467c38fad03123dcacc7cfe70b563eb2be9c7e90d75453687c97d3229966362419852b1ff120cc7f598b8c8a45a2a19c28f05223f9a18cc319033650ca662d8af198966262358026a65b06f4996598788fe4e1274fce9f04b23e82bc4cf792f123f5acc2c45f08da19ba1c8c3db0721660e494872cb30315241f197b291cb23942c0597f9376009abb2c4652ec965f602c80c4b2f70084145574192864daa6c2c45d1b095c5eba09716b0f301a42499878b2f34774bc58ff8b2ef413402e8f6cb2eb23cc2e557c98a2e5f243b4597380c23d9cbc59046b2e3117c23585349b7b118c6de596f8a9a055acb6c71d0e3e1faab48d691159d65ae236802505155a462f78a04a7b7147428d8a928bb715dcb48443b848e4f6c2ed95f8822f10ec2754111822e0442c56c23b018662b2c20c817101e204c94a802b308165a64a79967abaa573acb2c4f30aee6552c33c15f30cd64f674494f6abfb190cc15548580aa64f4a4248d588fa00c402782192bfa22ec45c88bd11362294407842d037601cc25c812f06e2235426c5535806254d49e854db80aa1224a6d59638e6e4b7437f8666a76f0a449db5961807e033c057595f91061012caec4831132227494a88a5117a4a84ae785470941656e990869287170e2c14559598582507a984c52d0991044e08993088df7040437d59578eaa1e92c0ec1b32fa1575e23984ff0efa575c29c84b7030a6072caac4bd2d3508b6354822cb2a708ec16d58e183164052962c49b258958060c498e0abd757ac050469988c6580233bc6770d31566e37895a30c73566c49345ff8c7a0a1a116c22d0c721ddc2d98668845b19ac33685b30b6217fa112c02f00dd0016116800504496546ca8919104a63ceaca8c25504b23be2ca7c5ab0b464722ca6c427089d562e2d191be8ab31564ac546e18dc21b6c288594b8dc21b3c263490386de1bc4481594986aa0d241375947837a0e02bfcc0312ff106e60dc962cb28b11f4a225943a542579c10c53dd83964f72968d6ad25a1650606d844ab27f220cb42588580b66212c9ed5d52da159fe0689538a88b0254a225487a90e59fcc2f593b8042060ac9cd67303165bc2c98d6bf101a226ca4944038e320dac119840286f30c9c1bc8360a9d717f4a75440587b64c4a200c405067a1002992c363264a590ac52c6f1266e568a659d33d2b4532c66598cb1314a32d2c1ec421009e60f2c74c8bb129d147e25b851eb17701949f052af805e4aba659c78d196554f6239953cb05b00ccc5d4407852e101a167c2cf305936fe14f8dbea5ab542c96a5393891e4e4ac1fc58532615dce1c19772a96f06a4a5b568587ba5a12bedc4772fb5370e3568dc280b7016cc1f572981aa5ca2c10c64330415dae0a198e8a94706ccbb548438132210a21cc4970871169e2d394a292170264485572589165c92c9bc75508e164d63cc8690b233072cc8c593189fe595a468d295114a2342c97c0df04cd536e34b869105561704a6d592b855651f2adfc05f2b7d64a6315848b0cf9121e2108486b24b0a6c31e84732a5d648601b95cca70b4e14251591f807a169456f53ef805e4fba810c5b12041645e35699158efa5ed4a9e591190a60712b60c2532d8163fe25195db2ac963d614998d29ca700c4407889d1ca563c62cd92c2abfb11f4afe58ed8d224d24a1656a78c565a9ac75c2b12775569624795a4b1d31564a6f5821852e6082c71c4831d3a0004b1658e18076082ac6fc4bd031a5a64a4b58dd864e0de49cb58d782be069410158d5aa9e047ac68c3b907460a221f7c68b07e21e9a03ec3ef00f9631e00e8017011962f6a829774b15f0a548e058958b566252659ccb1314a32cac56c3ef05b562963dc98a499671ec465958a58f7e33a2920d241238a12f487a58a1a2c2460c25e90aeb12f0d4c37284e8a5d70d2420483e925d55b762d296dca9ab00dca6a8430b107) (ReplayFast.packedGroup 6 0x123c45b432b9c82377c49c8ced065652dc6ef4423a95e19246ef80e1014a1b8c36983270b7a2c9457e8423043e09ac577434d83160d322dbc5c130650f7694b9652878f168c626432ba5523552105c1ef018d02961e3820b065637d4052828d052a34bc0d4941131ce105435b43c7814a0a44a57432ba86a0292105d281296e0294a578329051a0c9c20883c5032e06940c283c7026a0d441a7834706560d4c14a8d491a4e34a4141803905fe082c1ee43c788220f1a1eed4b71a6505ee032849530ed02960bd80a522a20f72052c17b014a1abc3248411052e0f1e36f86d306520c9c1e383c5035a1e2a20cc49500ca5adc3018444814b05ec1ee8061014a1064069862b0b6e24e467c935d1a9916de69986b11a0d10660bd83dd00c216da1eec41902f60f7469e829902f619ec20c83dd1a7a037401f832b06525d5405743dd814a05eca57862b06560ca41938035052e0a0c17e83dc8cf71064052817b0cf635b46878d3d091e0a5c195832905060aac372d35527a119ee20c80a502f60cac1948d6d1a1e381ca57848f009218ac2d58651120a4a5414c94b9050516de70380a51a1e3944c6794ae883305eca5b94af014a35dc05294af02f616ac69994af006a18ac20c875d06520c9c2088297078d1096673942b0f6a1efc3e08ce28847168c93942e98f6229ea052c0a51cf509be42f89312f990986158848f2b8105ee720817b014a0d441a394af0c921adc35a95f50c3a09bc2db94af0492108c31584810f5e109413082e91a5e57446e542e9a95e0c7433d803b05d21b9469242e9a95e18ac18e95c70832206c409857127422454174467b9ac6604469942618c92191402c954101aa56ec6b38da71bfe098470e8813084253646d84425a95e18ac324944b0cf65264212467b9b96529c6f34425a26a10942a5d2950a9516dea5784230f5e192433d85b701b64bbc6d245b7a95e0c742db8d2f1a4a34cc372c0bd2b2519ee3228d011b3516dea57831d0b6e369c40d88130ae24e8448a987105d30e4c17445b7a95e365c6e5832d0b560614af544239c5237e40efd631295d05ee0528ddf03be3904a5786490d6e1ebc0bd84230b6e191471445b79b12120c25188bb102a571ca05829d1aa9108e21194af063a152c94a88b5084a44d4b0c88bb118220549bd93a12b8e61c41c98d248a9722e4b0c4425a95e60c46b1939f1bfd108ea57864929310e76c4b96b6817b12043158905116a19ec486886d252a0ac49c992b5017a0bb4bbd83d7073a152cbcb87472a590e4e240862b0cf64a541589393256a02f4176977b0e860f5c1ce854b2f2e54b2174d5931ac505ee6ef949502f5077e6ef817b014a52bc32486b7026a36940d281df065a0ba4691432d864e0cb496042e9a95e0cf43ae82e930e10cf61948327082a0f22174c90d103a5dd46a141df8346010cacb417b814a0ca419381df0f5e0ba46fc8dd7295e04d420a8de7067a0f241e2875d0fb261c4482890d252a207414e8d2f292e365c1c9818b1b5a52c43d6817b25f6357c68281b72ca637aa1c9c329064e2e7c5c88b9312062e5219ed4af0c5633c418e81850352065c0d28d2f1b5a365c27c949724de00cc1408813276261843798745084a108c4f888eb11221002174c1df014a3904a5786490d6a0ba41c98135067a39ec1588d73090206940cb81a9295e192436986e50c8a385c69983111b62366c26784f9012a5dd4b9384191026145c4fb96ac87bb5cc420c4393a5b606a46a1433da95e0cac19486290c5606a414598a91aa90ba6a5780a506560ca417486290c560a2c14482ab053a4b6c6aa42e98bce1ebc19483270b6e0ba46108c1517261f543f287e10fd230ac6138c2918461d0c37895a30a365e9a174c5b70bce52bc3d787310e9227bc445888f067a0f641ed83dd05d221a49bd88410ca60e4c61887d518a90e4e3a295a3314a249c4708393298e42424f7c7af0eba1f843e487d90ca627c44f78c351862241468695a329c65d02447c5b70e621d2444793131865223e3ea96852626315a445c329064e1f941e447498bce1ebc1948327110e222c49489412b461d243f287d907911d2661887e10f5e30c45cf8c530fd2424428d8c488e631ebc1938c1717221f543f287e10fd2307c60d8c1d18321d241ee86eb0a360e3cb6487668b6f179c194832707ea16dc60a83c907a21ebc3ec8c1b06de0ffc44989290e6116de1fa85e7295e1ebc1b185b707a20ffc449888f1252220c9bb95a3181a1d743e487d90ca6281c5048c55120a3434a71936a981b0ca4a8145b787ea0ca419385e707920d8c3d787c90fb230ac6138cb32c8509de28d876683bf0294a1b86b6814b516c98194af25523744a2d81df06a20d1c195832904ee02946f88d1d1ca216dc0688d810092120c68a93628b6f1b8c3698d150b6e49cc57640a5868e0d446e881df04ee516c37186d3014a303467e94491a2a16dc5764cfda8b637440ef80a5181a0d1c1a8827704ba1b8c36985b7276930366828dd72c66372a052c32b065202946828dd701a254246af40a5868e0d4413b8d150da61b8c2db8cc9089a168c2138c0d014a4ecca8580472dbe5aec687947f19f95aee01797f92e7a381a9dac5a315d949ce2d58e209ba35aeca2d9437276a374493992a91abd49ce194832b091249ccc5e4dd1a26a00fca078dd0b17b)) (q (ReplayFast.packedGroup 6 0x1c0c29b8bf517fa2e14601851b020243aa4f8c7d507061cea472c3830faa0f9c39d86e90d9a1c0c3d3868519222ffc653836713e11b161d087d503f60ecc25f8b6f07720eec10086c516e22cec5b5851b16be14dc0918b69021243aa362c3832c3912fe18783e70faa07ec1dd83b907420ecc25f87a907de1e9c29f86730d0a08043628b5f16762dc45ad8b6d16d60da43de823716ce24f45ab8a090bda4d4a362c3750d8a24f45e288e5025a2fea472c3752672325464786eb0f7a146c472872c8d8b1c545c78c1517ea2ed464a8c7d1922323c09686eb04620f7c2f68a090f7a1b145c9d5ad0e552e3e38a831f17de2f3c5e58b8517922e4c5d28b8f0bda1ef4cce89252b452fbe378831f0e2a0404198886f190a30945f78c1127fb08dccce4c858de20404198886f063e1c549fe8bff190a5126118999ca6a71b04ad18b4f925a172a25fc3a1076612fc1b4837516bd12fe10084be95fb1a2c35b4a09a8922d3c57e8b6c897f0e841dc83bb076612fc6478bc917fa4d4c5b5493d810a57ea25fc7410d9a1b7425f8bb5179e2cec3de8a092df2144c28b8927178e4c8cbdf80f9099d12fe3a086cd0dba51245af8b710de21ef428d84bf0ece2da449e88732f7e03e4266545bb33a21baa24cc29180632549a9c12d26731bc49a94afd95fa2d5c5af8b710bda1bc43de851b2f4e1caa57ec12d15fa3254614c7bd0a36282257ec10115fa4ce43de85ed185150d60968d54971f08cc11b8b8ea85704b4b8c54138d0a59042f28427092211c433186b6a8174cec39753399b9e4ce40a853fd8bda4ed29e6c03d1a254ed63788101266e373a9d8c1010dee5dfa9bfc60f0891090e34882430d2d4de62cb85e10856009a6fac7630afa37d29b1c6370d3a1a42632d94f239531866308c64920f15f448394c0a6bb5e94b9052c7858235ba6decdad2589315e3c4978d18ae36f28a5c1d7040d394e24193809beb4f349814de78b125e82597d53d0d524b1a060cdbb030e372c0c2911d1bce11cc07080f90f12356c20b841130860a946eb83cf01821ab4a7697952296450c59791489b77061c6fa8e5326ba19146dd9147128a45126ddd363228e1ebc01982932e0e648440d88130ae24e8448a82931b764074896965922920e4cb5353638066451c14997073242206c2b889152296407489684832cb24c0c8a496a70f664e4a9aec18722394d5623f857b26054c4e1499524a6074dfcb8352ef882a5232963c5292be14b060e8980a9beb06140c38dcb1bea4472952c69d2c5137d601980f91be949ce2bd926fadce12928adc29f2fc945460db9942a26b4a54315887b001a4ad2848c25518dd37466e881872265394e0c391129c8f18f414f978c9c3b1d74b534e17853e18f49638dad01d537feb839297256937e615895109ba3372c0c3803301f206146e8911d1beb356c3c484731bea4e7429c84b70a025b1c1468e471b9137d62ba85892286452c23f9907270237c645d828d0dad37466e88187006637c48a3911331ea40726f8c645223937460c381851ba137aea6182069ba3374488e8de79272451a6e8c473054a1e246ad99171bae3744b0c88bb0dae44726ebc6a12c513746893915322b61b5c23f95ee9b97061c0c6914098f743ac0c5909e98f3437487894e52016120cc2d4c778efe1aa43344c6382120cc2630cc7718c61ec46304c778f721ed463b4c6598f631943df8c789b5b1404233902098731dfc14f8c389b4f1dcc3364da587520a226cbc3693149362638484c68eb709f43ad47778ed61ddc9fc47738ee61e149fc4d8189e61d8caaf42278062089a166c211059a5f926bbc253005e30626b6c1b52fa1359e2cd8ade9ac700dc3c4978d0cce0a34a9b4d5f8abe534a6aac3db26f207146a6c855111135261e996369a870364c4381cb00360312699c1971b7d34be3c78d590d0211642e0854f09a6110a694c0012bd1349e2bb84f32bc924361499589120a243494a881d256a0004b834d25851e4e0a691c5772e4d34762a982ab0f1a1a5a68ac05f088e023a687c62b2c35343614882532ed1341eb9f82249a0b0a3ca924cfd80625f7a67cd2a12bce253a678c63d08ee11c2677c7450721339e0de878309fa33ba490c9210f05338e12e973c9967226444e9689117a15d410c483f99ee20fca44431987320a24109831898af11bcab5957e98ab160caeb4c538092394c41185d498930974bb44c35891a0ac43c78680986300c46184c3380925fe2618d4b52d7d30ae15097e48a2b1454b534c27afde5afa611c59b29f53086217859b0542537260fc6a92a5d307631885cc983711dc150996098330124b5f881f2569305e1588905121a15c405e88b510da23049c982ed0f765c52606c6370d4254aa5cfc4970d3e4ff25cac09732092bf6080815126725be225fc51b021212fa504c3750dd65ea2503c36f2c7d232e377996f11961cb24fbc36f0dde27c6663932926c123263e188c893df040c3df96370686591a4a5c3830e71240e1f3942c91930dbcb1a9412911f1c0cc06488b825e055242fc54d07c665bcbd988d312950ce6382837d0671054e09781528f5b1c0c98246c3895e17c225fc6f5066221d440388c9128212fc36187668e93655c9a2866c8e8f09acbad4731890612047b546e39c1e0cae19592a51ce91b7e29784c68d6314b4263467b8c56) (q (ReplayFast.packedGroup 6 0x2d7237dcb7d16a6158e3a2849982da35520abc3d906421c6411b8881105e23e444385cb0d820e3a066c069051a0c3c1f387d507660e841dc83bb097e07ac0b7840f04020c840fd871f014a055c342868b0d061a2405484990da21ba436687a90ad6158c03180cd168e2cdc5a1939107b21c6411b80e30cc660ac2f386fb2cb22d1427583690f7a04ac5c940cd819a1a0c3458685048e60aa066c367014a1c7c345868900c615ac37486d101521a1433983210bce1bec071806d2cb213ac095940b17d22ec45c68719046e27c4a15883511f2331c48c8bdb0e1a2f9a031c06301991bee34e80a90e0614dc23c93908ac71ba4341868b0d0a19cc5c18b3917862e8c5df8745046e4e4438c86633056179c265942b0ac623e45e089190c1a2ef2265c37506e22f049748b9089330a341d983a107720eec25f81eb02de055c0548499048e132a2b1c3db186e1cba265c7d5061e1aeccc986dd0d061a2c20781eb07ce07ec1d0871f014a0a2c9718d7b004200740718361028a59642734499874207ac0ab86890d16080438f80a50f4615ac24c84af319502a60549390893307ac1008157051a0ecc1d083b9077612fc0b78537048e4e44054847888b735ec1b042478cc64e420abc069051a0c3c1f387d507660e841dc83bb097e07ac0b781fb30fe1e9c29f86dd0d9a1d043aa8247168e2ce459986f70d6e19243318d5b08e2158c59f84c702ae2cf2123c3e70faa1e9c3aa87410d9a1b74c3f853f00d20a3418783b307420ee41dd84bf03d605bc1238b8317861adc324865d0cc6356c5de84710de6158c5dc8157098e2eda0abd7c902ad091e18787d507ce0ecc1dc828d07420eec25f81eb02de61fc3d386dd0d9a1d5459d82470a7e2e8c35b86631ab611c42b18ba92cc203e408384cf174d091e1f387d50f4e1d543a0987f051a0c3c1d983a107720eec25f81eb02de0d9c35b8663055211c42b1849901c601b412381552cbe04bc5c34247906a045e1ec95a880d30a3418783e70faa0ecc1d083b9077612fc0f5816f081e08040fd806916822e245f28bbb16760d9c37b811701f2041c5ec8bab2c3a2f8c38a81c30f521e9cb1e86850d06198c5ef982b046e179cb7741c38dba1b3426641178afe657c4374069881e08040f5830f07ce07ec1dd83b907661c7c05284cb01f2048c0e18b5117ee302459d83670afe21d440297c5180e12bc0a8812b06c213aca028c05024612bc2758069127a045c1ad9395048d070e3ea81fb07660ee42658123096e03e410084bf07760f6c0b6873b16f6327c55b8ab5025a1bec4258853110e063c0e181c507221234279874b08b51bee1b3887306621bec3788cd92eda338239dc4bf02da1f540fd83b30772132c09180f9040233bc44388730e762d84bdf836910922de239dc873097e1d141ed83e70faa0ecc07c840f04020c840968d550a7e664cb20987f0d9a1a2c2bf8c9b18fe08dc295873b193915fe1b397be8997080425f83bb076615fc433886d09963264669836702021bdc67797c1066121b625f886702da0a343ea83b307420ee41dd81eb02de05fc10081fb16f61d146778889109a2544331886d1ba2429c0c78763214921b6054819110da25024a8c7d507ce4e44b1e987f0eaa14fc2388d550ac604cc5ba49418152198c7c948498e065dcc9ba8b77043e2d62265c4bf10ce05b4146830f07ce1f541d983a107720eec0f5816f02fe08040968849099625049c8987f0f4e14fc3a08d549283429c84b90a10152198c84e8f6f214a00d46fa44cb861e1f541d983b9077612fc10081eb074205fc4338849025a05b40808c9f0e8a355429f84cb332521b63b18f94909305b428985390152198c4368dd10202064464f8849110633ba436d09918f26092433c3b3077612fc0f5820103f62d445fb8c0906ce0404433457f851a0c3c3ea83b307420ee41dd84bf03d605fc10081fb0f1a0fd425b85370afe2d445fb8c0902060d9c433d7bf10de220c98a8b3b17e515fe190816d0afe2d845bd8109100f1474850457f8206428484b90a71b26147464f87c506ce1bf44a8833110da21bc178944905d905be0bf8201061e0f9c3ea81fb07ea008c00c845f023e14e4504987f0f4e1b343a0999702de266c4ee89c115722a4c081816d27b642820b7c53f08be14e400c8023023e10740bf8b5b32d60aac5b3851916d2278c4c4895313a61bdc08183672f7e43ec85090b110ea201c0b782ed11ce2504433857f2d5a1da25b4c519267e05b44c8810321412d9e4ec899916bf05b4a1a4b5b930e4fec4da89cb137a0d9c663810726525efa504c45f08ca4faa4e1c10902062642472d29d2f7d1b6e4d589b5043e270a25fc1eb097d1b1601093d8897f0eec1dc83a1061e0f9c3ea83b3097e1b144728c9318022f34655831f06ce04b408097bf10de21d4402814d00da282436d87570eaa2cec64389f119521a14b209413048a1adc9f082a901c52cee3ea830f0d160a7c35b4a0987de1e9c6438685195227c638c93fc91cb1b141f387d503f60eec1dc83a10766080447289f10dd21b34381870107de1e9c29b81230ce6282459d8bb5192a323c646851b16af040c8754b3b87720e8459d8b5716b621bc43a88ef100a246411b8cc719012d6e1b3833126c204045e34b578faa179c9764b3b86ce0c7c38c8ca519064d8411b945a9413) (ReplayFast.packedGroup 6 0x117c232869d2f2622646104b3f967a281c8c680c1238a0bcc2368465084e47bc7ea9231246e036c79580310c8e094c91a869d184d2cf6503918d1aee123c503918d01820bcc59b939f252a22e42518f2b01b63f52503c0c1238a0bcc22f80df01c203647ea8eaf1eda2cf4018842f0b360fac7fc92cb2ade3ff21f5c031136103068e282f3084e0fac05a80c101c20174503970b1e3d281e503842705e6030407083eb016a471402e85e7089a0b4c02a88ab167e3d543508a88967f015424195c4940f0bcc06080e107d602d48e2805d2e163caa060c0c1140e026c1f580b505e6038c8e2846b08be10ac00c842900464874c938185168e12dc59f81211b7649047438e831d892d1e24480371a252cfe8e283eb243a649c0c280c10032008c25b812121e9030604d83eb016a0bcc0718429084e057cb5a81fd03e20794041921d004611ac0be84650ad6009400c801f14fe2a044eb997f0a8e03048814a07884e47ea1f5d1c5006e0bcc00c8023084e0fac8c68a0720ba5dd414780d51036205c78f885b101e5b1c12997fd27de12dc0a3800b04460cbc083812521b52cce2cd8da2940f4714179907701aa0fac8c69513051e648479543eb81364714179842701c20364763997720ba013ca8b42f3a38a281c8c6845f0032565417983eb1ff22ccca6b42f387d64874503918d0032007c213803705e6603cafc806132f2092459f8b4589062d0e01b8b418b4a368a59fd09518de4172179c3eb140e463400f93c705a6603c232846d0d4210ac00c801f084e57e49ad82f29667109c7e383eb1ff2281c8c6801f113222945998f6d00c24ef475794631ffd2cce59e921c935f11b422f82a51b4d0fae59985e7140e463402e8019135e0fac7f049af940e463422f80192b2a26ba59ec4271f8e11ac232995d19663fca59dc711099926be5998a07135e4632599ca07231a007c23292a685e71a541798c96940f117c00c8b3327a64bd45034b3396663f8259cc4bd2cdd2cde22f84271f8e3c7c0d4955c966b094cc1e4b33a43a109c8fd91c5156f0a3cc904ab5884e1122520d29727a1282638385b4940f1324920897093e30064214802302be5d2a038c04f006253dc44c88a3252a22944089299254214f4039807107be04b4119814b28a926c612c9930935f47141698fe0829b04b40a64989825e0dd49a1872c92a7120c25188b9252a56949508fe92cb23ef2072c05f01c9254694a944292830ac47f4493d9f163ddc0c48fca920714148aa48c7836e34ca438c63d07320a7cc9d828890db009414448678e1a2862425c197039636fa424c399053e59d241ec12330a2047a415c0312db1152e2a5939e8f4713cc2bc97048eaf11fcc8347559b964d7c860473b89e61bee25e970329111b76b4094888d8363348d746bda06e01748234689b2f60602341c2bf1a85198e14982610562000496c45639252168c39542778dd61d0c13b450b820e15fa0c7d33d031d13861ba81010de24cdcb7c40bd817a61c226eca410f7e28fa1a1c6eb2c6e1cb41a1933a8997461c83880611e6113068c4907300c23cca25fc6ef0e5d116e09683d5263d0f662548153118e13021b2c6eb0f7a1cb21adc36702021bdc9974247825e330a11cd7c3124908d6376872a831f0f4c1fe41178266151c3e18a0706de224c49488cf022d05c6380977282df04bcbe28835107a4c3c498811789b21af43964105af72063c4268888815302a4207805b0faa1d5c0f583ef048e11bc18781fb07720e841d9835b32f6047a054c05b0faa240c1dc83bb08c24e1c28584e100da036c0e183e70faa016c3ab87a70d0a0fbc481853f0aba07ac25f832103f60eec1dc83b308b602a45d18b3717022ecc4d889af175a2ea41b3812d07b61d146aa96612cbe05c40828835109e4c3c98f81c709ba08d411c982f253102a61f387d500b61d5c3d3868503d612fc0fd83bb07720ecc0548b8b177e2fac5a183670e8a045c34140a9897e0f641dc87d500b6240c2ae83e70eae1e9c342845b03d60c840fd83bb076608dc2b184cb168e2cfc09980a90faa07ec1dc83b316720da41b2816e8997198c26589f10d0720d4b2f4663825a0d9c4f895428ac72e1c5998b83025e53ca270c40f00b61f543ab81eb07de091c187829d01c50d961b48365168a186c59a445b8e321c6c5ee416fa5da2d12054c82b110a101202dcb3b061e1f5414683b307420ee41dd84bf03d605bc054840f00b6038c123c7d507ce1c7c05280630d125d3a054c2a901521ada02dc28d061e1f541d983a107720eec25f81eb02de016cb8f82470d7506463a28c2880d342846e88f8e80b7036c0668069061e12fc0f5820103f6016a0abc16d0a3633bcbbf88891ba221340c8405b87ce1f541d983a10776103c0ab805a82ff063c6e8819080b70ee41d0817f081e0eec1f387d50766016c331869d0a721e9c973812303875e246e88c7a80b71c7c05286b70d061a24b2c93ff08b6138436e87a32e2e139c9ce805b0385138638f87a909c21b9a0abc5e700da1c7c36886e90d9a1ea43d3853f0ce61a1434496590ad64fcc275812b02ae1b0437d856306ea502a2b1cb4d0ac62d9237dcca30ac62fe2360c0a525d21864b58415782ae0d9c43841578df61cec1ec8157046e0da41b2875502da12640e286c132ea214a3aacb5525d22d2239dcb4b0ac6)))) (q (q (ReplayFast.packedGroup 6 0x10ec2d9846d085600942148bb3a62e0a222d7c5af087627cc53a8bad8c3a29a2358c7090d6118562d7843b01822eb430a8b610c3a2daa5d8cad70f6a2b525d6c5af087603045c38a050c3227d25d4c7bf0f722b643308ad2974f030454b87bf0f6a4bdc56b4ba3818229e453b87b10f7a29ec97b8a6e8c2b11b422f861b0c2a199a49fc0e3174516be21d85af11da0a7c236845f0cda1844cc248ed88da00941d283bb051116be2d78a050cc2196c4f389ff076e08844f545af887603045068a050d3a16bc50587b10f7a283c4fe83e70f4e1eac97b87410eb214fc2ab89cf13da27ec09981f9093226aa2d7c43b140a28341aa864908da117c300860d140219bc4ff858d0de616bc476893f07060ee41d089ab13da1d143b4851d2c3a27e25c8c1f713012df63de8a6e952f1efc3e08ab2933f268c3df899488770d548df437f88da009414f828486ab179c1aa8b7d133e10ec330865b06fe10ac2138ac9158228a49ad821d14150dfe5be843b014a0d542f389af152e17bc1bf8b8d8e3e1dca526c6850bb90dfe05280c1171a1ee45518a4d14020dfcbb286b886ff0dfcc374b8d8856109c566935b141d2a8e215842714e64d6c4f94a978cb6029455e8a4d8e421dca21dc99f16fa0d542f380c10856109c5268249152e17742f086870d0a2a8c5c8844d087617bc56187b1158910ee06080250032007c56a8ad70f6a1ecc53b8ab3040210ea551c46d004a109c2f3842b06aa2df44cf8a4d152e1774343865d05092a5e2138ac90bde2af49bf8a86949b267c5be83550bce03045268ac916da2b2c3de8aaf040225e2526c42b084e1774215842726b61a145058a0d0f62283a4cfc5e70856109c4cf85e106964d024cfc5e726622df41aa8a4d133e198498e8a21043628024cfc5e706aa0304565899f159a1ed49768a72933f0d545658b7d0bce11b422f899f14e605c433780a912f1267e9988a4d0dee0304214842706c61f0455792e12fe2267c54b936110ea20141238aa31707155c2734b7d8182179c5be83550856109c563935b0bc20d441a58b552d222e3453a877316b60f66100897e86ab0f645d48bad174e179c1ec8ba9175a2ddc2e089af157e2b3c53a837f17060304236846515a21ec46be827115a60d5411d999a96fb11b423296c316f92dde5bb8ace975b179c5aa838314e92ea61ec85e708da117ccb18ba8975717ac5024ba987b22e345d3c5e9159d2e361fa80c1171a179c5b08b8315812e361fa85e701821c945b08abf1707199464b4b818e3e2d363a693f88e4f29dc2f48a7087b326bc2f3872704e60f645a68b71010a25dc2f4898096e32e045424b4da5d21c9e1ec85e7084e2e0a1ecc5e7171a2e145a6865d0b822e342f38b8516ea196c21585bb1afa1ba4387870d07b217b410d8a5087b3179c0608427141a282c5c389eb13f21ec43de8727141e27f45b883e70f52155c226808313f601b44c5810707b12e962f68a8a9727145c4e04b8f884e02142264b8d971a33cc32d865d0bce26bc060846d004a109c1398b8f22ba2e9421382490b8211b422f801908ca1a6c15592db1f4e2e4c0574ba58d160a125d1c98313021efc4b64b8f935e2e3467980c10bce196c32e846d004a0a1415582d50d1661bc1bf8b8f22be58548154b8f98c2179c1398019171e56cc5c9c08517232a2c54687b1151d2e3e1478fa92c2a3d6a5c6c5e7135e1ae22e2c4271c0617147154b8b89ba28c25c4c42722d617148ae4b8796de28325a6cb4d12c52e162158b4a97072e0c2248a849707109c2f5844913e92e062f48a8a96fb109c21585dd1c06388c71585c5158d2dee5678ac716ef17b45024b5588da117c9a787390e02199a369c3470da61ce24d7cb55018211b423289af1c462ddc71586a12d852dde2138e030e3e1c7439085c515922b343dc841114e526be5aa846d004a26bc6c68b7696db2db45654b7985fe35ba5bbc2a508da117c4d780a50ee619bc21585bb0e1e109c2248b7096eb28a451085ed13cd2546b68895111712dc650b89f5043629125b7c9f30f7e282a5b6cac90f7e29ca5b5ca6915161efc5464b5581821aac5aa89afa86e26ba5aac46d08be0a94336871d0e3e2d545b4cad3159e1ee453a4b55874a2d525b3ca0516cb087c5274b6195a22b3c3df8a7496b72d6c5584b5d930607dc55c4b5b95a21ef45674b5995a61ee45674b5588da009414d828896a72b4c3da8ad096a30154158862b2e912d362f68980890f13e42434b4b8e0216ea1d8c3b105112d261728a890c2e2812436c46d10d92cfe1428b3d855658b259bc45f003202bc1dc80ac940f25a44bb821f12c523a6c36891e85e7117c00c813881830bcc06080d1084e4714474905d140e463483580db31123b1a060d1c501820bcc21388e91eda03547578031140e3f547e397f3231923a6503918d05e6109c47485e7166e036c226827304aa27d259bc8e9018247140ad8fd491d3030459b8fe0849f093c12d8031108a10b421780550906253c9ef95ed2c5a22e445e8719123e0abc94a88a5101e23a447c949128e52cde59f8a07231a03048e2803d167a5f7c59b4b3d940e46341798b3f238a58c401e80db167a5f7c7a94b3d85e6036c5a58b4916792d2e503918d084e3d3c226825304e627d259ed1c5007a0bcc06d8b3f167a281c8c697df1ea92d268e2803d08da) (q (ReplayFast.packedGroup 6 0x2f6e2688a8c97b3294c1058bcd1586087c5064bcf8e06131a5e6c42b17992ed6267820b08562ee45da8bcd8e0216f25dcc46d004a36925dac9b7158628ac1108a52936f133c105846d004a1bfc3c5875307860a22267c0cd041603044dc8bb51772272426787c10f76272c4e686ff0e9a1e2a267c4cf136a2ee4aa789c8899f27045dc89c9176a03344dc820b003210a4011832f06c62f344c3811f179e272c37f84cf0f1659444de8753139a1bf49b089b7327e21ba5e7c32f177227245da80cd1372082c060842b08521d743da89cd0792470498b87630e06430408389bc979b2ee44e492e1301a1c044e3861b0db52ee65da80cd1372082c06087bf0f861ee44e589c1139a594493f87090e1626a44de89b513ee261c4e081fd12bd2ed606689b9018210ac2148b37177227243dc89cd138e1c7c5da4bb9819a26e459b842b08521c744e38bb5814a1dd259bc0c108d6117c00c84290046272c29d87bf1392223caa78703143b047c26643d98e1213321aac46b0e06665a0abcd9b0ee90336066846d004a055c1ec8bc706a90f660fa897e86ab0f6400c8023023e0d521ecc1fb12fd0d56236802506aa02bc235802307b205f40f5897e82af0334235802307660ee41d083bb149e271c0c08a6115a21bdc4d683d9166e07ac0fd820113be2684558836702ad0f664e3846b08be18541ec8538935b030400c8023023e049c0ff888f16b5033606689ad0c32186c5dc8bb5053a28725dcc019003e02340fd808e976b287410589ad060a0e842368025019a183430d83b305161adc5da82d501c6258a5dac20b0d6e0b540718bb512ed287610580cd135a1864057841105fa285a4d6c20b014a2ee405782df08220bf44d6820112c926b620480af0416030421580190852008c5148a1d135a1edc3de8a2d14561c7cb13874d076e1dd4c0a878b0c2a1c240934bcb88da601a057c45f003202ba5dcc3050416470406083b307720e841dd86b7177208040f781ff1302257c4c1896b12d2256c4b0876306d205b49d84bb987420eec236802517922ea6345828a935f156c99042fdb15e620a066c0cd135e0c14236802505fa0a12526c42b084e29324d7c20b0d760336066897e8d672834561821f14a510ee51383e5957e193456843a5ad222afa066c20b018211ac22f80190046109c20881f503d607ec100817d074a0ecc1dd811f0a72033430a80db0d76113454440cd88d6271c4e089cb019a1ecc4e643a58416030421d83e5138e2704359846d004a0a14144868b074a27343d989ca87cb117c00c80b3004611ac0be83e50c2b1d54cc8443b803211b40128023178e047a1f2c45f08d611b4012853906ab0e9414442df88da0094c68420b81820d5416f820b07ca46d47108e230ee611ac22f8019004607d40f582012ab214e40be8fb12392448c2be818b13810f96105843b0492006400f842706ff57e4c07420b85be26bc2148615014a1a745dc820b06fe0f9416d829f17960d745e6998484172ee45d482df018210ac2148bcb074266142d9931704162f225e6c39b26b12f2e2368025053e0a225e4cbc917962aec3d88ab897971edc3de8ad897932b5456b87b31565082e00f84650402082a5e3c39f05112d7e4ee89c114b62d7c4cd4bc585b60a125e1c42708952ee630a82df0876198432d83b715052ea630a80a50e3a1dcc5d44bb5843e25a25d4c61505be05c45d4461588da117c30a829f0cd9185630a8bb4815f02cc0fa80ae976b0b7c1db843b144e28c610d8a4e8c2b0eec16f42e98e12133a16fc29f1772185421d8355135e030450a82df146229d405282e91c461dcccc28a79170a29dc3d88bb514f50ba650a8a7508da009414482e91783087453842e9885610a4306865b0b6629dc53c931705d12efe036844a977710ac213868724ed2a0e541821b043a292a5dcc9af22c1237653488dd0c262d8230ac9af0c2a45825accbb911bb183c3068b6a8c2b237421d82e50b5e03045ac8b530c2a2ec430c8bba977b2ef456c87bb15712ef63e087b515752eee54687b5151d2d6646e85af07ea0304236845f16b2199c5dccb610c262a225dbc21f2a9e294a5acc5af11ba10ec34e8b590c1a2ea614f998496b3030417183f50856109c5c5927907de5edc5b687410eb214fc1198b4b16b22a5c3df8ba70aae260453189e1154e07dc099849913912d6656a898314ca2ae40fb81ed03fa272c4f1934d13492d2e3e087c315a92376060843b05c616bc1fa89af16b223745c58bb516c128d654b8ad50f862ae246ecb59018210ec17282e30b5e4cc45a588dd0f8228d25a5c46d08be10ac5a58666946b4cc44d792e1146a2ed45174a35a6625fc41aa89af0032008c09290c5146a2a4c083899a946b2ea451a8bb58d161ae25d4c1070212256c0fb898696b30d54060843b05ca16bc00c802316a618545d8933111ba1ed452a97f125c2049454f9357134d23765158a530cba087c56146158f722ea451645af9c2650dc3b9443b8c2a10ec38e92ab068e1dca21dc5af0c2a0dfc1aa80c1085210ec98683f12c4e14fc567836f0f862ac493f855713be2a9409993470d622a6221dc0c10c920d5421d85af16b22ed4215837f084e1a7493b88dd1416187454548dd86de1ee45628acd0dda163446e4bb588da117c3358ba9159d2d662d786150182196c5ac86150cca) (ReplayFast.packedGroup 6 0x1e9c011818508d606040608bb524fe27840b68db117020fb4385853485eb0ba43d382f5127e0f64193870b17010bd617480c10f7e1e9c09c80cd084e2d845268b6d05ea17a4561937f16d50bd6174827102ae299409c80c1146a008c0c2846b0302448c0b689e303da260a174c7a7004609c40c2846b02ae060409c80cd04160304215842714ee295c38a832105d22d8453c91c1149a1bac3af87630f7a2db453782f513aa2e8c1f999a10ab619cc3458a6d0f522e2c36682370b6a29c4393858d1232469c8e888f109aa23aa174c0cd14ee1e9c09c8be917021c1c3858a7105d217bc2f48aa2927f1e9c13881850032008c5f381270e12383c5c047a7804609c40c2846b02ae060409c80cd01821e9c53b8a7514f61ec453c893f16962dbc5f7861496df03343d38b4b148629dc0608a7b0f6229e426e8271030a0064011852d024e2dba5a5c0c1019a1e9c53b8a7b0f622f9c53c493f84e20614105845f003202cc99a80ac8f4f030409c8bb10f4e1ee456980a5127e10ac214877529761c847118ac50bd22b3249fcbe717de0f623d3c0c11762033426e827102ae2b3c05283ed17c614d62148d8917b90fb6138818508560064214802317ce14b43ba8a51024e2a6c0848d9c82af09c40c280cd0416030400c802307da137429a8bb10ea60eac9c5812707b22a6c5288acf0212055c5ef4535818203341f684dd04e206141058019004629dc53a8a7b0f6229e43a983ab2716290c0938b6f26960ebc5388221142913765d6943087db0334060842b08524c5c99083ed09ba28d453b8b7d14f11376138818508d6117c00c802307561c240938535075e02ccc0a861487db10a421593170eb209c40c2820b08be00640118bf907da0eac9c58787075e049c059861487db11b4012875907da1e9c9638139019a082c06086bb16c104e61388185019a0304236845f004a007c5f28b61027229dc53c87b10f7a29ec5378bf909ba0fb43ac9321135e1e9c1f782851ade508414e893f270e27c430a44dd84e20614066813901822f9453c8a770f7a29bc3d88a7b17f2082c5b091c10ec61d7c236802505ea27545d48ba285eb295c0b68391111221340bf413984e2061422f8019027209c40c280c117ca28d45d8871f169603345b080a5085610a400f82f517ee0fb43ac9317135e1e9c1f783cf052e0d5ca1084dd051a24fc5fe8b8705c6457c8158f97006a394a5fec01f004650ec132929302892fde17a8be504e2061406683c885eb09c40c280c117ca28d45d88bf9019a2d841058bf7066e0f2c17a8bb117ee0cdccb54bfb88da00945d44337885610a419b931697f311ac0118181135e05f25d8cbb10f7e1ee456c4bf7830a11ac22f84290c2a2cee59d853a97cb179c5f28be705d12d360fe896c85d309c40c280cd0182006401182e9024e1c245f7852d169a1f0c5d68ab117eb1c7c3a680a527f12d3653787b71c1e384c5a68a7a97df09c40c280190046049c378c7090852131a174c271019a10a41ec8a4306d21bc45b78dcf124e4c8c63182e914d52dbe06080cd04e22fa45b78a7b0f6e29bc2968a6b021242fa5f4c0a514e92dbe38f8b6e87b3030421487b907b22fa4138818508be00645f78271030a11ac011966697e7061422f801917df04e430a4be984e211ac22f81850a6a10ac21480230f0e055c5f4871f24fe4c5c3ba817d014a36c45f5c9df02da29825f4ca9f021229520abc42b0852055a5f2c271030a0334060842b003210a40118a77176a2f942968a9b17ce2944093810902af36740ab4be787562f8e236802517c52f962148d89159e030413880cd14ee2ed4236802517be1d4c5ee8be3877e0a225eeca9b030a00640118a51024e04245ee4bdf9536082c0608271019a29dc5da81850032008c3c5934b0e162b04528812702122f741d7822114512f760c2846b08be0064011818114c6185484c80ad02da07b44f04bb5830a11ac22f801900462eb4559871f0e9a2ed405293f90e121c2c29a81271536294428c810921812f6e2159826936f11b401289b697732ac45dac7c3159d2eb65d68abb0f722aca5d6c7c30f762b5a5c1c42b08521dd41a392aa96df10ac21487748d672f6c3594a49843e292254bca8511bb109c267c619089109c613881ad099d09c6267827108da033446e83b114f12376066820b018223742dc8a7118ca1d8c8e048dd8416033446e8bcd14e22dbc4f9821f043a2a5a5b7c61b14e92376060875d019a2d845d680cd0182082c3ae91c116de2d7446e8a7096bb193410f8a97942a0ef452149b7877a3692138c4cf136e2d741de83ad04e203043df8b91152d09c61058bcd04e20e1e55f8a4f043e28142688a88860710a42138b8284e3082c5e680c123821d8c138830318ca1864522821f13e90c0e4ff83030c322a12181c20b0032007c99a91c925c209640448f0884e311b418183870c3609c4c378d7a96bb082c236802516ba2ed41c38bb90c3661bc1424bb9979a289c55f864d23812ed61058bcd23822ed45dc864d150627fa5dac20b179a279caa78a8296bb03043df875d019a11b40128b61176a2ec24dbc46d136e133c1d8c3c3004a0ec24dbc9b716ba133a5dacbb50509294e215821b043a294c5618bd98e1e16f25dac46d004a0fbc3ac828885eb0bd457e4b5d81822d2c5ae49b7899e26dc5da83bd17b2))) (q (ReplayFast.packedGroup 6 0x64011898103d607d44f08539023e331c10541e9821203043c681e917920bec3d88a77070f08044c042fb8f1a03040f4810914f20bec5e443378852247217dc201130507a6aa780c105f60cdc0f4976f070d0cde56887b315610bee1fd8a9703d21cfc0f492ed0c3627d4aa782f5843e29120f4c10914ea23745344109818204243c687b517622d4c46e8a8c82130fd4060810915b207a45b08ad505ea2b0c17d85e70bd229345b642fb82122b6406081e907ea2b541b782f515861bb417d986507a50bee0848ad9018207a451a83f515aa0dbc17a8ac316d60c0c55486ed0e2a4bdcacf89e314ca0f54190813310f203045b0842b084e08bc19b85e5170e2db430e82370d720bec5c543d396c219cc345868517162db411b891885eb07a406083f505ea2daa19bcb61046608c45b68bbb17150bd60f480c107ea2d84213937e83d304240f483fb15a10ba63098ab483d304240f48ad0848f00642148023111e1c0cb0e833706fa28720f4c109158607a430d8bb7141907a608493310d65042606087c1021207a412382f5177a0ba41f786cd26ea0f4a17ac247021207a429a82f507e223745dd8a8f06060fbc36687410eb260349ba89f514fa2a144cb8a7f14b22a1c1b582330dea04bc38d84a906420f4494f43f185ea0fc455f42f581820fd42158429084e33cc38085fb301a0fec5a98a99140a26845638303262e1bd41b5871904662a94530812f06420f4498f886f26c2293c5ac9330848f04240f480c105ea156c29a860d048e2d4c46e8a8e848f11b42328427060626bc97b82470e82190437b85fb07f61a52320c465156a237430386408def19cc54489f514fa2a1453f8a590d0a1bd425483212eae2a1a306c4d1151e091c36693751511156e06087c10c190f4e2ad83d285eb04240f480c10f820bd4306c2e925d218341e9c3d307f62ab2306c0c105d2156e30c8a8087a727f49988a4885eb042417a83d28a6b10a43818337166e131a1fdc60d17090f4e0f480c1085610a45a98a3d13be0c0c1e98aa50e360fc455f8cf30e022814c06931706d608c417189a114c20c8422d931887e32a242688a052a9e2d9217ac10903d2237417a89ba866f10a42978bce85eb04240f488dd03ee25ba179c42b084e2a1c9a889f484e3215443241e981821efc4e48b911469071e0e386850d162db411b8b8a838f08bc0608b610856109c2f28b6d046e08cc5c58b8707e25edc17d853f05b602d40e38d4d071d042606087bf07ea00640118185021203e417a8b61146a2ec40f4811f2a8e048419b8a6307a209c44f083f30ab659041794271885205b40828513098d07a606082f5146a2ec41fa8b6101f21efc21381e913c214d41ea811b027629441388aa7063e0d8cbdf8a630e3604cc43793230eb24c8498f884f11220fbc29f81c707f60ab45c5453581f2061400c8023024e2a6c19b851d14c60f440b6810485eb061400c802305ea223caa7812685eb061400c802331a90bce5b682f30e32030451a8bb107ea2d8407c87bf085610a428984c5262e298c19083d104e2046c4d1836d020a05b44f08ba72ed61a2c5538b8b025e08dc4178887262909c607c81850032008c528811f06c65efc437888319de09c2179c71901822ec451a83f516c21efc21484c725ce1c441ab83ef14a22a9c5c5831f06c65efc1e9823710de4c7c09989e1048f0fccbf4410981820fd42138109048e0bd4179844916d50bd606087bf09920bd437b8a5085eb030451a8bb107ea2d843df842b0852109c18f83632f7e21bc17a899f02762a9c266871b0d9a1c341f78ac117160f4c10f8b8726a22db429a8237263d0bd606087bf146a2ec421484cd06ae2a9c097835a85e7061406087bf08d6117c29d8a9b0a3a0bcc7bd842721a203041fa8b61019a0bd487c86ab21622adc86f42f592720332123c1092a9e1c9c12382f507db184c30c861f070b2d9c55f42f5aa9e061417a84c907ea2a2430d860d07da0e147bd42478212553c0c282f509922ad412347278212553c0c282f50992109c3938449048f03043e08a81148a29f454792e106c65efc181899710ea29fc40282468e4f0424aa7818505ea1324393851d1532186453e4727830a0bd41fa80cd084e43441e7828d3242437a084c1092a9e061406083f508be109c51a8bb117f21bdc5b5844b2aba070a37bc18508d6117c2148b3a8213061406087bf07ea0334235845f085610a421381090a2614e429d82f516c22ec4528831f06c61bdc080899f02762a9c266871b0d9a1c341f78ac117160f4c10f8b8726a22db411b8535263e220449b88f90b5616943b489190e8a19ccace8a628a6b04cc138c1e913c1042606082710992042409c43ed8a3a0fb2084c15711ba603438092e907da042452243ed952a291c10f89f884e31efc52881090417132454d41579386291c080899882732a640848a4e819b04e41058271030a0fb417a8157019a0f241cc8bf28417082c09c871d1705082e09c86ff07da055c1388185019a082c236845f08ca1e2ca018753078a0a7430a43ed82ae04e413881850032008c093888f023d0f661a3992285eb11ac22f84290a761c0c26642e995a21f045584157aa9e04e613880cd0416030409c815705ea0ba45b08ad523820f645ed8ac10c9a28a499a898087b306141e442e985d209c40ab82f514c6) (q (ReplayFast.packedGroup 6 0x226044897f0a6a006400f852b011a17ec30c8980820345842d59188811325fc29a8019003e14ac046810104be07bc4c187af00da0dfc37580890e7e086c8b09189156a183c2d58abc84bf109c301844884370dcc11985ed04de097a044c97f0a6a006400f852b011a04040f7808912c507be21386a90891022610d82770e4a04041fa87ef09f614d44bf82e312ce2eec29580250046006400f897513060224bc3897312f21c54046846b08be10a4ba98977140e24744b8853303dd086e392896d0bf6179c4c1810112fe086c403896683df145c254923d2376398c0f7985884ef14d400c801f0a560404046897f084e1fa422485e70e7e25b4080898306e625fc3d786eb0e5624c499987d32c86261210dc7af1302260c375853512c60dcc395892526ee25fc0128019003e008c3ea87e9130a25d417d89610ebe4dac4b5827d12ca1bac1b9872b124e238410d827712d20ed44af48078f5e009400c801f00460b8c4b687d50fd21f944c2897513020f841b986eb0e5a24949bb82fb2f661d7c4b047bd84fa155c4f647a79712459a3b4ca0b0bd227fa3afc53f0a8a13bc4b9474588521c44263473f8a6a258a393c0372b011bde93c828a8deb15244b046b388da006400f84650046109c12193790d2119362158bd88c8310ac21483271b8d189e38e871f0fd918365678aa51342293c3068a988c172b3c56385e9157d178632291b68a6b14d44bf423d847a182c2f0456f88d610a4232842709ce13ac0a1856e8c1b041c4c444ef8852109c0a184ee86eb0dd439645358a6a17ee213844912dd169e5b88a868aff1c3c2dd455b8cf259722abc745250514d630e896e846b2b5411a8ac2821304240348a7883d301a40f48ad8810f021cca6437f86fe25fc23680251b190dfe00c801f084e260c034897f0d5e0dfa295c427089625ba27dc42b084e08c4119896724f225e227bc42b0dd21bcc37585bd158112fe2a38aaa89330f441fe43f1950a087450b43ef8c7a21221f3c1ad1bcd0f4e1548d6c873f1bf46314387854a5e421c1c36726c10d563d79742866f00dc21742fb8f666602123c375097d08be17c98ac845712cc6af420ba5525042034c75d00d107fe22a84f683f3636475c41f380625baa0f7c62b0b4d079e8468626838f11ccc8b417f88e664520b6c5950455055624584fa82731084ada410180d2260a057ca8313fe27ac11089e680d30424034810114ea02bc998861914d102be084810100d202bc5378a7502da290c0aa813882db0e245348619268104e65218a750032008c4ca813914d6049428b810721d504e61fd813914e105560848069020202bc53a83fb14e211ac22f853302731c0c9ba821f13e502be0848069038e01a40848101048e29ac235845f137214ec28e8b4d137229ac00c8023132a04845ab4069820211ac22f8383015e091c0fc82010a7604e4c968068827307a44c24069881207e4011824703fe08040f783830e3a007c181814506c208bc09c896b2a9e01a209cc46d004a0e84b4a959e80d3008c00c812108d605f403489d3132226d4523816d0206201a034c32100460064090845f015a11ac0be815502ae01a428e899913b22a441b3812d0afe0f6c09c406980d205b44b04155864226f44d48987137e0f6c1b3812d0a1604e638d929c815f10240808383325a02bc09c8101074210440f4846d004a0a2c14f873f15fa2a3a09cc10107f607a4236802505120e7c17d8a2d14aa088456240af88da11ac22f802502720a241d1853908da00945e3846d08be19b405781e915a6040401183cd135a4c845e68355302a289c4e38abf27b619348a64139820211ac22f83a107720ecc29c89ad06aa04e40aa81e7004611ac0c08ab1149e29840bf89c683cf1c7400c801f03ce07acb46861f011104e61c180cd12962d5438089c702722afc9ed90f70b4243e20bfca99267e277a0aac42708962a22080c0c102021ef40f4810903e62d8453d8a6f02fe1d64990959f135e0fbc29f85570d0a27545c58a6d16da0f7c0998237041605545a6899482ab1c541ba8155106a4c3cb04931e8417109c036844b16d505fe06081010f7a04240f98a6f02fe07b44b6417f821207cc06081010f7a29bc0bf81c783ee25b20bfc02308d6060c08489d514ae1d144dc839102da221c4448873109a05fc289851d14d6071c4ca8337148613241b480f92f7d071e1ed832103d2042453d80c116c204b40e3852a83e7030408087bd03d2009400c801f004607cc0c2820b17922d6c4ba83e703d607ec4ee899b05f6296c190874507b633bc5af88870a7e14acc3f96410d162abc11b8a36841703043de81f303de08040ff897f12c226144ad820b05f625aa105c12d07ce25fc190874507b60e4424c88870a7e14acc3f96410d1625e411b896683e707cc0fc820112bd07ce0128019003e008c4e081f512e90416308865d0b710406084846d004a29dc08083b3178d04060848a7714a20e1c1058105134615fc08089c903ea2602082c0c116b62acc0848a7703d22b5c235845f0032008c0fd81e703e627840be89c90a7202b428d82fb14c60f6c0b6806901f2041217dc46d004a0bea105c0c1021229dc0f48ad7070e2d6c236802510de220c10589a303ce07cc4f089c919de298c17dc75907420fbc142420b828e21d4402810914ee29441c3846b08be) (ReplayFast.packedGroup 6 0x11b42158025084e19540418085075e0eec1e1875f24fe0d3c3c587070dee18821a7c71f085610a43ba834f2f46589a123c0a90112109c1238085089519565e180a886a30224213826f8106112a123c01f08da10ac0128429048e16cc3328bb2848f1c7c3a6852b015e19841c2401f811211b4012801f0f924c3414281df8cc24cd200fc0230e3e1d3429580a90112109c226808300322e3c369801f0dea0494137875d074a02bc1468b8d29ca091c2d592cb03be2a544ce8a4b1132170408388a521aa14f48064247815e0a340118019024a0224a72922d220a422c0ab98db0db6029c7fa41df807a16ac32a8a95158227fc4ce8abd0c56163c1238233169d007e00c801f0046109c1a880a506564de45bd81df1ca11b4e37f87c70da62e023cbc9fd13f6151c4e743a38cb6198405743a187420e8a277c70709dd0d7e215842906a60d7c3b74795939a27243dc89b88f270ac439fc0370c751cbe37689888e531d7c3f980c08e4b2b1452a821f141d12fe3928abb097e2792392c72513ba15144ed47258a92153455041e9882a07a236fc2b126b9138651f898f145e13844d943a3874602ca30dca0b1b2e27aa2f6cad9155215344f1421b843628f22c6c46b08ca15bc2b44581958629c4560899d06de0d0a2adc08904020422295c42b08522152277c77f0b790fc693c828486ff0be414243658dd60dbc31c872a831f1bac1b7818f0e550d5e1d99994867f11b4012930d05090bee0fb808884df1c1c5c0422f8e461dba110c0a5045d02a654480a5015209bc08b8221045f1f3439f8108844309bc0548a89022e29a45408a8b0f860dbc06087c9151a0d944989333044258fc4eb422184de02a4544811702de0794044416f951629a454087c301821f2454686eb0112009400c8429003e008c213899706ea24bc473816f14fa145c4f7858132fe14fc0f084e713ae151c53f416f95022a2c53487c301821f2454686eb132e0dd4498933306de022421584292c7235241ff89d714660f449d38a59045e4c5c13e870d06ad045e5348a81151e1eec060822115161fbc1b78117132e05bc17d411795022a3c0448427067e29f409d8a7f022e07944eb433f87ae23220b7c709151e2a04214856f099a29fc07c854502dd0bee4cb8a8b151e2a0453e97cb0ade249453f930f0a8a622a110c7bb01821f645468221129a4ccc4a388e10e864a1453e964506d60db44fa89970c365e0a110d44d05f614fc2a289d709de29fa054c33f06fe2a2404480a501522e0450b87070e162a141108a4486ff0cfc1378a81151e2a243f080c10f6e1f74545433f951a01a419f87d515110cfe54680690f5e09bc0448a8f067e27d42b78a7f07e22a1c2958a8b174a1bac394892526ee0dfc0f589d687e315bc546806907e214ae3f28a8887e32a3c5408a7f0a8a2a343a180690f5e2a2c3f5837317760d94519892507c21e5a19fca8d151e01a41378a8104922a243f282f3023715bc54586eb00d21ebc53f854507e2252449488cf06ca1ca4b7c8375067e2dc452289972daa5e7408d8a7c87e31d0c03487af0112156c1bf87931466275c339822e84df09bc544437f87c61534bd9435787e227d2137c26f13ea0bcc2958a8b06ae1ebc3f487df0fa629a45468a8f06de1d0c17ac4fb0ab60bd4519435784de27d42958a8b05e61c6405280c100d22a341bf8277150a2dc453486ed06de1ee4547927f261a2e044eb8a330e160d5c1ea8237148a29fc18f813310f114ae3f192e889f701a43d786eb3306252217ac3d70e8601a43d780890852109ca2687950a7e19cc273822f14fe15344eb426f811209bc54582f509f614ac54687df018216341008a688b1b1ee41718a8f261a28ca295c26f15162a142f786ed0e2a0924214842700d21ebc3f487d32f9e29a4547892505c61d0c4779377146651345dd853f0c4a2a1c273858d264e29fc26a8e71101113ee1bf8a8d00d21bac3d787e90fa629a454782e305ca1d0c1eb8a33142e2eec32e8a870c9a17b452297cd2b362494c2c93770c561e5217ac26f15160dcc17a837f151a01a437587af0fd21f4c5348a8f07ae332a1fdc4290e1a1b7a1bfc7070a550bd61378a8b150a17bc37683730e5e24c499982f5151a01a43d787e90fa629a454783d707f90bd61378a8b150a02943ef80c104ee29a43dc8a8f17021c2c17a427784020222137c7e307f6553c17a8a84811325fc1bf826f011225ba137c72504ed02264bf84270892112c036861d0bce09bc4c08971109e258c377808909f60b8c42e4089811225fc0528b810e164c3421384490c3a4dfc5178a39043e27a2427c26f109e51c406048658cb6183c2da43478dfe2e041a39784847b10ac213823c90ab0c9c38586e6909f022413b87df12fd21362a28aa490930f5c1e88a66900f28a45168a1913a2286c1b788ca8a5710ac295475f977229d21d8c46d076109be137896c8bd31bb42f4872a84ef09dc052897e84ef00940118019003e25d43af880701820224235842b085211943b78b81278a261413b8e6e900f09bc4b680890f7625fc5fa89848ebf09bc4b680890ef61bfc06087c313011cfe37f8b808e4b0224358c4290d611bd63848b808bf7294410f8ac08a6b10ac21386b30bb914ae32d85bc86ff23744b742778ebe1bd2137c8ed0111086e5698679158d023656085ed1579)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9dc3f78583120216049e685ab243109de00f805b021211ac22f87d3035a14e20fac35d03ea183c05441f586ba10a40fa870d099a0b6c07c8277003e2b4402d81090f5e109c05487f5159e0d44181844b0dd62684552806d13110b6e1ae801f00b604243f682778c2602a20fac01f00b60424313835d085610a405486170c2617f43fa87ed06a20c0c0fa870f0c824c5c3a08277159e1934324835d003e02a430b85e700b604243d782db06ca27ca16dc6eb0c9a192400f835d0bce016c08487af0c725f3213bccd5003e016c08487af14f22a744d28a0d15aa2aa45658a6506de1bbc1ba812f04660c84b5741f5803e016c084835d0152184c3fa87ed06a20c0c13b842b08524c5c37487af084e07d42254277803e0d74054805b0212184c3fa808903ee0f22060c46d08560d5a02dc01f04ee02a402d846b08be006401180c105be14e426481fb86a2047a060c46b08be0ed429c874480b70224100805a80d326f40ab8987020e26d202dc069003e016c5ad8415018107d6036860c83d32a7456a89e3134a272c09682da80d307a400f87d100d22a74044855b03f607d49ce833f06bd016e1ae81e9011211ac3ea805b00d2007c236845f01521874307866f069d0e0e2dc80ae86e30dc454e89cb0a322ae21b8d3db172626f21afc9a513962ae40818c5886bb2ad40544359998243c21a7ca0d14a628aa0f4c01f03d10d1e22f801907410cfe00c8023277d0cc621584270c164d6c1d24309885628220efc42b0c2616d20a9c3290ea6091a00fc3b1003d023604685ef0bd62b220a6c7070661007e0548089084e65040a680a9003210a4011815332e21c241a8801f0e3a133408f852b0eda553a00fc08902a60534cb8865501aa02a438484b7003e109c18481df01821db49fc8e371a8e39145a38d7483bf077c26e430988520cb426641dfb2e20d4438480190852008c26683b7023d054e0548089084e09bc0a6801f02a602a4044846b08ca008c213844b13e21bc42b780d50ad25c5c54989c11336070c081817d21ba433c8a8900a82a71dec0a987e1029a02a404481ef03be020c10394e5045e0294235842b08521194011833106be1dbc1ac93c503ba06041d583af015d077e0448427089a1abcc124153829a007c05481df067e1dfc0a941df811211ac0118e87030205f43a981eb048e1ca20a9c0a9003e0534044982502a6070e4f881c282a70224041808500da261c4d5837113822734378856f137a26fc2a2812f11164cac487414d829a2c841df814d01521ac41db801f03be054c5b480c10e160c9c044842b08521dfc3b787230e420f142da81ed067e201c5a48de282a70edc38587df11ba0cc4060822f02a60c243dc8a29043a2b02184ca2d043a2b12117c3470111077e0a6802303be02a41a880190d6204841db845f01661c2c00f89b9132a28545358103045e0304a918308868f18745c7433188562192184cb69084e112486e90cf1ef2187457f821d02a508be1a886b1076e0c9c21584290fb629dc184822f14d90c264ca812f13721ebc53582db8206591a0efc3c10299054e5078a0b0f7227ca0a6c2fb01520d4400c8023084e09dc08f81df261226f44da89b9130e1bf41b18383020e21d44028bc300da05340a989a90ab226fa0efc0a90046006408f930904ee007c16d80a90046006408f930902ae077c3a9874104ee007c04487df11ba03041a7833103da0c22198c33114ee290c52b89950dde0e44be0838286632d8c19887b914aa27dc4d3433194a2298c37e83312f820e42184c9e113aa1ee44f242db82ae2b4c5278a7515321bf499287af16d2134455a86130709077e18480890032008c0ef82db014a07f408f9309068e055c6c881ed17d50d1e05289c685b702a4213844b04ee007c12382db01822da40548089010a0e8c011801901520224041811f04ee007c12382db01821e542ba938b068d0d3e54f8a9b0f7229aa16dc46d085610a423287df05b65b0c3b742db885610a416d835d0edd0b6e21584270bca091c27787df078a02a20efc46d004a077c06087df069e0b6c1d78284878b022421384490896021431042db865211b4215842908ca0fa43bf876f0c8a0d74b6182da869f02a419fc089084e038422541df8652091c13b801f011211b40128b6916f2007c194824704ee2da43ca87af015211ac232833f03be0d3c3b987892796162a1a7c45f003202cc3d785750112008cc12938b03fa049c1a3c15718f1077e044827d0cc2077a19fc1ed0111077e0ef86b70c065d92184c46b004602240f6817c848f1c7437f93f8803f0224184820101520c241a387cb048e1d341a7801f0e3e14ac044846d004a109c19f87070a620f14acf828508960214347453185f60c2219fc71f0e9a14ac2158429262e14c4b2843098152007c332861f0112021419f834f048e1c7c21584290da60b74184832b0ebe1dbc06046d38112117c00c9825035202ca332c347069e091c1ec833f003e11b42158025084e0fc431043d98856624219fc33f069f091c044834f0f920c1c35b83af17f50eee01d842f29ee663a1a7c34f0f8e007c2f3871f0e9a14ac0548089085610a4213876f0f020f0c22580832e8e006401181271cca291c4cc89bd15360d9c9da434f848e1d34235845f069e1bfc5c0878b07860f621a7c0c1048e007c3a680a90112) (ReplayFast.packedGroup 6 0x334236845f022e0bcc0f4811685e707bc336411782de045c3268a3082df5d4c082411782de041408b82218c2e16e208bc16f022e041400f80cd0f5e10ac2de864d0e1a27ac30d89f9020e0d444c5416f822e0a34082801f019a11b422f816f0cda281430b8e211c461dda0f4c01f0b5d05be082801f03de033208bc28d020a007c066811703de046e2f38c96822f179c2dc41059512007c066816f020a1f9408b4105951210ac213822126a207a42f385a7020a196c184410584422a2412481e90856109c9a885a7020a2a2c0b78a8f05e6007c06687af151a0d743a18a4506d2046c3f482f514d1046e110824915122a340b78a8f05e6046c540416f95120884044830d03d2179c00f80cd0faa1f343e9816f010209ca1aec01f019a1c3cccc4221844207a42f38a89003e03343d7842713ea2a2c5d283730bde2a1c5428bbb149a16445198a8f0ce61a7c1f08309151a13ecb2442219512007c06687e50442045e3f18116869f1bac00f80cd0f5e0dbc395892711c210741b2876709e64b4219fc2e314ed0c863158c170ca10be6375833e83d307a400f80cd0b0e2a24044846b08521194213858d0faa1f340b796b52dd907a60d88a89003e033404481e905f21f4c0f691bd13ae153454742f983d20c8400f91bf003e2a2406686a923821a8c23f842712ae128c54088bb0a82468409c91c283d30be40f48321803e46f217cca89003e03340448429084e1f7c3f187e903da139c4ed8aa7155258e453641e98852109c0f484e7154109de00f80cd0d5e1a9c8ed41f5803e03348b386a322d507a62bb801f019a11ac22f83e7237506c600f91ae82fb0d1c14541098a2e46ea054c76d27f1007e044801f0caa0214054405b85f24e3200fc05b003e05f408483210fe202a40d8827706ba07a4399845f08da07d4333862708d6109c5e194e5295e4fe43cd834f0a6647dc91e924520e648641a9c57732850d3e00f805b02120d740f48733085205f4190845f08da189c235846507090c86054842708be11b40fa801f02fa199c13b91f70aea06c45e194e52432650c83941b184ee0d7400f805b021207a4399845f08da07d40be86670c4e11ac2148465084e06dc1a7837506a6139c19081b10f2e27e47478385898e528c2664321870a0d4c1ba8277003e016c22f846d03ea05f43338a6f0a8e49120d8c38506a605f41ba834f04ee0d7400f805b021207a4399845f08da07d4333846b08520c841728a9915625b1c26384cd0a8e14e40d88fee86430dac1c2813306a610ac00f805b02120d740f48733085205f41ba87f1262e02a430382770c4e1ebc19593f90e820e4419083a10746126437997bc87470f540fa801f00b604243d7840315790e861ea801f00b604243d7840315950e461ea813308be11b40fa801f02fa199c02d81090f5e296c52f85471d1a100a1c2c429084e0d4c273817d15490d4e02d801f02fa04241ba87f1036e0d740f487330c4e11ac2148465084e15ac3cd84eb06a64fe21bac01f00b604240f487cf069e06dc13b835d0e66117c23681f502fa199c235842908ca0e142698573248a153454f8589098d0d3e1a78375070b15d4213845f08da07d400f817d0cce09dc8fb80a91786539490c907332ce08621bac34f096e007c235845f0a66016c0be81090fe209dc1ae81e90e6611b40fa86670c4e10a4213923d1cea4fe43cd84e71552145c550434f836e09dc00f845f08da07d40be866708d61194269834f0ad649142a38ab0869f0d3c26981b704ee007c02d810903d2117c23681f502fa199c044846b08ca1f3c2b992450a9a17b428e81f713990d3e25b8089069e07dc13b801f08be11b40fa817d0cce11ac299923c869f12dc13b801f08be11b40fa817d0cce11ac29d923c84ef16ac13b42df885610a41eb83d115a64c5c530427783ea05f455f41e986ba179c0be81f5003e016c084842b084e1fb4310927904ee29c45618ac113fe28e417186eb046207a442e42778b5605f41ae81f50c42170400f805b02121fd42ba8277069e0b7c02a817d0152117c23681f5003e199c213844b06bf5394839434f82fa007c22f846d03ea199c90c42df88fa0864aea843684ef05f400f845f08da07d4333842723ed07a62138bbf0151070e55f8bab158d05f61ae817d0c3202a20bec4270152112400f805b021210a4213827705be0d3c3e984e701520d4400f805b02121ebc04481f70b1207b40f4835f003e016c08487af03d205f44de89bf10be26a20bec0a9084e112c235802302fa022406d81c286bf29ec56b8a9f139a27bc4d3434f803e016c08486a305be09dc35786a9069d0d5e01898fe869f016c00f81090fde1e34235845f0a66109c4808645069e60e4251917723c6486c5a8905e869f48f483991f724a248648c4924500aa176a16fc2df00b6007c084834f0fde1e6c13b846b03ea029423293c527f226dc389434f85f60b7e13b801f00b6042435786a905bd0cfe1b7872b12865132181c8b9129d0b7e235801f08be14ec32280a900b6042404484270b0e0dc418182df0896460c06d9432860711ac2148465084e15acb5a820685bf02a40448427036e112c83692132306036cc6d895285b7128c6948d1284ef02a41a880190852008c13b84c709920694aa342778152109c225806d06a212dc00f805b02121aa435181f50f5e)) (q (ReplayFast.packedGroup 6 0x8c034801f08da10ac23284270c4202bc21d91a9004a2f2c93b94db05aa4122012c46d0856009421383f0815f01a40118275004a11b41ae8069015d008e034801f019a10ac21381810b720e9401180a71c460e0c21d85dd0a6a1e6429540a780322b1a046c4150fe901a600f91af0032041400f8089084e112c03480cf2342410423e96b30a7901a600f842723420a3400c847d00d2020eb59843680d311f400f80012a4a3eaa011c01f0662476200cc11b02ae008c082846d08be10ac00c82f30cda183c2bf4019811a007c06680690d3e1ab435491db0f4e46d400f80890032586445d88152eea3ec4053955880d3008c22f846d02ae199c03486410e8202341d9815702fa007c06687af159e2b441b28a7480d3117c23686670e1e007c06680c10c4d008e08d81e900d2061408b801f019a02242138083014e046c04680230d5246d48d3937d1f61008e0348083023606440828019004606c41a881248363117c2368667003e03341fd81b08107064408d8105003e0334044846d08be0064011842705e619b4307844d010666643868124832301a40c28117020a007c0668089084e046c04681f1014a1aa40c8844d1c46431405380830eee284c179898d3332041c43341f1823601a400f80cd08da117c0ab866d05f606c61dc87f482af07a408dc01f02fa4702034c15700d1023604681170b82041408d822f0cba2dd208dc5e7020a022408d8b77060223fa0abc1050032008c0fd406982fa045c2e0801f019a063c03490c70d5242f40ab8427003e42ec23e845f019a366c6ce8777085208b4235853b21820dc42ba82a106224e047b9406982fa007c03491c082af041421484cd0e1a0f12034c01f019a10a435481b100d21334236845f0e121c34333406982ae01a20d8c3510209063e2138449020905f6082842702fa4dfc0c74191803e109c8da91a7218a5bd47d8418f82fa192400f80cd0f5e02242158acf0c9a293c1b4818f16ee568c493932307b216f4568870d1532142c1cf89a103e2271a0c7c221020906060828b8f011102a600f80cd08521c2405484c682fb02340be818f003e03343c081170f5e11ac0118acf144e0efc1e183af149e271c0c08d9701f22fca0c7c01f019a1e04235842b083a10a423280a50fbe1dbc7118e0b278a386c3518e1f1c5615dc279895925a105f604685c1020a007c06687af05ea08bc0be818f04ee07d40c8826f03620234082822f0c92045c1b78235124a23bc44182f9141a279c3de89e885f3247c5618a39143e155c13e8a5c84df170404682f5031e09dc0fa817d020a08bc08b801f019a1ebc5608a0b14ee28a448f82510bf623e41d3933314c60f441ff4191811a064419f8a0a8323007c06687af032206c653888e913e5064611b801f019a1ebc171836f13fe17a44968918831f05f408285c1011a0bd41178117003e03343d78191055619e40d88a29142a28ac508818e83630aac0d88da9053a19cc18688b9020a08bc00f80cd08da11ac22f841d004a0a2c1cc83a7075a3e1c39298610fa614e47d641b185560414117801f019a11b4235845f004a0a7414583991f520e9c1d6911b0e4a1b6c0c587d30a7246c20c8c1050112170404682f502fa045c21381b104de007c0668105045e19243d7819113ce28a450a8a2b131a0dcc11a893106864ccc12984008323007c06687d3020a08bc3d78191074e0eb413e84e08323007c06687af08da00940c883bd05160be44ff8a0b141a27cc3de85a92602158c44342f98c9217ec17c8a7916ba29c20c8c30f05fe282c50689ed135627f40c8898a861f29e453b8a57137226540c88a6e85ff192400f80cd0f5e0dac17c8ac115662b544e48a630b52146c1e888952fa90be61b5801f019a1ebc11a893126660ffc200928707a2094c532899309ee502a11ac01f019a1ebc11a84f70e5506c60be81050b820bd41178117003e03343d787ef036228b4507872514f62b5c562836b074e2124b1a97ce836305f404681b10aea19cc08b801f061a36a445d937b30e20be414e8faa85f31d0c00f80cd0f5e28a450a8955069e0be20bec1050b82023417a822f0112045c00f80cd08da009418787d505fe1a8c194817d03ea457c6d483471f2d0dd614e828882fb0fd400f837523720c3445d88c1102a4e84b0f817d05d90dd61fa801f08da009433c82ed10d24e8440a88c12c3e58647d48347853a0d1c1444329945a0ecc392417d8556007c236802502fa3ed2186c01f084e5864251847d23550bfe00f80cd0faa022418783f50c9211b42328427234e1ad48da91670d3611f415593cf09450bd61e28104822f041400f808908da117c0128019051a045c17982f506120f94117828505120bfc17e80b3075202ba184c01f23810bd608b808d051a0bcc2e0801f019a10ac21482f5061218841868e251c4e1dba186c28d08da0094148830d06520a22186c089051a11b4012837f06190d76a2e852a8613045c14682f3011a0bd4082801f019a029411791c10f921f843578309061a0b945e0430d803e033421584291b9a1dba184c117011a007c06687af13fe282c50789f30dda0dbc1eb872b12624ccc14883fc811b1704082860b011a08bc3b442f5803e033421584291c4638843b742f3803e0334236845f0c9219bc33594af0d3e1aa43bb85c51c45045e1468105003e) (q (ReplayFast.packedGroup 6 0xec623a864306010ebe23e93cd129e091c46888b8875b00fcc1143a9b0f60e921d3d76327dd0e963c482a9304606d401488c283074a8494c81b705561b140c143a3853a65821d0d04900c245a21cfc5ab0b721134588439b81a6402a1c8c8bd101e013c0189527117622e444d88a5085e362c21b4307892e0c1c1b843858b360e0e23b863d2585058ec24836102c621f21bfc01706e70b541424371892e5b0c95d82fa86d7576c9574369833e3b7a1b2c29f18ed0d7604c95c885ff125c17f4353852a4a2215ac29b2cf907c63158055012e11f42109619056658b469388bb11720ad409c9295114a13d49508435026607c21a8c7210e3a18921a7c2ab0b8257f21a3c1b7055610e200cc0191c2d0d0e00c94c4867f0064678411180320442198c01925890ca600c92b2864f00642f9432580324082191c0192b090c3e00c95ae861b00649f3430980324eca183c0190e9d0c0600c962085ff006428442fb803211c2013c019004d077e01a81de850f0e54168828685f3006414f8c390c6e126c96282d528c2507cbf2839b0426165c373869b0a0e029a17ac78905ea0a34c9042f58dae63a20c8c0190d3a18dc23992c5032236b436785cf023a1662179c0192a010ba631b847d129e368c45c859b29d25e4a076c02101da61d216fc6a730110ace6e09618851712f4689427d929e168cc40421588fa10844a78da3042a22ea13bc2b12c5909d6a41863484df043c00492b484bf4bc445c424788fa091601e8da2848306f41a9423dabce128a11cc03d212108d600e98fc843700bc0278421117205f445c821b114a1c64c0d422f8b825fb2116c2592e6d0886017973b15ea087459240fd805e22ec45c88bd1136203c217842d00e6085c07e41f5812e00bc23e8421117622e494a88a525324a84c0d81bb2e760acc33a82b50266095c43f958303e907fe04b847d084222ec45c88bd11364a54452880f2532606c0ff867510f5086e04b802f009e11f421088bb117222f494a88a5101e4a64950981b037601cc11b83df0266095c417888110a623e42e5858f10fe5a4c27c81c483f720d4bee41f5905e13e4c8841f1838a214c46784d883df13fca6441e9a622368a0efc28f2b99070e017936c8363576cb904191803218dc24d84731b7a1dc20c7c76b29f9060606a997c82fb0c8c19287f682df3c1c030904082af1df42398dc5051a1c5ca1e815388de308a0a6c1bd091a062cab64125ae4e1154b4d411ba2ca191481a4117a266437482f92152a663f22082c7b50f722cb2066c52f0a5a0f3a060d6ad102502be00c959f2a024c82054c0190482091401340a7803250b4c9b87a881130db422d891a810711f40414087806637440514069812a1454b56405b80ca592c24a82ab0b6e111202bc8132c3d00961cc81971a320a2a011c25304b2465a00fd5310509006621381050032133c01186e900320414012864903be2afc02b801f00d2029c01280230b3e388402d405795a2008c37481050032009432481df0de62afa012c019020a007c066846d08ca009404487c72f5a1aca012c01f0856109c043808900d2029c2ee802500ad0226043846d08be199c1844087820a0ba400c405b8046006438e86f30df22b440548a98804b00640828089084e021430f844e8047008c00c8105003e03340c7861914ea1f9c3e88ab10b1a15bc569884d2379008e082802306d60db41b18087004a016c00c40878032041430f86191409016ebca89ea804b08bc04389a080470064082801f019a022401187c70fb2009403480a70a6a1acc0578e2100b638a2057c0230852006438e801f019a10ac3b740a7851a007c06680190fb61f643e3875d0e3a0414044846d083a11943038e0f0b1a15bc3488777048e46f48e191c10eda122c25f821b2376030c2799041012e582a034c01902a621b202dc1c30436021402d402580321bfc08281e903bd008e00c8105004a008c30c97948047009419380190e3a1c149fc8105003e0334236846b08be109c03486130c0e199c8d08e0d1c224704011843b2386029c8de879b0eb6086a053c429084e14fc273832700321c7438293f90e822b1c16f8aa50b92171c26a84d680d35e5400c4025804a063a02bc1c3237d009600c83ed0209008e00f80cd08da1194c9a4019820a11b422f84270032008c01280570cce17f42244057804a006400f80cd0856109c34f86a90bb9009600c8105003e03340f780a6804707a400cc1050046097c00f802301120064213802514420c1c02b915d22be11f4af684a31de222e4452853d086e40ac00080cf2b9a3e5a02bc019159201a456586eb00460094082822f14020dcc38a801f019a1ebc235845f084e02bc1fa87e90faa2abc56680c1138a14e428d91a32362385423e84a3118222e49d088a505da10dc396823107c2015cad640c1804a0ee451040af80322b240348acb0dd60224011802514420c1c082822f1402007c06687af14e60b8c51d80af04fa1a2c52f86b507a2179c11c97cc815f00645398ac9020a08bc5008373003e03343d78427159a0f5c1ff889326fe24a4be78abc80d3008c00c8ac9020a08bc5008373003e03343d7814d0f921f8455e8acd2f9e24c49998a73003e03343d79642804b04141178a0102de087455e402380320414011823d158d008e0118019020a00942fe8ac6804b) (ReplayFast.packedGroup 6 0xfca07431588962c3425e8ed281e71044b0040ad815a03cc88980db007e0f941e840ad815a036c01f831508fa2ce4055950d21e10c56ad9923c815b0c54056836f1d750c5618f80ab06de3aec2a5831504823cb21f2c3e511b258042be841523190f9605595b3216d03ce055847d01e63be21e8d5b323250e869c290a286df59fc322431f88fa3bb47739385025e3baa056c54b08fa02b479f8f3d270a18dc24b8f3b0d3a5e4c18140ad88fa2ce4055854b08fa3b649c280ad1dad0c567a28f471e723b5446c97db1e9109f62bd83a6847b2304253420588fa128c46087ff274222ec42b831e83ff514c78840abaece02aa0e1c77d32da2cba097c0ab2cfe04bc0e1904083d306549eb41c39d766224818412f854218f409781c3085635dc8b041c39d9a3bc40e1854b1e21070e32494af08ee1a74a6e92a50b6216cc1838f0b30c60da2097c1ff025d06be44c94f6825f11f4056854b01e72ce476540ad854211dc01e987b085e53dc2cd94dd1db502aec9780ad01e604bc8b1904330320f444a788c1274203cc097904301560d7a056c1e9025e03cc05698190b72070c0d783a12056168cc2a41af8866253c45d88c126f6215c9d08205035e016406780431bd2112495140ab819e010c0d197291bd20fec0554205a0923ecc14882550cae0bc4002875d07ea0a7419781af079d070e0e1834f0866113413980d104aa2ba20e1d02b03863ada056c0f3025e07a40d1804330324764210904722ce4fdc06897f5224602b478682b308ba4fc48ed40f3840a08f4079812f2bbe0e7c784420583d203e409780f3047a60648e58e1922c631944a78cf9052265a4b0a88bb118204cc1ef827d055a215c9d087ff040908f6079812f03d24722079c315047a606409781e901e60e7c18a431f8b46081413e40f3a38233e40db80f2840b095417880050bee0dbc18f88e481e716e40d1815f01b6081410197d301e50c56c9781e904e608f40978315069f577c7784315847a606409781e908660954bf1844d1e1e16e4664423d8802068c02183e9303207a48c3847d047a128c45c88bd252a203c9cf96c11e9908f623e8673047a128c33980971172086c94a88a51e864a641a7853c847b025cb90821b1e6104bec23823d025e0c54a7281e92116068cb189805206d08f6097823d073f068cc02423d873e0c5409781e90346057c06d847d07ca15d410281b7047a4a821f2c5b9328606dc10282032fa61694592439f825e0c540f480db02be068c1cf83e50aea39521f2c15f328606dc2088202873f0f94b18924a862b04bc09cc4772cf104bec0c81e908661134097831502725c3477c835f1e790c56097981903d210cc92d831501be0e7a18ac1e9025e606492d835f232104e606f85b90b4a2c42097d847325e60640f48645062a422c7609037027204ba18ad81903d20c540ffc94f2bda4f7c38c81ff08510f96c22919c862b3bf4b188f4a83d3010c1f281e9062a0ffe0d194bc83d3068c0219559080607a418a841d07fe3cca215c94f0853025c10d441d83d248f2201c1e90346100c20e92f3084f1914839441d83d2068c02180d12ab241ca201c1e9080655148e04403929e07a445e880f0346010caac9039255e3b0a0f4c1e90803036c021972e87c3550482043d785ae09b4b9441e9862a068ca5e81e907ae0f8420098451de1100618a83ff8bce253c04b867304350f86bfa96311e0d07a60f483e087fb3ad43228ef087c319241f083ed8c8a40c21f0c043313640aa0f4c6492fea07a412dc6451d7507a6021989b1d6d06eeb188eb6825f11f425188b9114a06ecaf688bd101e22ec44d803117e25cec097825b03d10f5e1af984522c50d7eb1897f51e110c5618a835f07ae59e423b925087af0d7c18a83e130323d421afc1a300860fa41eb967908ee0c541f683fd06be152c8c4435facf211dc1af43fda2d2152c82443ed88ee0f621ebc31507c260647878eff0c8a152c7614315b25e0f5c32483e10346010cacb83ed01a2191497a8f111c561174b9495a704da099418a43ed87c20f5c1f683fd2c623c04b3c845d08c24b2ccae8cb323350ff602183e51e210fb6825963120750f5e0d1804307d20f841eb86490346010c2109619056623049d081f107da4fdc06886451dbe02ac88697291bd20fee14698a687db0fb4676902a87db58c40218eb707cb036cb9743d787c218ac324847d0842586445c83ed07ca4fdc32283d71e125364aa091c687db586445c9295273e0fb21f0c1a300860fa41f043f188962c521f2cced20850f86c0c83e107ca04e6210813927ee19141f882b32fea44321f8d7f522c504e621080f907e20accb0c88b9252a22ec1fd9031012e4a846768139036e443427894a087f71084159961911724a549cf819f20390fc623e9619117222940dd88bd101e22ec44d83f12066410c018842d085e2fc4b9d86f92dca04bc12d8d7887e3586445c929529520fb6676916287cb5fd48c543e1b0320f840d1804307ca46241f4c0df29550f961b5961887c3606492843d98c8a47021ebd01f0c8a447a1e8c6452395064624d8190878b02d41e2849b29ca064631b869d2d8606421e2ceab1d3233ec0c843c39f0a06747b841a18a0a06821e0c247077b166c1dcc63d053e03aa0d0c1a107dd0e8e23a83a2876f141418643b587423c3a1d9c63729f1)))) (q (q (ReplayFast.packedGroup 6 0xa3c01a83038afa394a140c4f90502039c1c6838a851700d4127c28f1ca507fe0168f9c83e3015494a88a501760d1c95041bb805a3eaa055d6e72da1013e0168ea4807313cc2bb94192e4100b60cf802d28b200e2016c02d222600e423a81ab2caa00b4027984522c10266045903a809f00e402794590072512c016809901565c348b4967f205502ae1fe967f1d69026601680ab01ce00e4a259779037600a477f89b122d1013e04c802d0072516405581f1016200e4a25802d08ea10843c482a92cfe3ad481b902b009e4a9481d80fd2c3107c6073802d231206ee01c9779002e0a74a25802d062a18f46ad91651de20a241c68ce68163662c81c40ad81a2558a055c02d007202ac0568039035600b423a80ab062a595485b40ada18e555c85440738c6e608c154837e805b00b401c944b015a02c4027847d094622f4407864905ba0dac3228031060601cc13b824e816302b40168039289658c476f40adafea026423e802d094622e4324803928960b7421080ad03764f54bb080d10c8a004c78593a509fa5ab478840ad88fa128c45c88a5252a015413b92a12b9e543c0db84d32c6207fc785402d83e2451c0f8803928960b7423e84330162179c056844d04e60a2c027970d04ba00b49568073187e449c407869f05e622f4894875722410a2e9c28ede816300e40d581f108ea0a2caac82a1062a00a40588cff2246034434e8253202e3064893428b807207c4a2583151dbd02b616e80392896179c1398433089a02ac23e828b2e1a097457480d1015a4012145d3851d9907c616e828b07b20a2c0f880392382512c23a834f00765fca1a7c03b1d86152c7a8864306023d140de995d328610b42bd84b71bf63d4a145c039300200e40d5944b2ab200a414583152fe63ada18ac3a900710a2e01c82a10356556400b863d12a107c616e80ab03e20a2c32290c6851700e4c0081f18072512c055847d03e20c54407962e83e300e4a2580ab03e202b476c8d77221102b631e80ac83e300e4a258475015611f43218301015a3b6486390ff0062094cca340ad807206aca2580ab2ab20a8400b828505564a6441088231136203c1d2828a80730a9c01c80ad1e1207c41a7804f01a60a64821940f0352005cb128463167a35ba1a7c0ad00720d7c8b141f1815a00e48e58205015a00e488f8099015643040739163015643040168b35255e083c4058c2b252a0aac94c967f208504be0a394f480730d3c09780ad00724494069901703e2449c159c1a9297900e6097834f015a0acc036816f07a200e414c805507f50ace1e8818901be10cc15985e7089a06a457042b387a2062407384f908420fa4027802d0532034c1f283fb20960acc82443fb884213e41e880e70312503c0d480172c4a118c421828905560e3494c928f19ed0fa61e8818901ce13e416e86e308423c3c6848f0d00720acc78892711d6e015414c83e58582190c42143d1815642fa1b7c38d0bfd0d3e097820581be54e2097c12f06de0814aef82a71db908161b7812f040a02b41f28039069e039c04c842122d2253c15988bb22d62104321966519ee40ac1c6805507a258b21f2c20506de04bc05680392a1a5774778436f825e081405682a706dd0f4600882ab317d0dbe2f38273275e3b7c0c485e70866113412a81a9172d04be09780ad22c104be056812f22390c0ebfa8eb2825f0c0c10280ad025e10841b790412382599415991c286df11f4251836f084222ec45e8841101e531c67b92af036e0e3478792e305663c421b7d7f51d6d04be18180ad2a1a10cc0978f0d208e09cc22682532ab50c0e0568303054e0daebfa8ede86070814c74836b00aa09dc23e842110820d7467b874b06de0c0a1b5c05504ee11f4210836a86df4a5445292990a7a0ab42c785cb11e622ba1b5c4a32c5a22ec45c82ad055e21041ae88a519ee18bc316853d0b9623c4442838e862b4abc758428ba55e3b32102c205015a0a2ca8680ab08420c5484c82b32192599480243158156431a145c0ab215e02b4055847d1d9a0dac2514205815a02ac14582052151097e12f9720840b0c5402a88ab0bce253ccb49615010622e438d82ab046e0abc2e09295254204cc1b7829104090dbe95080db007e02ac1b7950d2bfa44221b7d5b31066429218ac0ab07a20c54aef8eca862b253c45e880f00aa020c2e0962d055622ec67c86491156179c23e8421062a06f41ae836f0c5260acbfa8eda87a302ac1e897e31d950f4602a88ab0bce02ac23e8421129e585404188bb117222f415585c1252a203c18a835d2a1e18a41b783a1305644221d0cc2b002e0e6e0d4955886df5f8c76a4315ad823b22145c28b054f036c01f972e85170a2c055847d0856128caf688b90e324a54a548d9503e90a2e0558ed2844341ec0308f3a815b61141109141015a08841458099009e108407e894e851702ac8754221815a00c423e83150516037c055836f214a0a9c11080d32001088601889b1108a428c21786ab0b3608821b7c0ab21e211dc153839b0062090442288d5085e535c2cd857d08fa1084c74835d0c5219ac35586ad220d0c56056806d015610cc18a84c908960dbc25e818903522f4a1b7c06d015643c4b86812f21dd0c56018847d051601b4055847d214a5c3409783a0815b02ac21980ad062a3cb4acc923c862b132406f8315063f) (q (ReplayFast.packedGroup 6 0x253c45d8841102a11f4210818b09f20d74b3980010006020cb4f81750b861d2c1ed8274857b038411b42af85826564183995a848f574c2f384331e1e1a84160829b2a36165c96986931aba125c4898b30846f1a84160829b2882656418b85970816106c9698693092e1d643d44235a2d206848864181876a410c0d0901682d7359482196732ce204c680b823f200900b6016818081ff08d49e3404faf1e3f5a016c0ff0262013c0b5802d0d5601b423e843308960e444a7402d805a61147ee422181b257ca10cc58b163d013e098804f0715060601681311fb5013e0b581310302013a10ac6ab03df0a6c10a4181826203fc01680e1030261147ee82191fae1aac0308f611a8e09ac16e86e303de11742309507053632cc15e826929ee515ca128f7884331aac23981ee83eb0b04a8341ef88f6091a0c0d84500c200f40168f611fba3f64355818132ba3a4a0b5c1bb026307bc07f813102d601720f7c0ff0262017405a82dd099603fc098805d016a24e4bc582dd03de07d449a828d072e13020fac0d9102a22ec10c8f2d0aee642479741ef83de03fc098805d016a24e4bc582dd06565bccb358935030a0a340fa8d1709821aac62b41f592720bd487841ef81fe04c402e89392f16523cb79966b305a061477281cb0d0636fc79e41dfaaa2515a098c1df026200d407f94cd052a07bc91d81f524865bccb399401228907d602a847d029a39cc9259145047e34cc87781b703e907bea668295006a03fc11082af03de0b0c17496f32ce61044a00902301b208da174c16b21050b0e760990b1e850abe11081ef2e4222ec40a9673055e05ac8384221844205ac83d42af9d823d2c156c07f1dc907d60c6956c826304c40ef847d23760ab40fa84a2855b03fc15698431e0d0ab607f81df026262bc8dd8035013e3c1c409929525320aaca4e83032389086e12492952c060c4a0fac055006a025423e84211172086c452817d18ce07d2120c1a5040d08dec878bd4843b5d74938421581b20afc208831683ff068488e41df83be46fa0f7c06120e1077e09980ff0d5600d4ae6828d19fd04cec5794cc826303fc0989041086604ca0d3d2fd0fe904ce06c80610d560fc2098c0ff026204cc0b5c0d9006a5cec124864e8267018416e86e30266345c938413385ba13040308da91e6904c601a847d2a4a0a5483940ff826607fc0ef81a700ee03fc0ef8133034e04c423e9921328a2bfc9e6828d030a166c10e84b72e6e5f4475a8ef90316212c76e413183be069c0f7807701ff649cc6d8055006e025423e842115fe253c9e682150b3a16b445c84ab01fe4a544529299254214f411b813107be05ac38c882d0ff223e43648851123205540e241ef834e04cc0ef81ef0d7a55048cb82f52322523cb9090b51176205444d966d2d4a60a488b41ef85ea11f4c90994515fe4f3414681850b3612dcc508c770082057c090801b2062550406a97170b165ddc58f41a783be04cc49c9188830300b4cae8fd7085a53dc12084b71ef24f947c640f183de225c0d380f103a613aa099c1df07fa00b4c4481331d49053e3c695b882670ff40168fdb03be091c099828d058606044a788b9114a4a5446088c508fa00f468985ad0b3a166c0a783fd005a10841dd8f61012e01541d79299254214f4ae7817d055a0b8438c84a90b960d9447888f711d6234c1578fe91ffe1d84cb787c4855f1a7417441338586077c4a788b9114a4a5446093a11176215c01e82470b3a053c21083a9012e015494c92a10a7a573c0be82ab055a0abc38c81330b9623e4440825105e20d8c111820f22b50ea60a783fd07520eee06a8059005a4e947ef42c38302077c4a788b9114a4a5445d889b08fa00f468984b7048e16740a7963107fa00b4cc7840307764a64950853d2b9e3e0415685cb02664f9447b8f9311a60904487418183be091c2cd894f1172053cb1883fd03020ee414688a5252a00b47fd840300aa4a6495095cf055606dc26982c328a63e4ca878fee8303077c4a788b9114a4a5446093a108fa00f468984b7048e16742cd814f2c620ff401684210302025c02a9299254214f4ae7817d055a0abc38c85cb026623e4440825105e20fe41dc8dfb1ff906060ef814f31120ff401681811fee54fc7b34181805a58c4a5783a9078a3f7a0a7c1df2c6252bc01e83fd005a11f42a584a3048e5fd445c859b0b3a16b42018181051a0874752847d1a2612dc016814f1a9e3d9c31e82cd07720a1c7f284bd1efe06940b1414f805a0ee40a78fe11ec2550406a83550b162c3c45f8b1e830300b41fe97f51d4a00b40ef83fd2c62152c201847d094623049d0803d1a2612dc45d8421078210747b38fe52a8212f47f68f7f27ca5ca47c8824906ba0bac155818109c5107623e84a3048e16b42ce88b92fea00f42a5802d029e3f847b0954101aa0d542c5829f15e1053e23e8d13005a10843548f612a8203544bd8fd71a8a35047ec84bd097205547bc88eb02be20dc0a78adc878300b40ef83fd2c62152c1e084038c8a3da2200d23f0aee491a1fec47d03be0fee01b8d0483bf077c8b043e988ba119c1f343e5a09255048e941df83be06ea1ecc1a11ba106060db818085a30b440ea818087a30a3c65d43a9805a3d821c5c02d1fb50dfe2bd8e5286d706dca50435fa486493c1a7c637173d0d1e01a9312862b) (ReplayFast.packedGroup 6 0x5f9204dc02d235e00b482f802d006e18dc34e83c10c7651fc155893510264a4404d838b03060eec08b418387164a54452869d0332060ca9e80af31921a4a1c5c69d08ce5b141c543bb926a204c94a92a1036e015401683ba880300b4a9d906487af015440b889d10264a5401694d72452543c89c43c1851a5e321c5c69d08e618dc18686950a5256421c3d53f043508d6239863704690dae10d82f3026508d634e8d62843700b48bb802d2eea205c4078f2104a650fa099c02d22ee04cc03880410272086c01a977510264a541c592a1036e057cb3b823507160154016820a846b1a740d7c637035d053e45980c2826704e4038804100b20c2434e863709365b0c1eb4071805a484c0169177026601c40a783c12ce2204c94a9299055600cc02a80950c6e00b42108235051e0a0488d4235826601c41e0967110264a5494c82ab0c6e0602099c02d22ee04cc1e080712ce2205c407802d255e3c82099c071078259c44099291005a053c81f8133114e446a0a7c071291e0f02038c21b070e1004183813906d601c4016819f029e46ccc31911a829f11dc09c869d0c6e00b424b82ff2d860bec283823480e319cc016814f1bb237540388ef4829f11dc34e802d083a053c77184f90312100a20ec637032a10744109299055630ac00b9558883b11dc44d98f129110dae34e802d215a3b4485e825300aa0daa201c2a1097a1a74b1494dd0eba166c36e43f9853e0f14a6e850d0a1e4d621e2c19707dd0e462bc8fd4870f00b4183967f20bd0dae1c282f4846b381c9ac8382829f51b495840c3893606dc061814f0aa504e609c821b805a484a105d215029a44ca0d7c4972f2504e61fc80b5005a10cc09c81af041608d4226821b0d4218dc01683871e0a00acab3802d101a202c40a836b2ce6446a1c3c0370d4200b40d28bd7070e062c4d88ee2870f1a840d28bd7054a18dc07792fb25720dac44c96a5066e146428e859b197e3344a74839129b50dae94a97932542119c1b5420b835e00b410598191f9d082e0d7813907f200b410583c5070e3ea21e2c4772bc50e1e01683eb1d45082e0d781390d420fe402a8637005a56647d494d711324a54bc992a108ce125c0db8fcd2942543c7c541af82720fe405a802d035e082c10dc05d2369082e11a81af02720fe4350802d054a104410590bd1e0a0634b3895790436204a105c02d291e082a11ac235027106be09c83f9040a06ba105c3eb1da106be15286a10c6e00b47d48f77007612f40d7845d092e2cc41c38fcd0eba1e8c7ea413987f2082c016917d22be04e41f58ef4827300b4105915f22fa0fe41e28139060e00b42d294d704f622640c592952222231c95043c584160f14200d50d060d050614d814087f300b41fc82a50282417a1fed82120350fe610583db805a45da1e2c02d215a523c8af43c38d3e2bba1e0c02d21b90eee90a950f294244ca1d9c18b2139082e0169213005a485c016820b07660c1a105c20b0c6e0aa4b96802d055260641cd8029002e067c615828905560e3494c8823101e50747828ed11dc60ed62d2883e841700b490b8649041600b41d9d53b235d0ebea9d8f04875354ec81f43979afa1b8428886d10b750e463e59626835f5e4c0d7420b84160e2e016905e86c7169412c82268417082c1b1802d01a63f421b1c20b005a1782181c30306c63c9a105c20b060d0d8e18182551de9082e21982a904150cae25e8f78860f00b47e4430384a609648be42f984a63a7a17ac0312b6210ba105c477066218dc24d82d504165d741b982f92e2600742cb86d10d9a1444a1085610d350ba62c5820685870a342cd958e81e3057c07842bd88923402157c1b707850ab6239983684eb1314abf424788e61a7c1d9422d8aee63ba109c63d030106ee9a480a70d21061e00e837283030a7cb89408385e63f62016c02d308e020c0dd416f88e618dc35082c1053649f4bf28dd72cfa1c1c2cb8213055d04ce0e59682810700b4116802d026605bc0c0843308fa00d428995d30bce061c04186370d42091cb398813102a5e4c45d845d092e12841c39716848f08dcc1080e11dc9020ea42847d048e020c8a442479cfe144c11f940121e61004b934187a90a574c9289613051a65641cc8083228d06060b7802d026610cc23e83d12ba6179c2608181030e53341468141057a3aea0c0d5d307a2130401a961911762054b3896730302018415641819aea402c11f901c82df00b40998181048e05ba138c2b704e20712123d48508fa0f44ae9918b0c6e584c146961501060aacb899112830311f401683d1030211f41e8918b0116458211ac4330579061e79a806120e9060677b953f206105be23e802d07a2574c8c441338266060401685e70866112423e8035129e549445d828d1136535c0c3816f0d422c540708cff1e1105be4a788bb1136535c2f384330892574ca57816f21923c4471580411aba522a0b7c94f1176226ca6b948502dd061e016894f1176226ca6b847d07a24582099c47d005a0f44ae9818702660b4c05a84c0830f11f41e895d3308e45a20c0c275005a179c219844908fa0f44ae9894f2dea22ec0c3889b29ae08d40c086a1162a0384123418183fe3c248e68061290a060211ac23522c509d623e802d07a200d4ae9894f2a4a5bd445d828d1ba2226ca6b91cb22d2389c20881e68107))) (q (ReplayFast.packedGroup 6 0x11c218bc14103023eac1a7831709525ccc7b344a9862e18dc35083c1093301242418fdb1fc251ec2be82ab2c5612821e0c4931fb23f6c3ce85d326c50c5e01786a11362524c7b2889d062d0d3e0c08fab08fe15dc25088b91ec2107c0178097009211ec0be8d4508e10c5e45e988f30123db20fad7e31ec107ce241929511663474b6b4181835e3a920a0c141004247c20a0c021035e0f040f9814109520c5c0c0948f006a07d41299775051e5ff4a8e881b2d8e051c005804710b612dc111832f2756008486994ef0245060601a863708fe15dcb90938111760a3c40a82d5030259b4887431783e60f040a08021062e12642be82d5069d126624c849bad965dd224cc02122b90c5e1e081f30282008423f80c987a24572053c53f0936032493d9723036e07540f58553014e30bc34d87b9062d053e279857708fe0b2c350846f008e5c849de927b029e22e20f9c02103e63eec8f88021035e3c5423590512eea204c94a8483062a5034155834f869e47ca0d8c1b12d8107ce0d780211f7607cc78b905322e25f8c02e91a283e706bc0108fbb093212ac25f807700ba3bcc8168dd3221e523c0f997b0897f00848d044ab89520084bf190508953008478a44998042126425484ab22e245cca4792fb215512ae01084ab0042017401a94cf113a22f4c4784bf2e164154681905c897f3c646818f1e895301dc0b4802109523bcc81691711ba611c2254c021095212ae78b922320a512a601a823500b91266010982122b91216024846e88f706f42bb95e088e3107c0178049012e15dcb9095e1117622f407e81bf0382226c407970f085e5afc25c8257049a085caec446f83624b22236c0350b4a23f21a7c34f23f506bea9f81ae88d73794bba446589260ad615a83d688c359648c3445fade259aa21bc03d046910d645d889b18d10cee13c92fd0fd908d674494ce83eb00848b741afaa1a06bc0fa833b046a3f24b2c92172a7645da19dd1af035f07d4b2c805f035e0cec6ad8c0d086a10dc83890412a7640c221bcf671eb63d947b6803d085316945728756867707d40d7965900be303421a845f085218dc2398789006e120cc6d833b1b4510a66ad91bd086e10a222fc4831f5600f422dc3bd1b4510d63c481ad1ab6240c123869f0b121054b6d87f10fea16ec96f879f11f65f1c1034429806a394c2bd91c4835f1924a5781f5085206bc11a843488ab13cccaa441da91e107221ad06d2cb241c4820948f083a10d42d2953b31c209ea20ed53b200506be21481f50042107411a81ae8873062cb78966c835f59640368439035e113e0ad923a835f056c8c391452eea0c540c5881332024bc40d7443b8316444a21cc649295e5964036843508722d1491d443982b6461c8778315097a64049fa81af835e490a21ac1970082057cb3b886127ca03bcaa381cd03920ccc15d974d30f20d8220ec42903ea596411a91bb083a00d421a96732eea443221ac813223a45840c592f1062a46f40d791c4883b46ec21a9167062a10748ee44358c6e10d221bc28f22c110d68b093bb05560602219c04102be59dc9f281b7085712dc16d442983ea3eac7b096590805107614f96a91871100e24193851fb50f5e350829b32b24c849f643178b8217d211ac0e108221a84160829b062d07d60fa83d700423eec11a91a0880300dc1bf91fa87f3120c2bd92f1273107d601081f5080200840fa823707f2008401b84032eea45d4816840b8b4a2162201c037102e2274a6791f487f340f4055915c87af0fe41eb43658b360d921fcc02103ea0fe47dd806d004247c401090510bce45bcbba8315102664040d791f3080602dc89644039c6e1924a57809a87f300840fa83f9080345b47dc91e92a76467a1fcc02103ea08dc1fc802123ea00dc2d294cf2a7609ec44e9171031a062c45e90ab221e5c8497d917287f318dc81e91a72346457418a8035051e4eec8d682ab1ca61a7cabe8577234908de7ae8fa702b63f020fac0e1046e03840fa43db8af647ca1ebc02123c50eb61d6809e878300847dd43bbb05244aa1d6c81511765c848f9438b88fe120c82a42c98592102c18b43879176235c116436ba5f6406a183c6cb0da90c062d28726835f1a7c3bf92ee830f143c41d409b853e5aa41fc4021813608140104139b19a32e204dc3070042608401086370d4254ac09c85e705ba1b8c01681af01360c0402e8055006a446c0a696732366061c409430180ba46c204dc5e7013506be24d96c324e1061e01086a1035d024e949809281373d7c02e903e80e318dc9d2829f030d008604d807130320084183421b85fe4d64a6e41838eba147cc99409b8136008401681831f3601cc81741838042026c0c1821b005a01cc82f421b88e600b431b8f5f1d4634f4017819106023f3c7e6941d090a202c45297090b82066624d863705aa1a6c34a869f015e0c3c1f992e2813700b48bb86370042060c18381ab00aa122401684330542556404d844b2cfa005c34e8c2b04e60c0c155868b01763114413878901d64e8462192dd05de5eac620418380420eb41834133903e1e0a08bc2a92f19026e1508cfe8043086c09983db070e0dac04d8021005a46ba010c401051e00dc2398637126a5b1c3fe863b10260f5c25b859b05564a544528505033214ec1238689254214f405781b70b82511c34980210cc2) (q (ReplayFast.packedGroup 6 0x30fa041c06f08fe008c00381af0106032629f846481070be49c2802f0c6e3e84041828d2cfa3fe4075857b1acd020e23f802f044e166c1238ff90af61d5c68983a7117622f425b800b10ae203c1118075065e041c0a394391efd01be0118083000d008e0038649295e00840378023032218dc34e80c9181a40f41af915c819311cc6b1402380de001c010802308fe04bc0a780c8825f11fc01782cb029e34148ba402380de001c011802105e64692011c06f000e053c097814105e6008a0a7c649295e05ba037c0070c9252bc31b84930136053c18b830f08fe0c6403783d12fc640aa037c90300dd0d7e024951e80df0d7c23f802f27a201bc9c08813048e15ec94a908f0f06455a18bc00709261924a578637062e0c3e34e85d326c64d2431b869d2d8611cc17d830f0a52091a18bc0070136053c09782f3062e4eb497c412f805e0bcc09789b12a7640d2097c023025d053e0038649295e026c0d7819104e6053c23f8473066213c431b8319078209641e892f9051a59f4bc6918d094615ec46088b905aa1ffc45980a687831924a57819125f20d7e147916680df166c037825322cd0c6623f802f0c6e0c641468b3301d50c6623f95ca829f001c1798649295e064404d80230282053c18bc28f22c9053e003809b0c9252bc0c882f300460ef4037414185e604bc0cc85c108d904be01791972eea0a3cbfe951f10365b1c0a3800b10b612dc111832f020e50e487e409b85e61192037d5192a39001e0d7806f1e5a04bcbf18007029e11fc1e8806f230601bc04d8140859711fc5a1412f800e01bc0a082cb237601240f0951f232251e4155812e859701bc0a082cb20865c4491d42cb80de41b40a0800700de07840d79711006a65448c89775051e5ff4a8f953510365b1c005804b10b6088c1b3810719860b06401883683c3003402e414f800e01bc0a797e30092547c8dd80b500ba460a0a7c06f247241b4c46814081370034836406f800e06bc0a7806f0136179c0f080e304e63aec77b8255062a2bbc34f8f3684e30f4477b41e1813601bc0038141092606bc35081e104e213cc2bb8637006a5c8445d88b9102a07ccb39809d036e06146df8ee48573062cb714271968a1a8413882b90afa602479b42b9806a56f445d88152ce659c477292fb1d9909c65a28f0a83c301bc0a781af1d75026e037814f000e05040d7809b1d760b2c2498f310ba64d8c77b83151e5e1e7479b409b828201bc0d797331e6101be0a78007035e01bc04d80e32fc609640d785e704e607842be83c320ed078624d9030813701bcbf1814f2082050424986370d425b0c0378259000e053c01a8649295e524c2d29517291e228444e827b044e002c42d88bd030a062c1468229311e0cbcbeb877f0f0a40a418c901280df001c0a78141092618dc037847f0aee0784a3c869d05565b0cb99809b281a4a549cc409b806a1924a5784a1270222ec14788152ce6026c80a41e180de15dc003814f006a05040f09071049e461a0f0c4930c6e1a8416e907109e615dc23f80350ce6348cb9096f7117222f494a81f3101e56340df81c12d7e095c12684b080df001c0a78141035e09c407181e100de51e41558317058204beac68c53148101be2ba803520e2120c024918704a65dd4147881b1026205c9d09295101e0bc4a39812f00dd07860a781af04e2038c0038141057251e415581e1062f4104ac68821102a5dd48b041e18ce60784160d51120610ae613990712486461c129831515d6161c92741e1890634940f04271829e001c0a0849304e215f402e82b90ba64d8c8de879d23890ae6160835e84e305040a780072e660b74339907103c300d424180492dd256f445d88b9117a205494a880f2ce602e405d96bf025a0f7c1268270829f001c0a081af03c2053c15c82cb88d63bda15cc06505ba596c9de414f83c213cc2bb847f0282001c01a81af0ce60c5c16583d104b211bc0a784a10096013413988bb117a205440796731cee0b5405a964b280a07b40f581cb182630bc6d58daf06da0ae218bc47f00ca124c2e99363088a1e34269963a8597050400381e1001a0b54a0281cb0aee11fc01a938109420a3c45d9813222d07860a081af03c2623479741e185960504003800d062e623416a857d035e592ca02947903c2072c139802324c60f048a74317828262340a080070596003416a81af2c965014a3c81ed03c2072c1398023229e062c5cd42cb800e05040d785e705960034139831705564eec77b4317801a0c5cb259405317607840e58efb1d2a3ba412a83c18d3e062c5ce4317b11a3bec12a93bb0556592ca0281ed03c2072c5cd818b1dd10b2e0a0800705aa0964a0298bb036e072c8a181f5831613e448540c38b4a54ec13d818b2229003603293c6800f3f5c0a081f5000e5c447ed4007830207d40a081af0bce09641658273062e11fc2bb846f2e42001c004800d1176230445c88412d261ffc45982d509e60194249964b280a5454b918c13036e030c7c681770aa6029c33b434f89a6153a053c69f00ca124c31b964b280a5c8c05381b703d6197c2a98c2f0f6a312a18bc1f5028262347ec42cb892618dc35082cb029e501434b85e708a65adc2b28fd883eb050418b81811ec207d431b8049069e0f04255869d093112ae7d08ff9095315f41d3434f9f5611ec0d88d311a5a) (ReplayFast.packedGroup 6 0x53dc4d890e2801f04bc003800f05e606bc0108637055219c407580290b3601c416c8da31e0501c631b82a901d6166c3388029181a5f6c17980730716029c6d1915d207a01c48d6412f800e003c1798649295e11dc31b84932a421404097869d03225b0c1928246825f06bc003800f0c6e124c037c2a90ce2045c009801718561a1cc3b40398062338a007c00708ee06bc01098192fb6003c194803900de3c5c7678f1f1dc215f446c8f0280df00e40038649295e0aa4007810708ee0ca4bed81af0042053c139844d005e04bc8ff91a3136201ba097d8192cfe06a409782592fc62e5c80381892031053e102800682831e143734039807206bc79681af000e1924a5782a9001e041c01c97db303204cc1cd802902823c1c2d28da315be120c2be8ec682833b5c7a78f0d097a15f46db40398c9252bc0078007055200e4083c4770c6e125c17d85070d3a5b0c10d4039800e00e4083923b02660e6c00b814122c6410c02496c1101638f46154141805e26c48364133acfe001a083c00708ee18dc007849705f60bfc1548649295e06bc3508dd70f0a0dc42ec86910aba114c21e4039805e001c23b8637001e125c17d84f106525f6c1549819035e081401c812f04b25cf4099904d2056401480b857d074e623c0c4800b117622f446b8857101e14842918e770eba041c6e4859b045104ce01782592e7a169456f857d20ed04be0979167208e477402484a8825f04bca7b889d117a2114c47908e825f00bc80690b516e65cf201cc1af000e003c23b8637092e0bec28382ff05521924a5780652f3e05ec2ec86e70f0a19b434394050abe114ca11400f800e5f6c154981908ee06bc010800f1d2a00e478b8f191d9e13cc0978f1b29ba4a94781859b0eba1bea097c4371e0500e60d780072fb6003c74a84772a42064401c8f3b323e3c2201cc1af000e003cbed84772a42064474a9819007259fcb9088bb113604bc21b8eb71d9a0da40c4825e825f3c34a7b8ed680733d0cc8f8f0a801f001cbed82a908ee0084017800f007247f4901847f0af604bc8ff94dd2346166cac3412f805e09643ab88bd101e5afc037d67f20a500e600780070552606423b802100de5374952859b0eba0814b3f80a7105642ec01c8189033e4462053c13320a901be007802f000e5f6c154981908ee008431b8205014e59fc097806f036240f2007c0072fb611dca908191029e06bc00799512cfe050482191c722c601c48e74141805e5cf483c998720f5003e00397db08ee54840c8814f005e0aa4c0c86372cfe01bc0b7800f19c606c48e8400f855260648269047200a15f425388bd101e39dc007875d03023722007d045001e040c0a0416fa2ca40ac242916680df00bc0b782532e7a06642cd806e833319bc3ae806f0b4a420c80684bd028105be017918d0afa05ba0c8c4930c6e1a742e998ec8303067c1cb416f95be36dc2d284bd2169053e24997db07ad05061c39720826700bcbef9172825f41548b98ce32409032623d8470814f45c48ba915d046a45ca04dd18d0afa460a041c04303464e6a038c04904f901be56f8da30aee15f42419088801f410c01c9044800f001c01091e3000e3f24037800f000e06bcb9980e300e20a3c8bb40718d3a0a7c57a406fae22003a00fc0652a29003e0078007235d003e2498007035e003c037808304e6124c7518fcf12063e2c12c803d01360a34b3e8fd506463f3400f8f5f02665afa00fc6372f1a0ee43c4806503320b5403894210d0a007c0f581ed025d026e1b18ea280df06bc0378007001e303477a83af1e4d01be00381af001e303418189030c6e01bc2d2970b2a2e54ec13d902f044e011c6e8828d077250849d290ad06e607940b6406f835e001c0078c0d22fa5dd440b889d101e206c42d828f060600f4b5293c300ea12dc005814704460cbc083943921c5003e01e8007035e003c7518fcb1f9e1694a4982591132228c94888112d7e3d7c03282d524f662ec0db81cb044e0bd4a0a8f8b051a00241b78176801f001c0d7806f1e4e3c8c04d830304e63bd414785a525165dd400788132522029c0718ae729a22bb2053c06505aa49ec0db81cb2d3e3b8a04dc1af000e01bc79181af000e3c9c2d295551da2344413d818b047e3b8a037c007035e01bc181809b014e5c2c1d4902e814f00f48be90652eea205c40796be813701bc00392170b4a524c451881d126a5dd414691792aaa59b416a90ad32364442037c007001a0784b85949320c2228c40e966d07f9008e14688c2800f06bc01080231e2a001c0118180800f124c0038649295e18dc1878007004606bc037809b01920bcc05340c988fe09c2053cefb01563afa04dc09b000d020e17982b480df001c01181af001a0bcc037808308fe0f447784083800e06bc006802305e601bc23f803507a22d0477e406f9df63d0ca9d8f0a804700840118fbb000e1924a57863709260c3c037847f000e240c011802f035e020c05380c905f20502064c06f0192001a0a0cf5b328e3e1a053c083004606bc00682f9014e001c006806509260a34b3e81af04e618dc7db819900e20b54a10878901d633fc3429723003e07ac097c7010849029e0d78007004601bc041800d08e60cc417c8fdb04e613c4032847f1f2e04bc7db87570af6230445c93a10ffe22cc175810b0556029a097c69f08a6))))) (q (q (q (ReplayFast.packedGroup 6 0x1e3c15482ab07410aa63d780072a720aa4c0c81a905c2036cb27857919163c8c975825332a631420b5c2d9045a014c0108e47027a40bca9c80db1dea05ac48442d9845a014c00391b91c8e001cc0c819f05b108b6723822d05ca1e3c02987af000e0bcc7af828f053e31d4198c7ab2f6e5182179c2f305ca08b402987af065201c469f83311a7a03ec7c54331837a5a2c47188292b490ca6158848b0f1e01dc9dd828f2eea604439f881b1026094412593a1122a4a541768c350cfe56941fb87190b1e17340df94e685e708b417280531f5240fc15897751c161924a578813252a552407d911a85cb391c01080531f3640bc8bc8ddb22be1b8c07d8439222108b60298021000e46048348fd31c8e001cbba88131cba396c91280fb016e44f2029ce47045a41bc172800700a608b492382f305526064b969619117622e444d929529523ce476a8325870a5222179c481238e583c45c92952952543478542e580424614116ce4704590b8623b953905520b943a48cdf18ea08041708cb485cb11dca9c82a9303206a43a48cdf18ea322c10092eb196a654c1728c50845b014c116878f0af611dc3d7800705521d24174422d80a6001c23f91c3007a0e146d1414f800e41d2029ce470042001c1798053045a12040a790351eca41e418cc57d24dd053e0a78fd9007a1ebcb8b824e829f00f42408649295e04f46f7918f1f3e394c146808b2dc6465c0c5814f222908b68cd8ff124ae0c5484340538af611fc01082f300a608b49378f60845b00f42bd8f592066358423f8649295e5b8c0c580fb2029014e179803d0852008432494af064a1e3c23f857b06320ac4127802d094a22ec46088b911ae226c9d08915252a22cc61a8d592b4a4ad4aa487190b1e11640e081bf00a6153c2e688f711f2234c1168f8f1a9603ea116c02d1246136c11684310d8e1d742cd88810cd20a34bbd431985e600f401087af064a1e3c2bd80071f3a11fcb718e53030a0a3418c432588fe15ec0038325207649bc7b54325800e3f7c01e857b049e462a18bc03d0af6093c8ca845521710bce010800705965c7425288bb102a0bcc8b297751f5d0bce165800700421ebc18b971d0f1e0a7c17981a50633593c17442f38c9252bc18882f301f6185418c96e307f23d6a07dc29f0c7a053c07d43198c2a5b8c7c34317a2d63ed4825831523990086102802085b3489416c9069227a4cb4873411788523f6a010c007022e00820c3c3dd27a10536003921a822f1ebc3c4952b035a0a9420897d732ae553c65840b99e22412cbf191da804302e43d79843004102e605c811705ba1b8c3d78007054a053475180711ebe3f4c7e68d3f02d6053c7c5414d829a089408b414f832e053a0b5c7832efa5a2a0a7c18707dd053605c91b11f523c140a791b3207e13cc17a8049029a0a9418c863d22365aa4b0688da8173104405c81170bce0a940b58225007a12043d780071b46166c33493451fb20c3e3d7857b0f1e0ba62c58cde844b179c02e416b800e39e402e8f6b1d5a355c7f480c91fe102e6003971d0596129445c929501723a847ad8faf0f06594c4638f868173001c165971d094a22ec40a88b9252a22f440780352dc605ac05c8f09062e3424b93823f1d9902e63d78007054a0614b8e80492b1a02e415581b706260924112814705d1045e3d78021800e045c9a28411061e008218cd1b11f52382c0c6818b217a08fc88d43179d423c2476f80352ce50c3e08b87850e6d04be1528cea822f001c097830f022e61fc099412f800e0c3c14f86691afa1e9465882012e2e04ba187c30f053e001c33487010b761ce42ca859306960d245e2430f800e0a9420886691afa1e9496e8cb085ff42242bb908085f300b41ed42f5805600dc782417182e2344a179ce1b1a6a5c9c6ce42d9a44a15e49154021ae2e162c01042cb8afa15ec8e341af95de2c141718af8833306640d78dd121a10ad623398ec836745640d9427d88e6307a13dc47d071509c62458d2e84bf00acc204247b2da5022121c097226906ce0d98c56803350dc00c4229812e19ea113c5ab2b15086e01b83ad23c507861a181dc835f06640c58dd1213506667de8f7503123e220c8d2031f8e46b4aaa90da8303659486a417baeb2153a097ccdb025e33720b8c031007600dc74d416f9e1652047d7414fa36215e48d9413d827a15e42be917a827b463c2bd917882672c9c59587b1165104be3d88cde822f2ca459387bf1609041e5e88b9d05c62eba082cb0b020a2c2458340a78e4604f2039cafb2f8e159412140719f960e447e6406f8f3a161c3f9402199be336c3dc8cae801f3fe402e91dc800f008431b81af000e003c037807130320aa4bed8117036a30343c480eb23de1a740538273060611340578c43188a1ed43d88c2d02e23102038c00f004201bc719800708ee4794038981905525f6c86694dd254a041c8f7859b0eba467c8f385790e7501be00384770c6e548403982f300de06441508c1e80df001c0398637092606bc03740a7879a0f2c1bb931a80e7001c23b9521001e01c415497db032239040834071835e003c79080070552606400781af029e0c0c31b807302660e6c00b802f05120e3405396bf101a210444d8071223646c467b90bc80e300bc4d880712441029e8329061201240fc1da901a80e7067c0034071805e) (ReplayFast.packedGroup 6 0x11c0bd40bbad823c0a05cd721117213cc23f8243016a4a542bb8273017216e432182b509260c0c1298049189a311c50180bb172a0aac3258697065e1f2c627432fafc64772181c34f1e190ad601681b11e0508a62dc82271649082e2499872840358c40bcc179235d07ce20f8229295105e6c5a82a7000900962d58b10800b009400282b902f207cc0fbc02d1f4d07ce23f802d06e2468a0bcc025057200141b7847f006e00b41b99302804b00947e4410b84524e7a012d213235e0ae42798293126a20649668005083e191404a8813103a042c1818629102e22740bc81f3052624d43228813252a00dc82f873f00aa4a8415581b7004a082a0f9d04f219a56ac05b83ba82f346bc002982507e1042e27997eb282e22da002c0052c6205e2002c2b502f20ae423f83631f5a15dc2799721117622e49bd88570522042c7ad82431f6a596424986430b723ec49b781f304aa2c940028cd70cae06f4197820103ee1d747c3832587320f22085c2911f5a5c8445c88b311764dec279857700be11fc24a810b1f6a56249b7844701ca0d0cadd42cb944a288c96842b582f20ae423f8479064a609416582b5331e0754753432582f20ae419280e312f625f41b18fad1eb63a8414882531afe0124bf18e392ed218a47d882ab28f63ed21b1c2b905ea05e2192c47f092a019417a8fb71f5a3a8414882530aee13ccb9088c111724e8445982f105d60fd4155940506d206dc2a997230f1a311c3f9861f04e50bd623f926f0aee46ea15ad721117222cc4bd841f1afe18a42bb847f30d20d8c58f84f30926174ca358691056a1e343eb87cb0f9e154c5828b292c722c9a165c47f05b105e67e482b905ea05e42d582910ff905e623c8fa9236213ccbba8813064a40fc2468243016e46e488d96590c8651ac8da82cb2776083c155817900490c967d49775102602541c896592372035419243918b7246d42d180d516490d0e2e084d306850c0e0c69555097a52fa17ac2b9060646bc32282f486070c0c13985b9071660942d58aec87170d3c8da42f59f920bd4b83881b10264e8448a92951e42417c190848d325650321c4c02d23ed0e1e3f994f107e6081a1c2d2691ffa3d4cb9c909286ef00b48f843738aee47c21b8c57724dd0dbe0168fba868f11fc1a34369ad6e627ca024247ad4e1d7412343639fae3f7c3158d7e86b716240d68415011a37ecbc1820c824f53b41e4411f896a047c093408d8b121e0404642e3981e316c1718c5e869f168cb704349a4423f2c68792248687122c45988b50aa2526cc94433190264a5440d891527420c8208fd2ff023d0c96315897d2b05059e2c481ad082a1e0409b820d0fea0e240b343219c7e390c82f823324350c3e830981124490c3624198028573461415c9215061a0c3c92f91d306423d12187c30d05724854187963123a10c3e12a830e861b0ae4192924501b616e41868b250b464742192c2b9064a3fbc92f953b23a50c9690a82b90b720b9692185a3164a035483782e502b63eba190c6450062338c842430f8b7209cc1e3430d8b566262172c94523790b2e14982552c2d0ae68c292450596485415c8f2f257e46f215cc2e505710bce331824905620a4c486859b0c461704c198911122e205441493a885d33ebc3228f6485cb596483792471cd646f4170c2910b560c82067c03f088e033c96a40bd902602f49d08915072509ee01691a504f63efc16cc03726250b2e32291bc857300b48f94233852618ac158848f121a198c95a9393273e5694bbd867d04664c9c02883e329cd0aa62498045061908a6414822884e300dc149985d2e0d08b628b9370826732c4100813283ab00c46d1416f918222e448a88b304e105ae23f927280a71254032878f08fe15ec45c82a92e4a22cc15585c1280a155422240219c8e0084425816b0042014c8d9921f226e505490f80070f5e59fc7e68037031607bc8bd863d053e0a1c3d5816f051e028c5d08c75103206943d992cd257a43820b7c29f2cfe3f340c581ef22f60a3c5d098df034a4382029c16b004259fc7ec80212cfe05ac003805302de07540fec48107f507563d7800724ae454c2be84f90316655488081a50b162f820b7d71d23aa0b2c8e391212b425c9c0c588bb218620540d2816f01aa2b8a029c02102d6014c24081ef231e459409e9115006e0ae20b5ce4703fa07540b580212cfe1ebc038878f045907f60b581fd00421e3c3d780070c7a0a7c14387ab051e31d2116c0070c7a0a7c14387ab05d107f60ea802103de45da0eac0210f5e001c0fe87ab30fe4d14bdb822d03aa5014b31844b199e33443df8cac85531254032857b09161e3c46088b92e4a245445985c11ab2111422c834e83fb0aa40b5857b0f1e337c595820103da07f40fb8c0b16fe2fb409687890f1e1ebc6748cb12a9e0d6c65042a98f5e001c198830f02d508b606a87ab2f6e0754cbe416b829a014c01080072cfe11fc2bd926f1fbd014e010800703de462a010c05302d6001c915802122f6418c8d9822d1f9a54e4c0c8e4701b6438490f8f252952208444d8324845b014c0b587af1c96001c915802122f6418c1588e4923663934727828f302224d4128881b1026391c07d829f27424a54948921f226e316c17692b5282a062cbdb83f700125e5c63a8175110e5a120b5c053004208b416c816b1c8e)) (q (ReplayFast.packedGroup 6 0xa340e041e3897a063401b80a326ce20642cd92cd29c104e60ee813901aa0d6c90e4139a35e077409c8228823f016406a804102be3404a13830908925e7c24a964b26d25a1c11d81d106f2103497281e30246047cca59275088908a69099133242e062c1478300827303540e5986726d21324224813883bb001490e917703ba08a482f85890efa65b4121921505621624239877d0d7e09bc89942438b1211cc3be86bf000e48ac8dc8e5b227a2cbc0c2845e8453053482f9215056208a4121426faeea4a5caa44243a42644cc147834c8453391472080fa83bb417c00381af243507063bf8b30835f0ac49dd9216833700dc03b81af0382440c92c90892eea066c0c684bd2aaa204c40b821f252a20c413741c1883e120404a9775033649bc40d881304a2092c2bb8915252a3a2c84092b52b4a0ac402881c10a8615240ddc88110f61a0447c8c1c835f497493299652215066e240926f30220bfa0bccfd502b63db20b3cfe51ece1b7c7c841538d0219fc1a2858f11ea17320a1c29f1ad619a209bd069227a489405b922a826b028c96b82e6823300b48d291a31a4642ea089c28f0f25036e3be84730e2e054c3934081a2be4e7c81f4079a5360282022ceff22fe37cc6fb80b1019245a2002c045000a4622022c2b9000a4634022807922c245dc04080db22ee460c23a8ced0552462a06dd1611dee00c408096d8810303d48bb4079854e01160028f9d0102011400286e3231a01e408c808d1bf61c0c3c084150b121fc431381ad01c6036c1ad8167041204dc1a0819b259e1cd4261961129be55c447d931680f3011403c82b9000a460c08981198c8a4582089d1610aee11fc01b8ef720624e0cccf96d8810301e400280f4808b0ae403c8005231a3e7437180450b1210543c087f10c4e0fa40468dfb01ea044c06a835b2cb20202089c703096e06b408987ad01ca5e541e7828d2d8e4582089c04102be081c1f981132b7e050c0724113af2a1cf44309388808b03d48b0847f3006044cc7c8044822711fcc01841f012a13cc2bb92d1007103de0d2820c81eb00b48b7407d805a45bc8c3965931f2462a03cc00522ed01168c89659232900e6230918a800b00e48e0800501ea628c03e800501ea11d403c8039005a0114789904d235a0a4407b40458b121e0420a87f108ea0f9c0d5829d008a53b4b5e40f7865e094c0dd976923c103d601c8fab05720d1c03e40db835a16243c08415041204dc3f883f303b903069d08915252a08ca05ed79f1c0501e60028079074601e403e8039000a0ae406a897b12fa54fc9e080811f6e44a48f0977509fa0302040c1ad0b121e0420a808d26161fc419c812680f308a403e8039000a0ae4016847f00f2020405e8fb7225241348f0977509fa090c40940bd835a16246fd8781082a023438187f129da0f24035837d040e0fccbe396110e7a140c1f3845d01ca4682040c079052211fcc1d80db1c5a3edc82691e12eea02f4b3d4079852200b407b80f5035a16246fd8781082a023409a870332da1fc43cf807927121cf4b2c91a080f3082410392df00f24a4c04082ce81ef036c07ad04d2c263eda06dc505035a1e0420a808d2cd205e2054d44b1f5203542c481ad082a4c2c10490bd036e072ca3b911a80fb46bc01cc1af084e036c0d780f5005a0ae4002803900fa11d40548f53242254a40dd926a8153036c15c8005035e03d403e8039005a02a467e8589007a34840d594af08fe4f346d184b70b36595c29b85030a021de41bd86e6815333f478e407d8572001406d81af01ea00e49298589304a191401694af01ee06b46fd8781082a023403e834132da1afc09b820d0e6a537c0b3957108ba0d840898445023202a207bcf1d06be3f0a01cc2cb01ee3d4c01c926881ef11d423f80f7060600c4a948ce30552499a181d3851e950b2e3228385304a0d6a07ac1af01ea109a15ac0370517630468940f58572001406d81af01e903de0169385241903d692982b5289611fc1c484472cb23f7492880f52eea0a2c158845d1036204cba28915252a1704ad285490d0103d62c4944b1fba494414797750562206c40993a1252a0bb4ad2954907ea06dc8a380f701ea581215ac47f270a492a0ddc4930ba6190c0dd4229807e5de40024201805a3d720d8c2f324a906beb1880da80fb06b42c48415041204dc10681dd00fa65240d7417b805a4e14c808fe131f249520bcc3390649036e90c98b5243a0014a258fc9006e0a44c6140cfa8963f2205dc5ab0b72512c1488dfb011a12dc9b88fcf19ca0d3a002c0052382001491e82b901760014067864520e606c479940cf82f20ae405d800501b60e24067805f088e4d942648359163505e600282b9017611ac7ee40cf886e492a05dd219000b080400291ba817300b48d04005857213cc0bc857704020014b9088c111724e8405c80bb019e05ec11480d1313a592c4be897b05564b449db8f1084533adc148825305d60aaca3e904b053a0b2a0bdc02d207a4fdc068989d223225f4c3091aa819f09cc2dc830304a62bbc62680d11f6502ee01684f30aee036c4be897b25a202ec0bd80cf2cb2412a0bdd1ab2cca40f205dc0db045102e60bc82b92e4222f4407802d0402001415380bb05725c8445c84f308fe090c45992950172470c279857708fe190ca3d85d309260aac34885d50f1a) (q (ReplayFast.packedGroup 6 0x417c003813b006a5dd44098817252a22740408365086104ee00397751036204c42d929501024e7c95a91e90016396203cc0b700ae1dfc2c384150fe21e84003954102be069407b8207036e15942b38079020f017c21f8445010a5e040834079a3c6417c1478078823f139426f85d10bae10340c781f88177437425e91ae814747943c9906080af45dc02b8fc88143105407b4057a43a486405b954120be02dc02b80a101460a4c0bc921b121a198c2cd82492802374405d90df1bf612dcb6390bc817701040af8d15069202ec1c540efa27a4bec87340a3aa82417c0bc818b280244f448685ab2235028614995410146500405090611bf612dcb63903e8143105414985872a8202840c28dd101de1e043f8878d023e057cbd181b70276123c9c989152cf504ee14998c5237103be912815723c9028620a82930b0e0284077815700f248940db84ff07d237ec0d697a3027615aa0bcc2932a820cc405040ef90264a5440d891527420702051d54101de028c0c6818b06d64022077c4150b0e028c0c59401227a055c89540a38b0e5504a008293014210540778179014606dc0af8240810346e4040919e838347b47188e35046503c602080f080af02dc02b9659082a52343ae9219242e46bc2d0827080af48640e0805723c50706aa0905e81ef057c07b40578f3a161c244864303e2015a0abc2b10c5601549cf974910421e349bd8e1d0fe1042ea00913e8147042c051967110264a540ab80ef903624542b88813012a5a9c3ae87f10f1a4e4c82784872035028e0198095246647b4834913d0526028c210848909f203bc6b888128217427487390cd2012439427c8421021506feb388813252a4a44a63913d2b4a406a0c9d13d2256406c3c9911a82f347b403c906882af419c9cf91ea81df525c4099295006602548f69069227a108402a80ee823f439c86690090f2642f2077d603050102de002950d016d036e0168fc4818f00b48fc40b7816e3e7406d80b7000a031c32494af035a351c5978fe0818f02dc7d580b71fb202dc0028007018e1b6406d80ef02133f5c7bc85771b7103be32494af01de06ec27680d502be509c13680591a8e06fa077c649295e351c7b08fd71fbe0ac49ae80fb1f19036e05b8f9d016e3eac06380b7000a001c06d80ef01aa0d6c7f040ef9fb23f847eb811f2e425a5c7bc40db816e031c002800701de036c0848fed02b63d92084c77d08e6162435f8f611fbe3e3415897a52c31036e05b8fd9000a02dc063800701b503be0bc8ff881b71b647f08f611fae3f7c158827726ba00047c68d1301de0caa063cfc9016f001406380b70212055c8c691610c9252bc0c985890386061406d828d0c7a09f20c9c193230906fe960988483271924a5781bb00b203546f1918332ca42bc0af98b1284d055e0028649018e52bc05b8109037600b48d080c7000a02dc0848157005a1924a5781bb1c6e07048fd4157805a1924a578193005a1924a5781bb02ae47ea0ddc05901aa111cbcf98928327016406a8e6f23e6111cc49415788fe00dc016800702ae078cc5b8da3051a166c63b41579a02111c8f8828f0435042605b810902ae463406a835a82af0014063800702ae5c741e84157818e00140038157090211fca9d926082af00140848037018e368c1619524821302dc0638005000e04248c6811f22c204668c28037314210b444e88bd2306462c2bb9714821303540038193023e13240ab971d02322c6c24a93dd006a1854b71877f02122ca20abc15703d9064eb8b821882af0354c26964b055611ac9dd923a816f001406380b7032646342c49161000e099423f81568327031c0028649295e02dc0c981bb1c2607048e241bb800a1924a5781bb1cde070492441bb800a11fc03b841f0bce00b404a800703d641dc92a8e8105620a3cbba926f3022206c409825104964e8448a929505da56941ea85430a9206fc0dd41eb8c9252bc2c481ad0385064e0638005016e001c0c9800503d608a2132c1570487120c6c74229a0de492424181c483d7001423f800703ba0714045924e838b16240ab40b7800a02dc8c29161006e1924a578de3230640c407d9939222505d68c180372dc65b3c21d40b7818e001400380b703d646f42f3802d00ee48e4736906f248e120c158828f2eea49bcc08881b1026094412593a1122a4a5494882ed2b4a4ad41ea800900a25e5c440894910a623e40e284f90316605c0ba86312f32173434041c9805a47cc83781c9248d07ae0f591bc83db48e4a4790ec83d7490c0459246816f031c05b82f4832741048df98eb238502de0638005000e064c05b8649295e11ac8368e6921d60a3caa680fb228102de0af8041005a02dc235906d23e20726c0882491a2902de0af8041005a39fc83a91f9247e3454bba8265102602dc8a4986710c207340e483788327064c06341e3a1e6659491f419388d604e6227906c81df057c02080f900da619c0c993e501de218468d95472f2a5d3409c8b1d15ba2c9c3978b2483bb41d40ad924c827307ac0f68386818f45dc09c80c7000a48742c4877d32da39040e0c1ad165d031e90a91af02720774002921d00b203540039213243613cc0e091330452437414784f3083e51dc68581b70c52031c22e81e284533904722805901aa057c68098b3284d07060e5986727ba437422e846903c6) (ReplayFast.packedGroup 6 0x55048c240ef890611fc7b24057854e03bc8c480ef22c203bc7ce94e500ae03bc2d58337113a22f4b68903081df03bc02b80031fba47041c494e5021a41cc241926f0906111cb2c857b24a2491414797750562124440d811fae8a4e8448a85c105da1eec340410da0e6042e0ad924a81df042c7d5810b00ae000c077811f021a111c8209541073a06ea09dc48124dd047e05c9659088e0bcc8e140ef80ae042c00180ef07c216e40b582e481df03bc02b410f805a574c8d3410d805a40f4aa0803526aa4692051cd410145042eb188056820f05bc25240f1805a08da063d6d120ad02de2d5928c813b00dc6fa408f877e048c384883c80af0a9c90c8ebd1f91000e15380028073407480584152c01000e02b80b7000600e4042cfe1000e550483b918d24aa5b44158828f28cd01e610f98fa807300e402b8003000e02dcaa080f509223e74191918b2c3222ec40a889b206201e4c5096a5215259c48b14079a5f65b4445d881522c2460cb369112807302dc02b80030c9252bc01c8079010a55047d584031ec1021605b800300ae1924a57803900f2001c042407980be1244053858700f10216aa080852082161cb6888bb102a470c158827728ce0004146809d030a1dfc20a83cf2f2a1fd2042d541006e023c83a8481010a62da047c483006e634c042cda3051a166cb7e403980ae00b47dd8057000602dcaa08039005a001c828802d2da2031c45d82b104ee2054c729467000202740db828d030a05fc69981988073015c05b85870006001caa0815f25f600e406382b12c3209dcc7288bb000206dc40a809d030a5a8201cc02d207a416c80c8c552c32414cb4e88ba800702148c480850006015c05b8f9d0072462cc7c9160807303d4aa08673206242bc8b0998d0071023627c80e7298e33dc292810d021e10141b388871072597a042c057016e02340428fdd23825504839925309060ad491e40858006015c05b9541011e3f841498085219603c48264085810a41da047c0b700ae000c0478fab2a8202ee7b0848306de35047bc98531fb65964051c2e11fbd023e02b80b7011a000c08382932a82251449a881b0ae2023c27f80a30922554c042849100be161caa08d7320e2111c07296590882139483a85d7048d028e01693e305b1023e05d8377088e596483682f3247d0236001808d23823f74a4790f0811b000c02b80b72a82023c7f0802d011a4714016806d128a028cc808447036241da047c0b70006015caa0808f1f563d847bc84831671023e20a80b70b0e015caa0808f020f0a4caa090bf208203c601998d2811f023c2488293126a206c40993a1122a4a54051844701ca5964ba284e509be175c2e880f1063a33d46b982331cf503c6c6c8f288147251487782272aa9023e01691a1005a433c2d595548013073c3194003816e000c8c680572a8200240478fa322d240e48c9803709060a2a047cf9d02be161c0d28415040e07640e998d91bbe023c24895bf12720286ae99166811f00b449c915c8013144c0af8587034a105410381d903a663646ef80412a82002407a406f881e10241b0400380ae02dc001808f24a65504037808f8b0e0282046cfc720ba46b4042c48305b1000e001925300ae000c05b954100df01bc241907680df4714036817a8007015c05b800300de3f742c3841531b20e240af81a5040e076419681d3092256fc29f923d0f0237ec046948d096e5e54b95828d2d8e47641f298eb23bd01beaa0808500de58c47ad406f8b0e1054c6c954102be069410381b701e2076419681d3092256fc02f8041090601bc3c08dfb011a52343f884b7098a339439e8565011e0d2c22294eb05b60d3c7d8406f8b0e63640af820703b20cb40e984912b7e028c7d68fe500de2504c7140f1805a3ef47ae8fa71bf6120c215408582be161c0d28415040e07640e998d9065a55041498085092256fc07780f11bf612dcb63904081e3410c4a2907a81df0a4cb094085852600b4aa0808520a640f4bfd8dfa810b0a4c0af8587034a105410381b7005a120cb3d891523e203c43c087f10f1a4e4cb1891aa800702dc02b80031fba144c0af8587034a105410381d931b20cb497d95410712124405187f300de159440081068007144c05b815f0b0e069420a820703b2074cc6c832d0082015caa0800306de002602f8491014656fc3fa87f300de1dec2b2883d088a0efc1d585bf2f020a0a001c513016e057c2c381a5082a081c0ec98d9065a0104aa082930006017c24880a30fea1fcc037877b0aca20f421f8445077e0214bc082e280070a4c02b815f016e161c0d28415040e06dc01692fb2a8244b40c5964d0006002482884832ad902ee4a2923a810300b480c8db5223244bc170913080af0a9c02b917680f3111c072811f2e89015e7e48057016e356c03c8057016e0204913818b021502063bf8587082a1fc43d087f5030a0cf4cb680812802374405d80a3892201040af820703a656fcbca81230e0620f2040d5412802001c6e88081051e028a05dc3b321bd028e0c9818b014646c2040d225031603ba03cc057016e356c90e8079016e015c04092132a82001c2c3877f32da10543fa87f1280212443cd8649017642f4a57911b2ce206fc14f8813036e19a4bda92910e0215ac67b84df071a4d640a140bb8efe02ecbcd94d48103001c90d86c12a82)))) (q (q (ReplayFast.packedGroup 6 0x24aa08645000e01bc02886d9000601e405b86a9010204247f9971b1ef902067f8993d1f0501e600495410c8a001c03780510db21124680807182123f62028c0092a8201bc00180a500a206ec24a93dd08d6030c921405180de000c01680090c8a001caa088b100a202dc35490cf005a12f4b9393f50afa482a028c00900de0af4aa08645000e22c49c2802d03024812004c0091f56002482080ab00dd002600480511fad01a62bd810680a30024836806f0006020403c86a9010a179c016800900e201a41bb8051247e124408f405180ee023414782b1090600dc01689351ca6206c409857b2742245494a8e8525b60bb4bbd92b504960fdc3dd805102a5023618b925680f30214004906d006e399c731923d00f248fa042c08100de00b4004965923e102060378139001300240378081000e01c40018085011a1aa47b0808d088e1cc47bc8fe11fbe15f4b0782b1117605bc46b8fd930be50047c6408d814602347ab40a38e622ce2046c15b1efd0216004836f00dd0206004807100de02ec7ee405781463f72004c0570006002435480070bce01bc016807100d215f404084bd02490206b7d926e80d3001c038806f010a066a004c05700de00dc20f80090102596483990750526027c240881b10264c0c2b88068810300240bc806e80f30a4c060809e801301bc2418057000601c4052800900be596422386b7082a01e4b9395552ce212f42ba85770b36205c41894ff0992020424880e5014e5d1426f84e50c02175c2e8876f0fde1e6c3d086e706c20cd43894081a48e491473680c080f3596487898f921e5002601b802d00da0a3c18a89351ca6204c40b88190aea15dc9488831259a01e43518113031a12f4090808d01020024ab99814811b12f40c6803701190486016827b240d044e01690d931f2435a03cc1910b56484202bc06f00e2015c00381dd09024e14a4790ee80af015c20e907080e301c40d2806f000600b403c8fbd013a3d8c24193851fc901e6037802d00e20694001807923e202760af804100be027203cc07100de01e400380ab20fe022c83d4079927248f2038c1a502be0104037800300e20dbc02f8079013b05ec2238605024101e603780710006027400387311ec206940a1971f0946579c398815f0866044c0db82070b0e4e1403c4113ab4a077204ec071034a057c020806f000604dc04e811300be05ec22395f502435d142218491027e12d43618120826f5b7412284832c623da2089c02d1f8634dc7ae82e11f89027601696590d463f0c7ae8fc7090616ac148890680e301bc0168003013a001c08986a900e204dc828407182be01040bd84470c0a01c209bc31523f5044e003828f02250276037809d00061ad40af8041026e05ec22395f500e35d142488070826f24e41c4409d800601bc04e805720e22514839409d805a01b42f396590d46640404e838880af120c01b810b0526015a089c037316e077203ccfed02ce3fda038c46b0391015e02b930280df0a9c8d7800302761ebc0a180a500de191406a80592a8202dc03c8f771a7e3f2c7e6807109e60b4431e829f059a4a4cbbb801705120e341cc8f8b127a521a05bc05901aa01040af977680f30a7c06a95410f5e5c5c2c5828f15e101be7e480b7000e00dc001813b0f5e050c037922520c20c3c0899775065209244098817243e05ec94a8831113a500436090df256a10c46e8807880df0a3c82f893510324b3405b800302761ebc0a180a502ea111c09b817b09921b049b8859b06a205fc24880e52e8a139430085d700de000c3d78143088e001c14f815718e631743df87c30a4e076c0c6909c82ff1ebc2c59717053e31c20bdc04102be345209bc44700be24d440d93a11026092430282eb088604dc26f84e50be105d6003817a82af34cc1e28213039a119cbc09744826f001c15582b1042604da05bd213051e04ec90c8763016d050e35d80070d7104ee09d91ae8183206c06088128277000c09d814302ae19120a1cfc9051e000c09d8143029a055e354921c829b24d44099295103624549d083212431050e351921c82773f24a9d9216826704cc834904f04724192099c14331d6055a02bc5ab045a4a32001c13b00ae000c01084910646015ca8681331f3a04cc8b0813300061ebc02b8021029a026caa091832062120cb938175215d05368bb81338276015c001802109220c8c02b950d0006053409d80570042001c0bf9541031e3d847d58fd70562120432494af00be1244053857d2b4222ec46088b911ae245494a95a5036e056c7ed844701ca34cc14f974509ca3e342e085d709f2617c340806f1ef21e34020815f034a345410381830c1204ca0c7c4812a82063c18c906c831f063c18a91ba831f124418a811f806e0ac4240815b051e093cbba923b1036111c08f417faa8241d47ef8315247d053602b950d1f92053409d800300ae0084aa0817f088e015c147829f18d505fe7e481af20bd05360a68056827704ec07a813b22ed05e601690508277015c00180211ab6015ca868179005a000c02b80212a82001c0bf8f5d20a6416c2be813a82ff05e401680ab1f7505e602b80030042001caa0817920be05ee90d8fc92eea204c94a939f23c505e6a86805682d718f414f9560822746c48f281132449055e0a1953b2371050e8da91e9022648ba086c57b2062) (q (ReplayFast.packedGroup 6 0x3540109925238903560168adb234102ee20880ba819f33147d540c7805a3f0a062cfd930d63e3202dd91300b5030e14a950481832b6c7b440bd89220c8c7ee40bb852e079a05bd4ed2c9e1dfc1e540aba5225ffa004c00922c102a67d280531f3d027e40e809e814b5c848c240a3a29605840ac9428813f52047ce405989060162040c1cb010102760168f148133001c799408d800e3cd200ec3990c7a0f14699828908ce08ac00e9574810f5c8446088b9122a22cc02d84d300fd0216bf18fc081030afc65e801d018901fe23f8577306901c6003914680df409c003902480133c1c037800901a6067c06f8205281e0a8c0d48267002e589423191c100fe01c40248b3e80ff18ac240895d2082012414282ab0baa20841ae911c80e3405c0c4900480df470c159800880a35f8c8df4047832a52f2004cfab1e0e1b8c0238051198a01bc3558411208201c4bd8800911724a54ac682ab04264472004d5a100fe1dfc004911c80ff38bc07d912880e3104435582a50056204c40b9295101e5634155831304925afa037ce972f6259c403797e31c46448c11f90c480df35940984051805a4684023805100af001c8e1405180a25ccc8e1405180a2477c82491d904b26084abc818b2249014614a961f103615c497c845709060d4c8234047808e015c016961911762054bd8807f00a1015e016946f1b0e46a2023c6e3005a02f406c8057277a0034a0d9271008e469423791a680af00b4a3791aa80a351bc88c403b88ee0a7c31e83830cde1dfc0a140238f5e001635180048013065c14f957a800700b47de400180024584037805701aa4164037800700ae55040008003014a014401181bb00120204042402380a201bc02b9541016a0004001985700e202dc354918d021a127c45d8815113642bc01d96cd096e62847ce82ad0f1206b4011808680e30144037800700ae550400084491a0201c4042c1191f3901c6004805680df015ca72806e80af01bc15380011f3a01c404280570006023403880851ab61e24000805700a2000c354918d000e00dc03482f91be2129a042c0011f3a000402b807100a2000c354809b000e00dc8c580f509025b8c0c2809d3142460c09290ae80fb13e40c596992cd901e60de80e72d16211cabb407180a2000402b85e71f3a01f48c4405780ae00041538f9c80af015c037c00122c101a6c69952500b3120481d40578002014401b8057230e102c04c405780020144003918700ae24e40584057861a4622028c00122ed009e23f82428013000c0a18781082a37ec0d68589014a0354aa0930b041a57fc0b2978300d60b5c09387ee8003014400080090006029402c8057005a014400082d101aa002400180a5004e0ee414f860f0c220b340488e37252501660dd80710285015e028800105a203540048003014a009c1dc829f0c1e184416680911c8a4a4a013c05100020164013800880a3000406a8059274a000c05294e50d6a1adc0dd80b90012512ca7282fd2a8202a48d9400180060024a25800100a2015c034806f011a000c004944b0002014402b806900de111c02f80a50d6e16240d683e91bf610543c080a701ca5d1425786010c0a175c3f7817b099a1c441e4839529da4a4c2b2820680df000c004944b0002014402b8069028601c435a4069805a3e9c81e91ab1bfa3804701806f31d601e48d3405780a200040048003010a015c04f80a328963d8422386a915b6512c3988fdf05623f840348fd8814700240008051010a015c051809f80120004028808500ae512c0788079005a34ea02bd44b00ae3d82042c0090006021404f808d0012021404f80a380be009e00180270285027e0428051005a00040048003013e1aa46ad80791c7635a41478400813f0a3c0168037013e205c40a889d1176533c06340858002002400186b7006e0a3c04f8817113a5f646fd405180020024a25800300a238147048fa9207e46e4147806f010a02347058078810b11cc81f82b1091e050c8da85890efa095435f82612b86446c02a96d315b6467a037d1c101825dd2028c009019e000c037800900020144042808d888e1e240d683b90c2216cc2fc817b08865d149828d84810b417c001806f0012000402886a91ab601e472e8e4f06523982028d44b00a2053203ccd5b093a0062037c0010012512c00181430d6a01e47af8fd3289601c40374079826601c602f802788e61df42c481ad07720a7c1f38dfb082a0c1cb6d8501079e133408e81150082009a037cfcf256e3ee2000c06f00e20004b2c80b880030024a25806f1f56000c004800700de01c4a2581430b120bf48e0810f0552410424181ad082a634c4358001062222e40af8dea80e346bc037c0092896001c03780712cb258c4042828f00f102167b4815b1fe901e60858fb30ff901c6037802d000e58c48fb406f8012001c90c944b12723f22028c291051e3f42004c2a700de000c052800901aa01440388fad005a468cb2581bb05564eec8e4407180a2002406a8003014a01c4b2581bb05563eac9dd91be80e3014403781f700de00240289541005a11ac8d24051801255040378645000e0144a3283fb1fad01460048645000e5504037800300a21b6403c8071010303549b481d100b2125405281bb2c965e7caa0804102be5ca411d98dd01025d7c22240818bbe1b3c0d2883c80f3) (ReplayFast.packedGroup 6 0xc0128007006260fcbb084b700b2344a028c0070006462c012858509fe11cc016800300122b6c7cc8045a8ea31b2021c0310f06039c0de8821124224ccb5c4025810a00940018009008601ec04080452331010e012805100060024018841f000e028cb3f98190086025c0248083011e53dc44c88a3113a4a540be8811117a51cc2ea95652d7e5c8411883df029605246f68876811f42cc6cc8d950191020e051847b167242ca021d035327a400a012c051000600240418043004a03d2021c645090640c2012c09b0c8a00c48189189013e00c474e9187009237846ee92fb222600948c681b9311d00960d180430ba6161c3ce84150d4624ac9dc8025291a079404780b28137462c676918881070144003802d00060024018809b00b20a84041809fb142344a04dd70122dd01ee241847f023501460018f9d0006460c03d8003001200c402880a51176226c080842e80a3000c004803100f601442c5918d027a001c05180f509424e0cb71918523160a340c2878f00a6593c0718b2280f7000c7ce800300a2026c004918300f6120cc3e800707d901eea4784a1117642bc40a92fb2f62444a028c07b00060024028800701463e7404f91828147120423f919a813f00c48c285772db24e0c2cd828d18ee10dc8c3405180063e7403d8051005a001c00180090dc6028c8b891953176120404f98a102e1027e20a858703ae15b404f40a380a2000c004948f01ea62ec20a858703ae15b437190af013f069405140858006460a028c07b00060024071805120623e7403b9183230a3784064407b8006002403d8415010a464c7d180b11bee37cc8cc97212bce040a042c645206200c42418ced1d3a462c011918680f7002400198250c8a01462c38415206200940c281a531425c3c04f88a2804b0824083820c801f16e422980248007003c069800f0006002403d8327000e51bc042802d042a11348fc80071202014406c82bf05360b3406b8af70bc602bc58b8b12810b001ca3780db064e51bc10a844d000e085404282bf05360b3434180d70bc602bc20f8fe11fb21d5c3c788b91912333433a80c4810b0364356835a80f7003c00486e328de0e24a378085127203fc03d4085843a24e4078407b9fbe3eec17b8fda808f0364065400f80065164004800f008e0b4c003802700ba16940ea40518d5a0712023cf61001e000c004804700a20124077845300f65f840ea84a30492166c45c92950baa0aac2398007053618f4a8d866f0b7e5eec61e8fda80f711cc07240518d5600847f086ab3249011e00480470062043c7ee40478012360c1b797331fbd003e0018009001e0b4c0238473000e00b427f858528ea22ecb0c8adb20b5011e24182d308e613fc2c2947524d9003e0078003008e03041004047801e000c023805080e3001c7ef4051805a02f40424047801e000c0048047018e1aac239848300622ccc93e4047817a000a007c009006224e40878009127200b40238f5d001e5ccc7b54047801224e4018810f0012003c0248483012e00b449c8031083e16ac9658c3100f622641268257252a05f4a3985d5025a0f7c15b8863105e34e4b998d56801f33b400440038006034c007403988a6132465b400f80a2001c33980030012030c038800f325e403ca7b889d01be22f4b90988f210a424c0798d0300dd003e004800300a2030c03880fb01be011c01880390afa003a01cc03920ed03eec97800280e3030c0288003001203ecc9780df008e001c03880f321e103ee07d800881870144004906d000e03ec91e405180a2000c00480c3021a41d2089cced20e50436c978031090250bc68940c38006002407d80310532030c422842d040a0d62084d4f721e503ee42292ca80a300240288002810316ac0ea405180a2081483e82990062030c42290f9198210b2028cced2596211483f400380120144003800301fe0b4a001c05101fe000a007c5ab15bd000e02880070012003c001808102123da2040c08101de00c474e8fed0b565b62040c02d2e663d7469c8d3701923efa001c0ef00a2001c0048031000602047f3400f80a2002407d810d000e3f74003803105be5b74217889d117a623c7b6991d001d043e7ed991d1ec1043601680512e663eea07dc051000e00240188f6300063f9c24180819d3a5ccc7f2405181f60144004810d021e044c0408215005a00c408a946f241e08d49044115afce47e2040c02d01b251bcb0c88bb102a5ec4040912c8227043c01691f72fce646408988bb102a5ec48a34113ae424912087d23d005a6434016946f042a022c8ff410d9fbe03ec0288fdd001200b410a946f01163f0207dc00901f6043491190748207120c0188d132fc20d5cba882c50aea040c89d410d9fbe03ee00480fb0217022c02e40fb801203ec7eb41099aa2354c0648fee81f712047b080311a8235140648fd90092025c20f84a31b465f841ab88bb117203f412b824d042e226c94a87f701f651cc2ea80e9333a07ea083c1b7028e5ae207dcf7925f63e32078c02d19da3f12028c009127233b47ef4009a2c23c1c028800928b246ea061c04301be612a028c05101fe41040288fab000e030c8e0405180a251bc05c40e58efa1ab409740d58d56104415281ad02521e2413483cf03664c6a067c1ad082216141104051819e014482040cf8012470c8dd80cf0d56))) (q (ReplayFast.packedGroup 6 0x77a005c02d0015003600080028017000ca258fba800b003c2c540038006001478340099fae15dc7ec4005801a002c00280030012097416e82730c9216e42298227187500360028003237d00160128029000600b48d08027001a0194105800508ea002c05694b303560a340e8822b09d2395ca3584af0eba18a434c86530aea15c411e40058006002416e800b0c92009c00680230b1600149c780d1163e18741298aea801b00ec24a802f08ea002c00680d1015a4fa4b25805b04fe08ac17d402f800600b48d08003004e003406891bb26d206dc001800b010e46f2013c02500525c0401d40058006002416e800b0c920d540029716804b000c05c80030012002c14882dd004a038c7d5825328be206c409881727424a54407977107ea41040178483009251cc6838e52804b019424a80b5004a000c004800b0c920b740258fb50416134c16a94053176007c0db82e900463e1c0138fb68097000c004800b28be544440d82ab274262ecbb8945f102a22ec32482dd0946129c23f971d1276008c3e091d6804b000c0128faa8017002c01dc0030171002e00580031e0d002e00191c1001600a60018009005e094c001973d2081002eb3f800a804b00ac00180510011002e0018009001600948e0402789fa1a32012cfab000e37e48e1400b8006009c0018fab0016000c004802b051e0092013c00723810096b8e9524801b000c8e1400b80063eac8208003001262acc5d40038016120c25188bb11364b2c00680030131003600180251e69002e0058003004e0032001c00319fa000cb18800b0052000a012cced00163ccc001800b004900a616e8426804f0b7412d4025aa520b7432281128017009c240800b004a608c014845a8017002c79680253032002c24084a31176226ca7b8ed2804b0094013c00b01190096012800b1d4900960fe800c80170094005806a804b0094013803109020162013c0252cfe009c012800b005a001c82d9201108a53dcc0c90d8804f000c00580252cfe00b401884812a52344c82984bd3032401a012c00b004a0dba005c007001611cc025803b036a0e943c4889d270e22f401384a2809759fc01dc04b001612041de81d4801700940018007001600ec03180710736005c0299819051a001c32482532fc24044a7b863d033e0a2444c80ab00dd018e01d80032a5241b400184810062344ca94803b097a01dc0019529007600947b0403bacfe012c00182dd0c9252bc24081d50b3600ec03180251fad018e001848103aa166c16e8649295e00ec01884811a260094034800300160a3401280310902344c25e9619117a203c45c88b311824e8425b81a500ca1254bcf8649295e18f414382cd289e048c19980ed272e0d84031812b00ce05141558d411a8a3f64269825327de01fc177807300e9002e0018007001601ec029802500e26064003814f108a042203dc00b000654a48368003090200c468995290016009425e8f6100ef6064805405399fa41fa025c02500e1002e00580252cfe01c2005c003004a002a01dc63d053e1254bcf847700760cfc1c1866f06f610643a884b30281002e14f96191176226c24081d50b3659fc03b800b1fc6014c7f58c7729263f92005d619117a203c46093a11176215c24080311a26075425e825327de01d4178800b00960db40a882c1044501deb0c88c127420194a5640699ef212f47eb402580060094034806b805a001c8fc402580060a3c03580252b9611fc0038adb248d01ae01280312c3262dc45d828d00871e2436b402580060094034800700ee0a3c91f948f1cfa097c83a402580d60094001828f000e010c9e8402580d6000cc5d82ab000e48fc147948f00ee00c400393d11026009473e929125f645240c584f904a65ff4a8f8173026a07d4039c04d011101ae00180698062014614798b68087205445d92472e4248fa012d23f291e43ca006c003001a0272009c1ad054a1e24beb93c900d655a2007c2a5016e1dfc356833b1b850036012800300121b8c021940f054606a406f826728b20814208819f0026589422e846301be01446768069001a003c352820b063609a4164930700e6080a034ceef1e7e580476d40519dda3cf4b008ed880870094001800928de010c0039733007a0b4c0288e99323a3aaa021c0031e6a0024012946f0006022c021405180ba3aa2021c05d1d49009677b80038012000c021802500f602048c44025804a13fc001800900861914371858500a2125c9e2806908ea06acc1f938705f612dc3c3863f2e1e12bc44c9453252a06dcb47903080d300240218003231224e47ce40518006002404d80438086000c003805101460094004803100b3344c0ea84b70b360f4a021c00300a200940048083000e028c20f808f0086463401084a300b23dc47ac8097009203f202cc4a3117620540ea859b0062344c25b80072cd601a40c280588087023c00380a308e616243be86bf010a3e7c7b88f5900863e12042c085030a5112047c007014603e425188b9252a023c7cf8f590f060abca39408f83aa166c0188d13096e001c034828d3039020e001808301e9021601885890efa57dc29b40838006001c8c58003000e01440518025001200c4041918d2c32344c0ea88bb015212dc2cd8815126a59ac14681852fa1020e00380a300620a2a02cc659051a03aa028c0510012) (q (ReplayFast.packedGroup 6 0x64b3f800880330064324801f8c8a016a00cc05b00ca002c0008025003e019ca899775004e205c24a889d29260064016401f80b600f40178001004a002ca898253004e1254018806b3152007a018c00d00c6016c20f80952eea204cac1863110324b340aa828f09e600dc01a818b0062000c01f937100fa1494a3b80e70b5a5cd42a38765095a5fda018d77510364e840069771006e00d407c82532a3e5ff40fa804d00e900be005805b000200940eb951304a6009cc5494048047016c008c011000e0192008c93900220b7400092bf0049004600880090016008c012973307d600b2008c00700b60194008893900110046013800700ca016c00883ff00160004323802480470e7c008c00700b6019401f8939002201ec0368009005a30cc2d0800b28b200e2008c939002201ec95f800a8023008c008849700f600bcb998026805f1224a7b8899114a08bcb844023801a00441d88008802324e403d807f00a200440348c3305660112008c07b083e01fc02880570022014c279848d0096016401880490566008c0278579010200bc3c181bd2b6e208441188250c5a18bc46b880f11be36042a88553097212ec3c8880911d6223441a88cd110e0e3c67380e909b62fc4b518380810301fc0cf805080ff018c03d92bf00fd00e600185b9007101fe008800d0016608403581bd2dfd004649c807b00fe00fc323800900c611d4018841f0092025c0138493076e01ac07387832b6e339c4108629071a0044107837480ff0024b11800a80f7009402d807b1272019203dc001063e002203bc0eb04ea607203ac12d011101be940806e80e30844aa5401b883e123c04b862b00e100160d284110082038400d800501ed01ce08881e1040501c645695aa80df18f414d97e52a96527a001c0030d8101ae001913280d3000c871406780063912032c0032431018e001921480b7000c8d740598006368202bc00321c1014e00190de80a3000c7bb404f800643a2025c0031b3d011600190ac807f000c86e403d8006486a01dc003243900de0018e3e806b000c721402f80064272016c003242d009e00191e2804b000c79040218006417a00ec00324260024001905f28b200746bb800a803b000ca258f20801f13f40de80bf01ce05dc1c68d2a801b000c909400b800645da004cfc90007002c001802f0016001c006924d001a003c004801d0016001c00180612a76462a00ec00d0039003e00680090016001c0078fde80130034004814f001500360018051001a0024001806d0116132a006c00d22c1003e0058c1b00050036006800300165664004808b32e5003600180612082002601f80030002002405a800d2da222ec44d800f003b015c005400f806e533c02e400d801202d4006800f0116000c02e8000801f0084001800101c2120c012800f0b162c7c01a8e532dc60a340c2801d02be0c2c02d401d830a162c012800300020384016800b000e1d5420880b7041a2c8c9708b01003a46b2007c025006a003a012c03b2375003e00180010836002c0708483000e5b8c0c2800e8043000c00080b50216120c0058021004a129445c88b3237a4714b4581fe804b000c00080e1001615d40094021801611cc00180e5000100360018001001202d4010810b001a00d40018001090646ec9d196e32e4e062ca00909f1b6600a2006c0030002002c356841b0b0e636400640218012002c27f858515b6002c239802d008a4682006c00b0006000414d80e10c9252bca524009801a000c00580013086120c001800b00025664010804b0012014a010c00300160004acc8473004e1aac0108024804f000c00580012b32012c23980e5007a3f6408b8fe0801b0034001805f0922029c241800b00020384acc8027009610440148069007a10b444e88bd093e15d402786ad1b861dfc0d3827880a710d424f400d801a00fe0058003005f610c000400d8006002c0009599000e00347dd8fdb113e3f7a012c0e51fc10036001800b000256640fb400b800601440068003004a53941698003001a00bc06e803f005a0094005806d098247dc241803d0e8e62546d1402f80163f72012d1c10017002c49c8053004a000c820806122c1009602980251272002a012c003004a00bc00580a12cb245ac0808f40804b002c49c802f0016009400196591b52470a012c00b004a01642dc8035000646f48df822706fe03846878b25238a1a9c8e14025805e000c02f8491014e108c01280590b72002c00180e1237e089c01a961f1a1e2c94579881b1ca6470c182857105be2c0c32b87c12389016614a800a805f002c01689392341002e006802f0006000402c800b000600247d594e501de616a02cc00b00b23f62012c447082209ac070802480b7347c00140598096000ca72800b01de000c070985b0aea15ec7f081ad082237ec3c0829731724f22029c00300a30b74000404b80063eac0178000807715dc8de400b801a002c017c31f0005002e7d5800b0076000c13580e1005a00bc03484c9161a111c7dd403b9f56000c070800b2dba16e4588844900be1244053802900d22c62017c003034a00a415d945080530b7421180410035002e00580278006000416e842301c2000c000805f0922029c2c28411279206b40ae820903b24a4c9b998f2804b101cc7980928037038420898d7034a057c0ec97af0036) (ReplayFast.packedGroup 5 0xc003805b0002191400180ff00030004010400380320006011803d0002001405a801c800300140048003040a0002001c06500b6000406f82670016004c2898063000613cc00d400b8002503c00a80df04ce016c009851303d2000c03584f9003500060cf800f30320194035800b002613e4000800c801f003c03280010352067c00580230a2602d41cd801702d600fc01284c900d6094c00181891731003e00580131a1a0004012400d804a07cc02d4005800a009c008800f1ab60032007c00f00d60014012802b006e00d4009848f2ce6205400f400f800a003c01f92fb0021009e0188064800b004c02d8033000202d4112802d005e00e4013805f00ce003c01f8673000202d414d863d00e201040b482dd084603840af80290822397c00281a51aba01dc0b180cd02da01ca01cc89f005900ce01980550072532c0164039800202d41124033804e0004007805f007e019c03582dd08460384c3394692849007e0158049001e2034410984e8023009402d801f0026123c019800b00c6004401c802b001a64e4035403980ce08fa008c01100c500ce158828f0dc9004600881b7037a007c0ce806a803f003c01f4011802619cc00f8821030e0a3449c804300c9003e00785e7016a016c008805d0015004601c805b002600440248033256a37fc4108065102a0f64b35403980b6107c009848f001e00440248033012e00340c696712aaa5aac40988170b3606dc94a92912952503400582ab12720194355863d053600e4b03887100d5003e009802d001e00be6878064801f003c1558011009200bc40b880f259100be109802e801f0044009848f281a208440a800f00ca3a44008400f800e00f401d8011091e503441088152ce200b40068011091e503441188a928c601240058067004e2b6c05d81ad00c6003c035403b800e0044016803d051e312201cc0e719ee501c3fd402f9ba2607a00fd4732ca6123c92340118022016a009c023007900460128001002203e449c80e100ca007c20b8d5b0026068435680630aea01ac6e880790075007e00f826b005a1694aaa800c803f007ca47800c803f019c49c806501c2007c04898c702ca0574037401faf16535c2f3889908924a4456d81a100c654cc0354011802200f200cc0210032007c017806528b20024018c93900b500be00f801901b2019c06780d508220a943c481ad079e071c05b9795020a00ea00fc01901a60064006803d0012007c03280d9052a18ac04a8061004a0afca378047004e018c16397eb005a2414c8184130075007e00c8061007a0afc0f780d728de011c35686ab29da1144031803b0b165c5c1314019803e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39950 : (runProg 6 (evenMask 217) (s39950,get4 s39950 0) p39950).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3906 := (m.poolC true [14] [4, 32] 0 1 (by decide))
  have Z3914 := (m.poolC true [21] [4, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [47] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4279 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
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
  have Z4565 := (m.poolC true [35, 49] [4] 0 0 (by decide))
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
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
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
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5927 := (m.poolC false [43] [24, 58] 1 0 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 12] [58] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 53] [24] 0 0 (by decide))
  have Z6283 := (m.poolC false [12, 53] [58] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [58] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [24] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 45] [58] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6635 := (m.poolC false [43, 46] [58] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [58] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6655 := (m.poolC false [45, 46] [58] 0 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6671 := (m.poolC false [45, 63] [58] 0 0 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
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
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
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
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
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
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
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
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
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
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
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
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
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
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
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
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h18 h36 h38 h44 h56 h80 h82 h85 h94 h98 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s39950 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3327,Z7037,(R u1 Z3 1)⟩,⟨(R u80 Z823 80),Z4296,Z7785,(R u80 Z823 80)⟩,⟨(R (R Z1630 u16 16) u30 30),Z5255,(R (R Z1630 u16 16) u30 30),(R (R Z1630 u16 16) u30 30)⟩,⟨Z2678,(R Z6535 u98 98),Z2678,Z2678⟩⟩,⟨⟨Z184,Z3579,Z7162,Z184⟩,⟨(R u85 Z1073 85),(R Z4564 u36 36),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u37 Z1961 37),Z5523,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2831 u56 56),(R (R Z6651 u44 44) u108 108),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z471,Z3805,Z7285,Z471⟩,⟨Z1239,(R Z4852 u8 8),Z1239,Z1239⟩,⟨(R u101 Z2307 101),Z5965,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2974 121),Z6827,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z669 u69 69),(R Z4040 u8 8),(R Z7665 u104 104),(R Z669 u69 69)⟩,⟨(R u91 Z1426 91),Z5059,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R (R Z2458 u16 16) u44 44),Z6154,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,⟨(R u94 Z3200 94),Z6914,(R u94 Z3200 94),(R u94 Z3200 94)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3384,Z7063,(R u65 Z31 65)⟩,⟨(R u18 Z901 18),Z4352,(R Z7804 u104 104),(R u18 Z901 18)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5352,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2695,(R Z6554 u98 98),Z2695,Z2695⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3639,Z7182,(R (R Z271 u8 8) u38 38)⟩,⟨(R u85 Z1131 85),Z4624,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z5649 u56 56),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2889,(R Z6721 u98 98),Z2889,Z2889⟩⟩,⟨⟨Z507,Z3841,(R Z7357 u98 98),Z507⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4886 u8 8),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2351 u38 38),Z6020,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R (R Z6856 u44 44) u104 104) u108 108),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u94 Z707 94),(R Z4108 u56 56),(R (R (R Z7734 u44 44) u98 98) u108 108),(R u94 Z707 94)⟩,⟨(R u94 Z1528 94),(R Z5098 u56 56),(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨Z2553,(R Z6203 u104 104),Z2553,Z2553⟩,⟨Z3247,Z6978,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3443,(R (R (R Z7130 u44 44) u98 98) u108 108),(R u65 Z63 65)⟩,⟨(R u91 Z977 91),Z4416,(R (R Z7822 u44 44) u108 108),(R u91 Z977 91)⟩,⟨Z1814,(R Z5379 u36 36),Z1814,Z1814⟩,⟨(R u101 Z2740 101),(R (R (R Z6602 u44 44) u104 104) u108 108),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z331,Z3694,(R Z7251 u98 98),Z331⟩,⟨(R u85 Z1178 85),Z4684,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R Z2141 u44 44),(R Z5773 u36 36),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u57 Z2923 57),Z6744,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u91 Z555 91),Z3879,(R (R Z7377 u44 44) u108 108),(R u91 Z555 91)⟩,⟨(R u27 Z1369 27),Z4914,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2383,(R (R Z6073 u44 44) u108 108),Z2383,Z2383⟩,⟨Z3105,Z6873,Z3105,Z3105⟩⟩,⟨⟨Z744,Z4164,(R (R (R Z7751 u44 44) u98 98) u108 108),Z744⟩,⟨(R u94 Z1545 94),Z5124,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2594,Z6277,Z2594,Z2594⟩,⟨Z3280,Z7005,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3536,(R Z7146 u104 104),(R u65 Z125 65)⟩,⟨Z1021,(R Z4500 u56 56),Z7844,Z1021⟩,⟨(R u101 Z1891 101),Z5461,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2794,(R Z6628 u104 104),Z2794,Z2794⟩⟩,⟨⟨(R u80 Z396 80),Z3756,(R Z7267 u104 104),(R u80 Z396 80)⟩,⟨Z1203,(R (R Z4758 u8 8) u36 36),Z1203,Z1203⟩,⟨Z2209,Z5850,Z2209,Z2209⟩,⟨(R u121 Z2942 121),Z6770,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u80 Z603 80),(R Z3984 u8 8),(R (R (R Z7645 u44 44) u98 98) u108 108),(R u80 Z603 80)⟩,⟨(R u91 Z1393 91),Z4984,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2424,Z6124,Z2424,Z2424⟩,⟨Z3161,(R (R Z6894 u44 44) u108 108),Z3161,Z3161⟩⟩,⟨⟨(R u80 Z805 80),Z4244,(R Z7768 u98 98),(R u80 Z805 80)⟩,⟨(R u27 Z1571 27),(R Z5174 u56 56),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2644,(R (R Z6467 u44 44) u108 108),Z2644,Z2644⟩,⟨Z3305,(R (R Z7021 u44 44) u108 108),Z3305,Z3305⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3341,(R Z7045 u104 104),(R u1 Z9 1)⟩,⟨(R u80 Z827 80),Z4303,Z7789,(R u80 Z827 80)⟩,⟨(R u94 (R u80 Z1635 80) 94),Z5296,(R u94 (R u80 Z1635 80) 94),(R u94 (R u80 Z1635 80) 94)⟩,⟨Z2682,(R (R Z6539 u98 98) u104 104),Z2682,Z2682⟩⟩,⟨⟨Z188,Z3595,Z7166,Z188⟩,⟨(R u85 (R Z1093 u69 69) 85),(R (R Z4576 u36 36) u56 56),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u37 Z1971 37),(R Z5550 u36 36),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2840,Z6665,Z2840,Z2840⟩⟩,⟨⟨Z478,Z3813,Z7290,Z478⟩,⟨Z1244,(R Z4857 u8 8),Z1244,Z1244⟩,⟨(R u101 Z2316 101),(R Z5992 u98 98),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2978 121),(R Z6842 u98 98),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z678,Z4056,(R (R Z7670 u44 44) u108 108),Z678⟩,⟨(R u91 Z1430 91),Z5066,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u80 Z2477 80),Z6162,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨(R u94 Z3204 94),Z6923,(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩⟩,⟨⟨⟨Z35,Z3390,Z7067,Z35⟩,⟨(R u18 Z907 18),Z4360,(R Z7808 u104 104),(R u18 Z907 18)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5361,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2700,(R Z6562 u98 98),Z2700,Z2700⟩⟩,⟨⟨Z289,Z3645,(R Z7228 u98 98),Z289⟩,⟨(R u94 Z1141 94),Z4644,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R u57 Z2067 57),Z5699,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2896,Z6727,Z2896,Z2896⟩⟩,⟨⟨Z511,Z3860,(R Z7361 u98 98),Z511⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4899 u8 8) u56 56),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2361,Z6038,Z2361,Z2361⟩,⟨(R Z3073 u44 44),(R Z6860 u104 104),(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨(R u94 (R u80 Z711 80) 94),Z4124,(R Z7738 u98 98),(R u94 (R u80 Z711 80) 94)⟩,⟨(R u94 Z1532 94),Z5107,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u18 Z2559 18),Z6224,(R u18 Z2559 18),(R u18 Z2559 18)⟩,⟨Z3260,(R (R Z6993 u98 98) u104 104),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3451,(R Z7134 u98 98),(R u1 Z89 1)⟩,⟨Z989,Z4444,(R (R Z7826 u44 44) u108 108),Z989⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z5400,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2753,(R Z6609 u104 104),Z2753,Z2753⟩⟩,⟨⟨(R Z349 u69 69),Z3713,(R Z7255 u98 98),(R Z349 u69 69)⟩,⟨Z1183,Z4700,Z1183,Z1183⟩,⟨(R (R Z2165 u98 98) u108 108),(R Z5778 u36 36),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u57 Z2929 57),Z6748,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z567,Z3883,(R (R Z7381 u44 44) u108 108),Z567⟩,⟨(R u91 Z1379 91),Z4921,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2392,Z6078,Z2392,Z2392⟩,⟨(R u57 Z3118 57),Z6877,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u80 Z751 80),Z4180,(R Z7755 u98 98),(R u80 Z751 80)⟩,⟨(R u94 Z1549 94),Z5131,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2613,Z6285,Z2613,Z2613⟩,⟨Z3292,(R (R (R Z7009 u44 44) u104 104) u108 108),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3546,(R Z7150 u104 104),(R u65 Z130 65)⟩,⟨Z1033,(R Z4516 u36 36),Z7850,Z1033⟩,⟨(R u101 Z1896 101),(R Z5468 u36 36),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2801,(R (R Z6632 u44 44) u108 108),Z2801,Z2801⟩⟩,⟨⟨(R u1 Z417 1),Z3763,(R Z7271 u104 104),(R u1 Z417 1)⟩,⟨(R Z1223 u56 56),(R (R Z4789 u8 8) u36 36),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R Z2219 u108 108),(R Z5871 u56 56),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2946,Z6774,Z2946,Z2946⟩⟩,⟨⟨Z618,(R Z4000 u8 8),(R Z7649 u98 98),Z618⟩,⟨(R u27 Z1398 27),Z4993,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2429,Z6136,Z2429,Z2429⟩,⟨(R Z3183 u30 30),Z6898,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u80 Z810 80),Z4260,(R Z7772 u104 104),(R u80 Z810 80)⟩,⟨(R u91 Z1590 91),Z5184,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2649,Z6473,Z2649,Z2649⟩,⟨Z3310,Z7025,Z3310,Z3310⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3359,Z7051,(R u1 Z18 1)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4316,Z7795,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u94 (R u80 Z1646 80) 94),Z5328,(R u94 (R u80 Z1646 80) 94),(R u94 (R u80 Z1646 80) 94)⟩,⟨Z2686,(R (R (R Z6543 u44 44) u98 98) u108 108),Z2686,Z2686⟩⟩,⟨⟨Z192,Z3615,Z7170,Z192⟩,⟨(R u18 Z1108 18),Z4592,(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨(R u101 Z1995 101),Z5593,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2853,Z6680,Z2853,Z2853⟩⟩,⟨⟨Z488,Z3820,(R Z7335 u104 104),Z488⟩,⟨Z1248,(R (R Z4862 u8 8) u36 36),Z1248,Z1248⟩,⟨Z2325,(R Z6000 u104 104),Z2325,Z2325⟩,⟨(R u121 Z2982 121),(R Z6846 u98 98),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4072,Z7674,(R (R Z695 u16 16) u30 30)⟩,⟨(R Z1470 u30 30),Z5075,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u121 Z2516 121),Z6170,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3221,Z6928,Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3415,(R (R Z7111 u44 44) u108 108),(R u1 Z39 1)⟩,⟨(R u27 Z941 27),Z4380,(R Z7814 u104 104),(R u27 Z941 27)⟩,⟨(R Z1737 u38 38),Z5370,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u37 Z2712 37),(R Z6569 u104 104),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R Z297 u69 69),Z3665,Z7232,(R Z297 u69 69)⟩,⟨Z1158,(R Z4660 u56 56),Z1158,Z1158⟩,⟨(R u121 Z2096 121),(R Z5747 u56 56),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R Z2906 u104 104),Z6731,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u27 Z524 27),Z3864,Z7368,(R u27 Z524 27)⟩,⟨(R Z1330 u30 30),(R Z4903 u8 8),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2371,Z6055,Z2371,Z2371⟩,⟨(R Z3077 u44 44),(R (R Z6865 u44 44) u108 108),(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨Z715,Z4135,(R (R Z7742 u98 98) u104 104),Z715⟩,⟨(R u94 Z1536 94),Z5112,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2568,(R Z6254 u98 98),Z2568,Z2568⟩,⟨Z3265,(R Z6997 u98 98),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3462,(R (R Z7138 u44 44) u108 108),(R u1 Z99 1)⟩,⟨(R u18 Z1000 18),Z4460,(R (R Z7830 u44 44) u108 108),(R u18 Z1000 18)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5414 u56 56),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z6614 u104 104),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R u80 Z381 80),Z3721,Z7259,(R u80 Z381 80)⟩,⟨(R u85 Z1188 85),(R Z4716 u56 56),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R (R Z2169 u98 98) u108 108),(R (R Z5784 u36 36) u56 56),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u121 Z2933 121),(R Z6756 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z3892,Z7389,(R (R Z588 u16 16) u44 44)⟩,⟨(R u91 Z1384 91),Z4930,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2404,Z6089,Z2404,Z2404⟩,⟨(R u121 Z3137 121),Z6881,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u80 Z755 80),Z4196,(R Z7759 u98 98),(R u80 Z755 80)⟩,⟨(R u27 Z1554 27),(R Z5144 u56 56),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2623,Z6458,Z2623,Z2623⟩,⟨Z3297,(R Z7013 u104 104),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3564,(R (R Z7154 u44 44) u108 108),(R (R Z163 u8 8) u36 36)⟩,⟨(R Z1037 u82 82),Z4532,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5474,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2805,(R (R Z6637 u44 44) u108 108),Z2805,Z2805⟩⟩,⟨⟨(R u65 Z441 65),Z3786,(R (R Z7275 u44 44) u108 108),(R u65 Z441 65)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z4806 u8 8),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2276,Z5907,Z2276,Z2276⟩,⟨(R u57 Z2950 57),(R Z6819 u98 98),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z630,(R Z4016 u8 8),Z7654,Z630⟩,⟨(R u27 Z1402 27),Z5000,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2433,(R (R Z6141 u44 44) u108 108),Z2433,Z2433⟩,⟨Z3192,Z6905,Z3192,Z3192⟩⟩,⟨⟨(R u80 Z814 80),Z4271,(R (R Z7776 u44 44) u108 108),(R u80 Z814 80)⟩,⟨(R u91 Z1597 91),Z5202,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2668 u36 36) u56 56),Z6478,(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,⟨Z3314,Z7029,Z3314,Z3314⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3376,Z7059,(R u65 Z23 65)⟩,⟨(R u18 Z890 18),Z4336,(R (R (R Z7800 u44 44) u104 104) u108 108),(R u18 Z890 18)⟩,⟨(R u80 Z1651 80),Z5345,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2690,(R Z6547 u98 98),Z2690,Z2690⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3632,(R Z7178 u98 98),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1124 85),(R Z4608 u56 56),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u101 Z1999 101),Z5618,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2857,Z6713,Z2857,Z2857⟩⟩,⟨⟨Z500,Z3830,(R Z7353 u98 98),Z500⟩,⟨Z1252,(R Z4870 u8 8),Z1252,Z1252⟩,⟨Z2342,Z6005,Z2342,Z2342⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6851,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u80 Z701 80),Z4088,Z7679,(R u80 Z701 80)⟩,⟨(R u94 (R u85 Z1481 85) 94),Z5079,(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,⟨Z2537,Z6187,Z2537,Z2537⟩,⟨Z3239,Z6973,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3434,Z7115,(R u18 (R u1 Z43 1) 18)⟩,⟨(R u27 Z956 27),Z4400,(R (R Z7818 u44 44) u108 108),(R u27 Z956 27)⟩,⟨Z1791,(R Z5375 u36 36),Z1791,Z1791⟩,⟨(R u101 Z2732 101),Z6582,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z322 u8 8),Z3689,Z7236,(R Z322 u8 8)⟩,⟨Z1173,Z4668,Z1173,Z1173⟩,⟨Z2122,(R (R Z5757 u36 36) u56 56),Z2122,Z2122⟩,⟨(R Z2910 u104 104),(R Z6740 u104 104),(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R u91 Z546 91),Z3874,(R Z7373 u104 104),(R u91 Z546 91)⟩,⟨(R Z1357 u82 82),Z4908,(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨Z2379,Z6067,Z2379,Z2379⟩,⟨Z3100,Z6869,Z3100,Z3100⟩⟩,⟨⟨Z735,Z4148,(R (R Z7746 u98 98) u104 104),Z735⟩,⟨(R u94 Z1540 94),Z5119,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R (R Z2590 u82 82) u98 98),(R Z6262 u104 104),(R (R Z2590 u82 82) u98 98),(R (R Z2590 u82 82) u98 98)⟩,⟨Z3271,(R Z7001 u104 104),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3491,Z7142,(R u65 Z115 65)⟩,⟨(R u18 Z1005 18),(R Z4476 u36 36),Z7836,(R u18 Z1005 18)⟩,⟨(R u37 Z1885 37),(R Z5421 u36 36),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2781,(R Z6621 u104 104),Z2781,Z2781⟩⟩,⟨⟨(R u80 Z387 80),Z3746,Z7263,(R u80 Z387 80)⟩,⟨Z1194,Z4732,Z1194,Z1194⟩,⟨(R Z2193 u44 44),Z5841,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2938 121),Z6761,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u80 Z592 80),Z3946,Z7395,(R u80 Z592 80)⟩,⟨(R u91 Z1389 91),Z4945,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2415,Z6101,Z2415,Z2415⟩,⟨(R u121 Z3144 121),Z6889,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u80 Z760 80),Z4220,(R Z7763 u98 98),(R u80 Z760 80)⟩,⟨(R u27 Z1564 27),Z5158,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2632,(R Z6463 u104 104),Z2632,Z2632⟩,⟨Z3301,(R (R Z7017 u44 44) u108 108),Z3301,Z3301⟩⟩⟩,⟨⟨⟨Z172,Z3572,Z7158,Z172⟩,⟨(R Z1041 u82 82),Z4548,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R (R Z1957 u98 98) u104 104),Z5507,(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨Z2824,(R (R Z6645 u44 44) u108 108),Z2824,Z2824⟩⟩,⟨⟨Z459,Z3792,Z7280,Z459⟩,⟨Z1233,(R (R Z4822 u8 8) u56 56),Z1233,Z1233⟩,⟨(R u37 Z2285 37),Z5954,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z2954 57),Z6823,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z660,(R Z4032 u8 8),(R Z7661 u104 104),Z660⟩,⟨(R u91 Z1422 91),Z5039,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2438,Z6146,Z2438,Z2438⟩,⟨Z3196,(R (R Z6910 u44 44) u108 108),Z3196,Z3196⟩⟩,⟨⟨(R u80 Z819 80),Z4280,(R (R Z7780 u44 44) u108 108),(R u80 Z819 80)⟩,⟨Z1624,Z5244,Z1624,Z1624⟩,⟨Z2674,Z6486,Z2674,Z2674⟩,⟨Z3319,Z7033,Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3331,Z7041,(R u1 Z5 1)⟩,⟨(R u80 Z824 80),(R Z4299 u56 56),Z7786,(R u80 Z824 80)⟩,⟨(R Z1631 u16 16),Z5256,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨Z2679,(R Z6536 u98 98),Z2679,Z2679⟩⟩,⟨⟨Z185,Z3589,Z7163,Z185⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z4565 u36 36),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u37 Z1962 37),Z5526,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2834,(R (R Z6652 u44 44) u108 108),Z2834,Z2834⟩⟩,⟨⟨Z472,Z3809,Z7286,Z472⟩,⟨Z1240,(R Z4853 u8 8),Z1240,Z1240⟩,⟨(R u101 Z2310 101),Z5981,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2975 121),(R Z6839 u98 98),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z670 u69 69),(R Z4044 u8 8),(R (R Z7667 u44 44) u108 108),(R Z670 u69 69)⟩,⟨(R u91 Z1427 91),Z5060,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2464,Z6156,Z2464,Z2464⟩,⟨Z3201,Z6915,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3385,Z7064,(R u65 Z32 65)⟩,⟨(R u18 Z904 18),(R Z4353 u56 56),(R Z7805 u104 104),(R u18 Z904 18)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5356,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2696,(R Z6556 u98 98),Z2696,Z2696⟩⟩,⟨⟨(R Z272 u38 38),Z3641,Z7184,(R Z272 u38 38)⟩,⟨(R u94 Z1135 94),Z4632,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z5650,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2890,(R Z6723 u104 104),Z2890,Z2890⟩⟩,⟨⟨Z508,Z3854,(R Z7358 u98 98),Z508⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4888 u8 8),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2353 u38 38),Z6022,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6857 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u80 Z708 80),Z4112,(R Z7735 u98 98),(R u80 Z708 80)⟩,⟨(R u94 Z1529 94),Z5102,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u18 Z2554 18),(R (R Z6205 u44 44) u108 108),(R u18 Z2554 18),(R u18 Z2554 18)⟩,⟨Z3251,Z6979,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3445,(R Z7131 u98 98),(R u65 Z66 65)⟩,⟨(R u91 Z980 91),Z4428,(R (R Z7823 u44 44) u108 108),(R u91 Z980 91)⟩,⟨Z1815,(R Z5380 u36 36),Z1815,Z1815⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R (R Z6603 u44 44) u104 104) u108 108),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z334,Z3696,(R Z7252 u98 98),Z334⟩,⟨Z1180,Z4688,Z1180,Z1180⟩,⟨Z2150,(R Z5774 u36 36),Z2150,Z2150⟩,⟨(R u57 Z2924 57),Z6745,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u91 Z557 91),Z3880,(R (R Z7378 u44 44) u108 108),(R u91 Z557 91)⟩,⟨(R u27 Z1372 27),Z4916,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2386,(R (R Z6074 u44 44) u108 108),Z2386,Z2386⟩,⟨(R u57 Z3106 57),Z6874,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z745 u16 16),Z4168,(R (R (R Z7752 u44 44) u98 98) u108 108),(R Z745 u16 16)⟩,⟨(R u94 Z1546 94),Z5125,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨Z2597,Z6281,Z2597,Z2597⟩,⟨Z3283,Z7006,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3539,(R Z7147 u104 104),(R u65 Z126 65)⟩,⟨Z1022,Z4504,Z7845,Z1022⟩,⟨(R u101 Z1892 101),Z5462,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2795,(R (R Z6629 u44 44) u108 108),Z2795,Z2795⟩⟩,⟨⟨(R Z402 u104 104),Z3757,(R Z7268 u104 104),(R Z402 u104 104)⟩,⟨Z1206,(R (R Z4764 u8 8) u56 56),Z1206,Z1206⟩,⟨Z2211,Z5851,Z2211,Z2211⟩,⟨(R u121 Z2943 121),(R Z6771 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z605,(R Z3988 u8 8),(R Z7646 u98 98),Z605⟩,⟨(R u27 Z1395 27),Z4988,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2425,(R Z6130 u98 98),Z2425,Z2425⟩,⟨Z3172,Z6895,Z3172,Z3172⟩⟩,⟨⟨(R u80 Z807 80),Z4248,(R (R (R Z7769 u44 44) u104 104) u108 108),(R u80 Z807 80)⟩,⟨(R u27 Z1572 27),Z5175,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2645,(R (R Z6468 u44 44) u108 108),Z2645,Z2645⟩,⟨Z3307,Z7022,Z3307,Z3307⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3351,(R (R Z7046 u44 44) u108 108),(R u1 Z10 1)⟩,⟨(R u80 Z828 80),Z4304,Z7790,(R u80 Z828 80)⟩,⟨(R u80 Z1640 80),(R Z5309 u56 56),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2683,(R (R Z6540 u98 98) u104 104),Z2683,Z2683⟩⟩,⟨⟨Z189,Z3596,Z7167,Z189⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z4580 u36 36),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 Z1972 37),(R Z5583 u56 56),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2841,Z6671,Z2841,Z2841⟩⟩,⟨⟨Z480,Z3816,Z7292,Z480⟩,⟨Z1245,(R Z4858 u8 8),Z1245,Z1245⟩,⟨(R u101 Z2317 101),Z5993,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2979 121),(R Z6843 u98 98),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z680,Z4060,(R (R Z7671 u44 44) u108 108),Z680⟩,⟨Z1446,Z5068,Z1446,Z1446⟩,⟨(R (R Z2482 u104 104) u108 108),Z6164,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3205,(R Z6924 u104 104),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3401,(R Z7108 u98 98),(R u1 Z36 1)⟩,⟨(R u18 Z908 18),Z4364,(R Z7810 u104 104),(R u18 Z908 18)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5362,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u37 Z2703 37),(R Z6564 u98 98),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R Z294 u69 69),Z3649,Z7229,(R Z294 u69 69)⟩,⟨Z1148,Z4648,Z1148,Z1148⟩,⟨(R u57 Z2074 57),Z5705,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨Z2898,Z6728,Z2898,Z2898⟩⟩,⟨⟨Z512,Z3861,(R Z7362 u104 104),Z512⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z4900 u8 8) u56 56),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2362,Z6040,Z2362,Z2362⟩,⟨Z3074,(R Z6862 u104 104),Z3074,Z3074⟩⟩,⟨⟨(R u80 Z712 80),Z4128,(R Z7739 u98 98),(R u80 Z712 80)⟩,⟨(R u94 Z1533 94),Z5108,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u18 Z2560 18),Z6245,(R u18 Z2560 18),(R u18 Z2560 18)⟩,⟨Z3262,(R (R (R Z6994 u44 44) u98 98) u108 108),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3454,(R Z7135 u98 98),(R u1 Z90 1)⟩,⟨(R u18 Z990 18),Z4448,(R (R Z7827 u44 44) u108 108),(R u18 Z990 18)⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),Z5401,(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨Z2758,(R Z6610 u104 104),Z2758,Z2758⟩⟩,⟨⟨(R Z350 u69 69),Z3716,(R Z7256 u98 98),(R Z350 u69 69)⟩,⟨Z1184,Z4704,Z1184,Z1184⟩,⟨(R Z2166 u108 108),(R Z5780 u36 36),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z2930 121),Z6752,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z579,Z3885,(R (R Z7382 u44 44) u108 108),Z579⟩,⟨(R u91 Z1380 91),Z4923,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2398,Z6080,Z2398,Z2398⟩,⟨(R u57 Z3123 57),Z6878,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u80 Z752 80),Z4184,(R Z7756 u98 98),(R u80 Z752 80)⟩,⟨(R u94 Z1550 94),Z5133,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨Z2616,(R Z6454 u98 98),Z2616,Z2616⟩,⟨Z3293,(R Z7010 u104 104),Z3293,Z3293⟩⟩⟩,⟨⟨⟨Z139,Z3550,(R Z7151 u104 104),Z139⟩,⟨Z1034,Z4520,Z7852,Z1034⟩,⟨(R u101 Z1898 101),(R (R Z5469 u36 36) u56 56),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2802,(R (R Z6633 u44 44) u108 108),Z2802,Z2802⟩⟩,⟨⟨Z429,Z3776,(R (R Z7272 u44 44) u108 108),Z429⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z4792 u8 8),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R Z2220 u108 108),Z5874,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2947 57),Z6775,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z619,(R Z4004 u8 8),(R Z7650 u98 98),Z619⟩,⟨(R u27 Z1399 27),Z4995,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2430,(R Z6137 u104 104),Z2430,Z2430⟩,⟨Z3186,Z6899,Z3186,Z3186⟩⟩,⟨⟨(R u80 Z811 80),Z4264,(R Z7773 u104 104),(R u80 Z811 80)⟩,⟨(R u91 Z1591 91),Z5185,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2651,Z6474,Z2651,Z2651⟩,⟨Z3311,Z7026,Z3311,Z3311⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3372,Z7052,(R u65 Z19 65)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4320,(R (R (R Z7797 u44 44) u104 104) u108 108),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u94 Z1647 94),Z5333,(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨Z2687,(R (R (R Z6544 u44 44) u98 98) u108 108),Z2687,Z2687⟩⟩,⟨⟨Z193,Z3616,Z7171,Z193⟩,⟨Z1111,Z4596,Z1111,Z1111⟩,⟨(R u101 Z1996 101),Z5595,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2854,Z6690,Z2854,Z2854⟩⟩,⟨⟨Z489,Z3823,(R (R Z7336 u44 44) u108 108),Z489⟩,⟨Z1249,(R (R Z4863 u8 8) u36 36),Z1249,Z1249⟩,⟨Z2329,(R (R Z6001 u44 44) u108 108),Z2329,Z2329⟩,⟨Z2998,(R Z6847 u98 98),Z2998,Z2998⟩⟩,⟨⟨(R u80 Z698 80),Z4076,Z7675,(R u80 Z698 80)⟩,⟨(R (R Z1472 u21 21) u30 30),Z5076,(R (R Z1472 u21 21) u30 30),(R (R Z1472 u21 21) u30 30)⟩,⟨(R u121 Z2519 121),Z6171,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3232,Z6929,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3417,Z7112,(R u1 Z40 1)⟩,⟨(R u27 Z945 27),(R Z4384 u36 36),(R Z7815 u104 104),(R u27 Z945 27)⟩,⟨Z1765,Z5371,Z1765,Z1765⟩,⟨(R u37 Z2714 37),(R Z6570 u104 104),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R Z298 u69 69),Z3666,Z7233,(R Z298 u69 69)⟩,⟨Z1167,Z4664,Z1167,Z1167⟩,⟨(R u121 Z2102 121),(R Z5748 u56 56),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2907,Z6732,Z2907,Z2907⟩⟩,⟨⟨(R u27 Z531 27),Z3866,(R (R (R Z7370 u44 44) u104 104) u108 108),(R u27 Z531 27)⟩,⟨(R u94 Z1345 94),Z4904,(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨Z2376,(R Z6062 u98 98),Z2376,Z2376⟩,⟨Z3089,(R (R Z6866 u44 44) u108 108),Z3089,Z3089⟩⟩,⟨⟨(R u94 Z716 94),Z4136,(R (R Z7743 u98 98) u104 104),(R u94 Z716 94)⟩,⟨(R u94 Z1537 94),Z5113,(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨Z2578,(R Z6256 u98 98),Z2578,Z2578⟩,⟨Z3267,(R Z6998 u98 98),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3463,Z7139,(R u1 Z100 1)⟩,⟨(R u18 Z1001 18),Z4464,(R (R Z7831 u44 44) u108 108),(R u18 Z1001 18)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),Z5415,(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨(R (R Z2777 u38 38) u56 56),(R Z6616 u104 104),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z382,Z3722,Z7260,Z382⟩,⟨(R u85 Z1189 85),(R Z4720 u56 56),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2170,Z5800,Z2170,Z2170⟩,⟨(R u121 Z2934 121),(R (R Z6757 u44 44) u108 108),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z589 u44 44),Z3906,Z7390,(R Z589 u44 44)⟩,⟨(R u91 Z1385 91),Z4932,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2406,Z6091,Z2406,Z2406⟩,⟨(R u121 Z3138 121),Z6882,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u80 Z757 80),Z4204,(R Z7760 u98 98),(R u80 Z757 80)⟩,⟨(R u27 Z1558 27),(R Z5148 u36 36),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2626,Z6459,Z2626,Z2626⟩,⟨Z3298,(R Z7014 u104 104),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3566,(R (R Z7155 u44 44) u108 108),(R (R Z164 u8 8) u36 36)⟩,⟨(R Z1038 u82 82),Z4536,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R u101 Z1939 101),Z5478,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2806,(R (R Z6640 u44 44) u108 108),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z443 65),Z3787,(R (R Z7276 u44 44) u108 108),(R u65 Z443 65)⟩,⟨Z1228,(R Z4807 u8 8),Z1228,Z1228⟩,⟨(R u37 Z2278 37),Z5918,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2951 57),Z6820,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z640,(R Z4020 u8 8),Z7655,Z640⟩,⟨(R u27 Z1403 27),(R Z5015 u36 36),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2434,(R (R Z6142 u44 44) u108 108),Z2434,Z2434⟩,⟨(R u94 Z3193 94),(R Z6907 u98 98),(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩,⟨⟨(R u80 Z815 80),Z4272,(R (R Z7777 u44 44) u108 108),(R u80 Z815 80)⟩,⟨(R u91 Z1598 91),Z5228,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R Z2670 u36 36) u56 56),Z6481,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,⟨Z3315,Z7030,Z3315,Z3315⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3378,(R Z7060 u104 104),(R u65 Z25 65)⟩,⟨(R u18 Z894 18),Z4340,(R (R (R Z7801 u44 44) u104 104) u108 108),(R u18 Z894 18)⟩,⟨(R u80 Z1652 80),Z5349,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2691,(R Z6548 u98 98),Z2691,Z2691⟩⟩,⟨⟨Z247,Z3633,Z7179,Z247⟩,⟨(R u85 Z1125 85),Z4612,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 Z2000 101),Z5633,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2858,Z6714,Z2858,Z2858⟩⟩,⟨⟨Z501,Z3833,(R (R Z7354 u98 98) u104 104),Z501⟩,⟨Z1253,(R (R Z4872 u8 8) u56 56),Z1253,Z1253⟩,⟨Z2345,Z6008,Z2345,Z2345⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6852,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u94 Z703 94),Z4096,Z7680,(R u94 Z703 94)⟩,⟨(R u94 (R u85 Z1482 85) 94),Z5081,(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,⟨Z2541,(R Z6194 u98 98),Z2541,Z2541⟩,⟨Z3240,(R Z6974 u104 104),Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3437,Z7116,(R u1 Z44 1)⟩,⟨(R u91 Z967 91),Z4404,(R (R Z7819 u44 44) u108 108),(R u91 Z967 91)⟩,⟨Z1799,(R Z5376 u36 36),Z1799,Z1799⟩,⟨(R u101 Z2734 101),Z6584,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z323 u8 8),Z3690,(R Z7248 u98 98),(R Z323 u8 8)⟩,⟨(R u85 Z1175 85),Z4672,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2134,(R Z5762 u36 36),Z2134,Z2134⟩,⟨(R Z2911 u104 104),(R (R Z6741 u44 44) u108 108),(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R u91 Z548 91),Z3875,(R Z7374 u104 104),(R u91 Z548 91)⟩,⟨(R u27 Z1362 27),Z4909,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2380,Z6068,Z2380,Z2380⟩,⟨(R Z3101 u108 108),Z6870,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z738,(R Z4152 u36 36),(R (R (R Z7748 u44 44) u98 98) u108 108),Z738⟩,⟨(R u94 Z1541 94),Z5120,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R (R Z2591 u82 82) u98 98),(R (R Z6265 u44 44) u108 108),(R (R Z2591 u82 82) u98 98),(R (R Z2591 u82 82) u98 98)⟩,⟨Z3274,(R (R Z7002 u44 44) u108 108),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3495,Z7143,(R u65 Z116 65)⟩,⟨Z1006,Z4488,Z7837,Z1006⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z5427 u56 56),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2790,(R Z6622 u104 104),Z2790,Z2790⟩⟩,⟨⟨(R u80 Z390 80),Z3749,Z7264,(R u80 Z390 80)⟩,⟨Z1199,(R (R Z4741 u8 8) u36 36),Z1199,Z1199⟩,⟨(R Z2194 u44 44),(R Z5847 u56 56),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2939 121),Z6762,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z593,(R Z3976 u8 8),Z7397,Z593⟩,⟨(R u91 Z1390 91),Z4967,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2418,Z6105,Z2418,Z2418⟩,⟨Z3155,(R Z6891 u98 98),Z3155,Z3155⟩⟩,⟨⟨Z768,Z4224,(R Z7764 u98 98),Z768⟩,⟨(R u27 Z1565 27),Z5162,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2639,(R Z6464 u104 104),Z2639,Z2639⟩,⟨Z3302,(R (R Z7018 u44 44) u108 108),Z3302,Z3302⟩⟩⟩,⟨⟨⟨Z180,Z3574,Z7159,Z180⟩,⟨(R u85 Z1069 85),Z4552,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1958,Z5508,Z1958,Z1958⟩,⟨(R Z2827 u56 56),(R (R Z6646 u44 44) u108 108),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z460,Z3794,Z7281,Z460⟩,⟨Z1234,(R (R Z4828 u8 8) u36 36),Z1234,Z1234⟩,⟨(R u37 Z2290 37),Z5956,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z2955 57),Z6824,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z665 u69 69),(R (R Z4033 u8 8) u56 56),(R Z7662 u104 104),(R Z665 u69 69)⟩,⟨(R u91 Z1423 91),Z5040,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2443,Z6148,Z2443,Z2443⟩,⟨(R u94 Z3197 94),Z6911,(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩,⟨⟨(R u80 Z820 80),Z4284,(R (R Z7781 u44 44) u108 108),(R u80 Z820 80)⟩,⟨(R (R Z1627 u16 16) u30 30),(R Z5248 u36 36),(R (R Z1627 u16 16) u30 30),(R (R Z1627 u16 16) u30 30)⟩,⟨Z2675,Z6489,Z2675,Z2675⟩,⟨Z3321,Z7034,Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3337,(R Z7043 u98 98),(R u1 Z6 1)⟩,⟨(R u80 Z825 80),(R Z4300 u56 56),Z7787,(R u80 Z825 80)⟩,⟨(R (R Z1632 u16 16) u30 30),(R Z5270 u36 36),(R (R Z1632 u16 16) u30 30),(R (R Z1632 u16 16) u30 30)⟩,⟨Z2680,(R (R Z6537 u98 98) u104 104),Z2680,Z2680⟩⟩,⟨⟨Z186,Z3591,Z7164,Z186⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z4568 u36 36),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u37 Z1969 37),Z5527,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2837,Z6655,Z2837,Z2837⟩⟩,⟨⟨Z473,Z3810,Z7287,Z473⟩,⟨Z1242,(R (R Z4855 u8 8) u56 56),Z1242,Z1242⟩,⟨(R u101 Z2311 101),Z5982,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2976 121),(R (R Z6840 u98 98) u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z671,(R Z4048 u8 8),(R (R Z7668 u44 44) u108 108),Z671⟩,⟨(R u91 Z1428 91),Z5061,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u80 Z2465 80),Z6158,(R u80 Z2465 80),(R u80 Z2465 80)⟩,⟨(R u94 Z3202 94),Z6920,(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3386,Z7065,(R u65 Z33 65)⟩,⟨(R u18 Z905 18),(R Z4355 u56 56),(R Z7806 u104 104),(R u18 Z905 18)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5358,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2697,(R Z6558 u98 98),Z2697,Z2697⟩⟩,⟨⟨Z285,Z3642,Z7185,Z285⟩,⟨(R u94 Z1136 94),(R Z4636 u56 56),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z5674,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2892,(R (R Z6724 u44 44) u108 108),Z2892,Z2892⟩⟩,⟨⟨Z509,Z3858,(R Z7359 u98 98),Z509⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z4890 u8 8) u56 56),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2354 u38 38),Z6030,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3052,(R Z6858 u104 104),Z3052,Z3052⟩⟩,⟨⟨(R u94 (R u80 Z709 80) 94),Z4116,(R Z7736 u98 98),(R u94 (R u80 Z709 80) 94)⟩,⟨(R u94 Z1530 94),Z5103,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u18 Z2557 18),(R (R Z6206 u44 44) u108 108),(R u18 Z2557 18),(R u18 Z2557 18)⟩,⟨Z3258,Z6980,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z3446,(R Z7132 u98 98),(R (R Z87 u82 82) u98 98)⟩,⟨(R u91 Z982 91),(R Z4432 u36 36),(R (R Z7824 u44 44) u108 108),(R u91 Z982 91)⟩,⟨Z1817,(R Z5381 u36 36),Z1817,Z1817⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R (R Z6604 u44 44) u104 104) u108 108),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R Z347 u69 69),Z3697,(R Z7253 u98 98),(R Z347 u69 69)⟩,⟨Z1181,Z4692,Z1181,Z1181⟩,⟨Z2162,(R (R Z5775 u36 36) u56 56),Z2162,Z2162⟩,⟨(R u57 Z2925 57),Z6746,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z560,Z3881,(R (R Z7379 u44 44) u108 108),Z560⟩,⟨(R u27 Z1377 27),Z4918,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2388,(R (R Z6075 u44 44) u108 108),Z2388,Z2388⟩,⟨(R u57 Z3112 57),Z6875,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z747 u16 16),Z4172,(R (R (R Z7753 u44 44) u98 98) u108 108),(R Z747 u16 16)⟩,⟨(R u94 Z1547 94),(R Z5128 u36 36),(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨Z2600,Z6283,Z2600,Z2600⟩,⟨(R Z3288 u56 56),Z7007,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3542,(R Z7148 u104 104),(R u65 Z127 65)⟩,⟨Z1025,Z4508,Z7848,Z1025⟩,⟨(R u101 Z1894 101),Z5463,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2797,(R (R Z6630 u44 44) u108 108),Z2797,Z2797⟩⟩,⟨⟨Z406,Z3760,(R Z7269 u104 104),Z406⟩,⟨Z1212,(R Z4766 u8 8),Z1212,Z1212⟩,⟨Z2214,(R Z5869 u56 56),Z2214,Z2214⟩,⟨(R u121 Z2944 121),(R (R Z6772 u44 44) u108 108),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u80 Z608 80),(R Z3992 u8 8),(R Z7647 u98 98),(R u80 Z608 80)⟩,⟨(R u27 Z1396 27),Z4989,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2427,(R Z6132 u98 98),Z2427,Z2427⟩,⟨(R Z3180 u30 30),Z6896,(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨(R u80 Z808 80),Z4252,(R Z7770 u104 104),(R u80 Z808 80)⟩,⟨(R u91 Z1584 91),Z5176,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2646,Z6469,Z2646,Z2646⟩,⟨Z3308,Z7023,Z3308,Z3308⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3352,Z7049,(R u1 Z11 1)⟩,⟨(R u80 Z829 80),Z4308,Z7791,(R u80 Z829 80)⟩,⟨(R u80 Z1642 80),Z5321,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2684,(R (R (R Z6541 u44 44) u98 98) u108 108),Z2684,Z2684⟩⟩,⟨⟨Z190,Z3613,Z7168,Z190⟩,⟨Z1095,(R Z4584 u36 36),Z1095,Z1095⟩,⟨(R u37 Z1973 37),Z5589,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2842,Z6677,Z2842,Z2842⟩⟩,⟨⟨Z481,Z3817,(R Z7333 u98 98),Z481⟩,⟨Z1246,(R (R Z4859 u8 8) u36 36),Z1246,Z1246⟩,⟨(R u101 Z2320 101),(R Z5997 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2980 121),(R Z6844 u98 98),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z689,Z4064,(R (R Z7672 u44 44) u108 108),Z689⟩,⟨Z1447,Z5070,Z1447,Z1447⟩,⟨(R u57 Z2490 57),Z6168,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3211,(R (R Z6925 u44 44) u108 108),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3403,Z7109,(R u1 Z37 1)⟩,⟨(R u18 Z909 18),Z4368,(R Z7812 u104 104),(R u18 Z909 18)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5363 u36 36),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u37 Z2706 37),(R Z6565 u98 98),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R Z295 u69 69),Z3661,(R Z7230 u104 104),(R Z295 u69 69)⟩,⟨Z1154,Z4652,Z1154,Z1154⟩,⟨Z2086,(R (R Z5713 u36 36) u56 56),Z2086,Z2086⟩,⟨Z2900,Z6729,Z2900,Z2900⟩⟩,⟨⟨(R u27 Z518 27),Z3862,(R (R Z7363 u44 44) u108 108),(R u27 Z518 27)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4901 u8 8),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2367,Z6053,Z2367,Z2367⟩,⟨(R Z3075 u44 44),(R (R Z6863 u44 44) u108 108),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u94 (R u80 Z713 80) 94),Z4132,(R Z7740 u98 98),(R u94 (R u80 Z713 80) 94)⟩,⟨(R u94 Z1534 94),Z5110,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u18 Z2561 18),Z6246,(R u18 Z2561 18),(R u18 Z2561 18)⟩,⟨Z3263,(R Z6995 u98 98),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3456,(R Z7136 u98 98),(R u1 Z91 1)⟩,⟨(R u18 Z992 18),Z4452,(R (R Z7828 u44 44) u108 108),(R u18 Z992 18)⟩,⟨(R (R Z1867 u98 98) u104 104),(R Z5404 u56 56),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2771,(R Z6611 u104 104),Z2771,Z2771⟩⟩,⟨⟨(R Z352 u69 69),Z3718,(R Z7257 u104 104),(R Z352 u69 69)⟩,⟨(R u85 Z1186 85),Z4708,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R (R Z2167 u98 98) u108 108),(R Z5782 u36 36),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u121 Z2931 121),(R Z6754 u98 98),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z586 u16 16),Z3886,Z7385,(R Z586 u16 16)⟩,⟨(R u91 Z1381 91),Z4924,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2401,Z6086,Z2401,Z2401⟩,⟨(R u121 Z3132 121),Z6879,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u80 Z753 80),Z4188,(R Z7757 u98 98),(R u80 Z753 80)⟩,⟨(R u94 Z1551 94),Z5135,(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨Z2618,(R Z6456 u98 98),Z2618,Z2618⟩,⟨Z3295,(R Z7011 u104 104),Z3295,Z3295⟩⟩⟩,⟨⟨⟨Z141,Z3551,(R (R Z7152 u44 44) u108 108),Z141⟩,⟨Z1035,Z4524,Z1035,Z1035⟩,⟨(R u101 Z1899 101),(R Z5470 u36 36),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2803,(R (R Z6635 u44 44) u108 108),Z2803,Z2803⟩⟩,⟨⟨(R u65 Z434 65),Z3780,(R (R Z7273 u44 44) u108 108),(R u65 Z434 65)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z4793 u8 8),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R Z2221 u108 108),Z5882,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2948 57),Z6776,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z621,(R Z4008 u8 8),(R Z7652 u104 104),Z621⟩,⟨(R u27 Z1400 27),Z4997,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2431,(R Z6138 u104 104),Z2431,Z2431⟩,⟨Z3187,Z6900,Z3187,Z3187⟩⟩,⟨⟨(R u80 Z812 80),Z4268,(R Z7774 u104 104),(R u80 Z812 80)⟩,⟨(R u91 Z1592 91),(R Z5189 u56 56),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2656,Z6475,Z2656,Z2656⟩,⟨Z3312,Z7027,Z3312,Z3312⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3373,Z7056,(R u65 Z21 65)⟩,⟨(R u18 Z884 18),Z4328,(R (R (R Z7798 u44 44) u104 104) u108 108),(R u18 Z884 18)⟩,⟨(R u94 (R u80 Z1648 80) 94),Z5340,(R u94 (R u80 Z1648 80) 94),(R u94 (R u80 Z1648 80) 94)⟩,⟨Z2688,(R Z6545 u98 98),Z2688,Z2688⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3619,Z7172,(R u37 (R u1 Z201 1) 37)⟩,⟨(R u18 Z1114 18),Z4600,(R u18 Z1114 18),(R u18 Z1114 18)⟩,⟨(R u101 Z1997 101),Z5596,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2855,Z6692,Z2855,Z2855⟩⟩,⟨⟨Z495,Z3824,Z7338,Z495⟩,⟨Z1250,(R (R (R Z4864 u8 8) u36 36) u56 56),Z1250,Z1250⟩,⟨Z2332,(R (R Z6002 u44 44) u108 108),Z2332,Z2332⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z6849 u44 44) u108 108),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u80 Z699 80),Z4080,Z7676,(R u80 Z699 80)⟩,⟨(R u94 (R u85 Z1475 85) 94),Z5077,(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,⟨(R u121 Z2523 121),Z6185,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3233,Z6931,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3432,Z7113,(R u18 (R u1 Z41 1) 18)⟩,⟨(R u27 Z951 27),Z4388,(R Z7816 u104 104),(R u27 Z951 27)⟩,⟨(R Z1787 u36 36),Z5372,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2722 u21 21),(R Z6571 u104 104),(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨Z300,Z3668,Z7234,Z300⟩,⟨Z1168,Z4665,Z1168,Z1168⟩,⟨(R u121 Z2106 121),(R Z5749 u56 56),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z2908 u104 104),Z6736,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u91 Z541 91),Z3868,(R Z7371 u104 104),(R u91 Z541 91)⟩,⟨(R u94 Z1346 94),Z4905,(R u94 Z1346 94),(R u94 Z1346 94)⟩,⟨Z2377,(R Z6064 u98 98),Z2377,Z2377⟩,⟨Z3096,(R (R Z6867 u44 44) u108 108),Z3096,Z3096⟩⟩,⟨⟨(R u94 Z717 94),Z4140,(R (R Z7744 u98 98) u104 104),(R u94 Z717 94)⟩,⟨(R u94 Z1538 94),Z5115,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R Z2588 u98 98),Z6257,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3268,(R Z6999 u98 98),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3465,Z7140,(R u1 Z101 1)⟩,⟨(R u18 Z1002 18),Z4468,(R (R Z7832 u44 44) u108 108),(R u18 Z1002 18)⟩,⟨(R u37 Z1879 37),Z5416,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2778 u38 38),(R Z6618 u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u80 Z384 80),Z3724,Z7261,(R u80 Z384 80)⟩,⟨(R u85 Z1190 85),Z4724,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2181,Z5829,Z2181,Z2181⟩,⟨(R u121 Z2936 121),Z6759,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z3914,Z7392,(R (R Z590 u16 16) u44 44)⟩,⟨(R u91 Z1387 91),Z4934,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2407,Z6094,Z2407,Z2407⟩,⟨(R u121 Z3142 121),Z6883,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u80 Z758 80),Z4212,(R Z7761 u98 98),(R u80 Z758 80)⟩,⟨(R u27 Z1559 27),(R Z5151 u36 36),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2627,(R Z6461 u104 104),Z2627,Z2627⟩,⟨Z3299,(R Z7015 u104 104),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3569,(R (R Z7156 u44 44) u108 108),(R (R Z166 u8 8) u36 36)⟩,⟨(R Z1039 u82 82),(R Z4540 u56 56),(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨(R u101 Z1940 101),(R Z5505 u56 56),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2819,(R (R Z6642 u44 44) u108 108),Z2819,Z2819⟩⟩,⟨⟨(R u65 Z450 65),Z3789,(R (R Z7277 u44 44) u108 108),(R u65 Z450 65)⟩,⟨Z1231,(R (R Z4809 u8 8) u56 56),Z1231,Z1231⟩,⟨(R u37 Z2281 37),(R (R Z5927 u44 44) u108 108),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 Z2952 57),(R Z6821 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z643,(R Z4024 u8 8),Z7656,Z643⟩,⟨(R u27 Z1404 27),Z5029,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2435,(R (R Z6144 u44 44) u108 108),Z2435,Z2435⟩,⟨(R u94 Z3194 94),Z6908,(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩,⟨⟨(R u80 Z817 80),(R Z4276 u36 36),(R (R Z7778 u44 44) u108 108),(R u80 Z817 80)⟩,⟨Z1606,Z5235,Z1606,Z1606⟩,⟨(R (R Z2672 u36 36) u56 56),Z6482,(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,⟨Z3316,Z7031,Z3316,Z3316⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3380,(R (R Z7061 u44 44) u108 108),(R u65 Z26 65)⟩,⟨(R u18 Z896 18),Z4344,(R (R (R Z7802 u44 44) u104 104) u108 108),(R u18 Z896 18)⟩,⟨Z1659,Z5350,Z1659,Z1659⟩,⟨Z2692,(R Z6550 u98 98),Z2692,Z2692⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3635,(R Z7180 u104 104),(R (R Z269 u8 8) u38 38)⟩,⟨(R u94 (R u85 Z1129 85) 94),Z4616,(R u94 (R u85 Z1129 85) 94),(R u94 (R u85 Z1129 85) 94)⟩,⟨(R Z2009 u104 104),Z5635,(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨Z2886,Z6715,Z2886,Z2886⟩⟩,⟨⟨Z505,Z3835,(R (R (R Z7355 u44 44) u98 98) u108 108),Z505⟩,⟨Z1254,(R (R Z4879 u8 8) u56 56),Z1254,Z1254⟩,⟨Z2348,Z6014,Z2348,Z2348⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6853,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z704,Z4100,Z7682,Z704⟩,⟨(R u94 Z1483 94),(R Z5084 u56 56),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u18 Z2551 18),(R Z6196 u98 98),(R u18 Z2551 18),(R u18 Z2551 18)⟩,⟨Z3245,(R (R Z6975 u44 44) u108 108),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3439,(R Z7128 u98 98),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u91 Z971 91),(R Z4408 u56 56),(R (R Z7820 u44 44) u108 108),(R u91 Z971 91)⟩,⟨Z1812,(R Z5377 u36 36),Z1812,Z1812⟩,⟨(R u101 (R u85 Z2736 85) 101),Z6598,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R Z324 u8 8),Z3691,(R (R Z7249 u98 98) u104 104),(R Z324 u8 8)⟩,⟨(R u85 Z1176 85),Z4676,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨Z2135,(R Z5768 u36 36),Z2135,Z2135⟩,⟨(R u57 Z2917 57),Z6742,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u91 Z550 91),Z3876,(R Z7375 u104 104),(R u91 Z550 91)⟩,⟨(R u27 Z1363 27),Z4912,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2381,(R Z6070 u104 104),Z2381,Z2381⟩,⟨(R Z3102 u108 108),Z6871,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z739,Z4156,(R (R (R Z7749 u44 44) u98 98) u108 108),Z739⟩,⟨(R u94 Z1543 94),Z5121,(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨(R (R Z2592 u82 82) u98 98),Z6269,(R (R Z2592 u82 82) u98 98),(R (R Z2592 u82 82) u98 98)⟩,⟨Z3276,Z7003,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3512,Z7144,(R u65 Z117 65)⟩,⟨Z1008,Z4492,Z7842,Z1008⟩,⟨(R u101 Z1889 101),Z5455,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2792,(R Z6624 u104 104),Z2792,Z2792⟩⟩,⟨⟨Z391,Z3750,(R (R (R Z7265 u44 44) u104 104) u108 108),Z391⟩,⟨Z1201,(R (R Z4747 u8 8) u56 56),Z1201,Z1201⟩,⟨(R Z2195 u44 44),(R Z5848 u56 56),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2940 121),Z6767,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u80 Z596 80),(R Z3979 u8 8),(R Z7643 u98 98),(R u80 Z596 80)⟩,⟨(R u91 Z1391 91),Z4977,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2420,Z6108,Z2420,Z2420⟩,⟨Z3158,Z6892,Z3158,Z3158⟩⟩,⟨⟨Z776,Z4228,(R Z7765 u98 98),Z776⟩,⟨(R u27 Z1566 27),Z5167,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2641,(R (R Z6465 u44 44) u108 108),Z2641,Z2641⟩,⟨Z3303,(R (R Z7019 u44 44) u108 108),Z3303,Z3303⟩⟩⟩,⟨⟨⟨Z181,Z3575,Z7160,Z181⟩,⟨(R u85 Z1070 85),(R Z4556 u36 36),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 Z1959 37),Z5509,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2829 u56 56),(R (R Z6647 u44 44) u108 108),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z463,Z3799,Z7283,Z463⟩,⟨Z1236,(R (R Z4834 u8 8) u56 56),Z1236,Z1236⟩,⟨(R u37 Z2291 37),Z5958,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2956 57),Z6825,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z666 u69 69),(R (R Z4035 u8 8) u56 56),(R Z7663 u104 104),(R Z666 u69 69)⟩,⟨(R u91 Z1424 91),Z5049,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2449,Z6149,Z2449,Z2449⟩,⟨Z3198,Z6912,Z3198,Z3198⟩⟩,⟨⟨(R u80 Z821 80),Z4288,Z7782,(R u80 Z821 80)⟩,⟨(R Z1628 u30 30),Z5251,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2676,(R Z6533 u98 98),Z2676,Z2676⟩,⟨Z3322,Z7035,Z3322,Z3322⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3339,Z7044,(R u1 Z8 1)⟩,⟨(R u80 Z826 80),Z4301,Z7788,(R u80 Z826 80)⟩,⟨(R u94 Z1634 94),Z5285,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨Z2681,(R (R Z6538 u98 98) u104 104),Z2681,Z2681⟩⟩,⟨⟨Z187,Z3593,Z7165,Z187⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z4572 u36 36),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u37 Z1970 37),Z5529,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2839,Z6657,Z2839,Z2839⟩⟩,⟨⟨Z475,Z3811,Z7289,Z475⟩,⟨Z1243,(R Z4856 u8 8),Z1243,Z1243⟩,⟨(R u101 Z2313 101),(R Z5990 u98 98),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2977 121),(R (R (R Z6841 u44 44) u98 98) u108 108),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z676,Z4052,(R (R Z7669 u44 44) u108 108),Z676⟩,⟨(R u91 Z1429 91),Z5065,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u80 Z2471 80),Z6160,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨(R u94 Z3203 94),(R Z6922 u98 98),(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3388,Z7066,(R (R u65 Z34 65) u69 69)⟩,⟨(R u18 Z906 18),(R Z4356 u56 56),(R Z7807 u104 104),(R u18 Z906 18)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5360,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2699,(R Z6560 u98 98),Z2699,Z2699⟩⟩,⟨⟨Z287,Z3644,Z7187,Z287⟩,⟨Z1137,Z4640,Z1137,Z1137⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z5675,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2894,Z6725,Z2894,Z2894⟩⟩,⟨⟨Z510,Z3859,(R Z7360 u98 98),Z510⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4898 u8 8) u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2355 u38 38),Z6034,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3070,(R Z6859 u104 104),Z3070,Z3070⟩⟩,⟨⟨(R u80 Z710 80),Z4120,(R Z7737 u98 98),(R u80 Z710 80)⟩,⟨(R u94 Z1531 94),Z5106,(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨Z2558,(R (R Z6207 u44 44) u108 108),Z2558,Z2558⟩,⟨Z3259,(R Z6992 u98 98),Z3259,Z3259⟩⟩⟩,⟨⟨⟨Z88,Z3449,(R Z7133 u98 98),Z88⟩,⟨Z985,Z4436,(R (R Z7825 u44 44) u108 108),Z985⟩,⟨Z1854,(R Z5399 u56 56),Z1854,Z1854⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z6605 u104 104),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R Z348 u69 69),Z3708,(R Z7254 u98 98),(R Z348 u69 69)⟩,⟨Z1182,(R Z4696 u56 56),Z1182,Z1182⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z5776 u36 36),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u57 Z2928 57),Z6747,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z565,Z3882,(R (R Z7380 u44 44) u108 108),Z565⟩,⟨(R u91 Z1378 91),Z4919,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2389,(R (R Z6076 u44 44) u108 108),Z2389,Z2389⟩,⟨(R u57 Z3117 57),Z6876,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4176 u56 56),(R Z7754 u98 98),(R Z749 u16 16)⟩,⟨(R u94 Z1548 94),Z5129,(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨Z2606,Z6284,Z2606,Z2606⟩,⟨Z3291,Z7008,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3545,(R Z7149 u104 104),(R u65 Z129 65)⟩,⟨Z1032,Z4512,Z7849,Z1032⟩,⟨(R u101 Z1895 101),(R Z5467 u36 36),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2800,(R (R Z6631 u44 44) u108 108),Z2800,Z2800⟩⟩,⟨⟨(R u1 Z411 1),Z3762,(R Z7270 u104 104),(R u1 Z411 1)⟩,⟨(R Z1222 u8 8),(R Z4784 u8 8),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R Z2217 u108 108),(R Z5870 u56 56),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2945 121),Z6773,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z615 u108 108),(R Z3996 u8 8),(R Z7648 u98 98),(R Z615 u108 108)⟩,⟨(R u27 Z1397 27),(R Z4992 u36 36),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2428,Z6134,Z2428,Z2428⟩,⟨(R Z3181 u30 30),Z6897,(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨(R u80 Z809 80),Z4256,(R Z7771 u104 104),(R u80 Z809 80)⟩,⟨(R u91 Z1586 91),Z5180,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2647,Z6470,Z2647,Z2647⟩,⟨Z3309,Z7024,Z3309,Z3309⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3353,Z7050,(R u1 Z15 1)⟩,⟨Z830,Z4312,Z7792,Z830⟩,⟨(R u94 (R u80 Z1644 80) 94),(R Z5323 u56 56),(R u94 (R u80 Z1644 80) 94),(R u94 (R u80 Z1644 80) 94)⟩,⟨Z2685,(R (R (R Z6542 u44 44) u98 98) u108 108),Z2685,Z2685⟩⟩,⟨⟨Z191,Z3614,Z7169,Z191⟩,⟨(R u18 Z1107 18),(R Z4588 u36 36),(R u18 Z1107 18),(R u18 Z1107 18)⟩,⟨(R u37 Z1974 37),Z5591,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2850,Z6678,Z2850,Z2850⟩⟩,⟨⟨Z484,Z3818,Z7334,Z484⟩,⟨Z1247,(R (R Z4861 u8 8) u36 36),Z1247,Z1247⟩,⟨(R u101 Z2322 101),(R Z5998 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2981 121),(R Z6845 u98 98),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4068,Z7673,(R (R Z694 u16 16) u30 30)⟩,⟨(R (R Z1469 u21 21) u30 30),Z5074,(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨(R u57 Z2499 57),Z6169,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3219,Z6926,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3410,(R Z7110 u104 104),(R u18 (R u1 Z38 1) 18)⟩,⟨Z936,Z4372,(R Z7813 u104 104),Z936⟩,⟨(R (R Z1735 u36 36) u38 38),Z5366,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u37 Z2708 37),(R Z6568 u98 98),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R Z296 u69 69),Z3663,(R (R Z7231 u44 44) u108 108),(R Z296 u69 69)⟩,⟨Z1156,Z4656,Z1156,Z1156⟩,⟨(R u121 Z2093 121),(R Z5734 u56 56),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2903,Z6730,Z2903,Z2903⟩⟩,⟨⟨(R u27 Z522 27),Z3863,Z7367,(R u27 Z522 27)⟩,⟨Z1307,(R Z4902 u8 8),Z1307,Z1307⟩,⟨Z2368,Z6054,Z2368,Z2368⟩,⟨(R Z3076 u44 44),(R (R Z6864 u44 44) u108 108),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R u94 Z714 94),Z4133,(R (R (R (R Z7741 u44 44) u98 98) u104 104) u108 108),(R u94 Z714 94)⟩,⟨(R u94 Z1535 94),(R Z5111 u56 56),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨Z2562,Z6247,Z2562,Z2562⟩,⟨Z3264,(R Z6996 u98 98),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3460,(R Z7137 u104 104),(R u1 Z92 1)⟩,⟨Z995,(R Z4456 u56 56),(R (R Z7829 u44 44) u108 108),Z995⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z5413 u56 56),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z6612 u104 104),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨Z380,Z3719,(R (R Z7258 u44 44) u108 108),Z380⟩,⟨(R u85 Z1187 85),(R Z4712 u56 56),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R Z2168 u98 98),(R (R Z5783 u36 36) u56 56),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u121 Z2932 121),Z6755,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z3891,Z7388,(R (R Z587 u16 16) u44 44)⟩,⟨(R u91 Z1383 91),Z4925,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2403,Z6088,Z2403,Z2403⟩,⟨(R u121 Z3136 121),Z6880,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u80 Z754 80),Z4192,(R Z7758 u98 98),(R u80 Z754 80)⟩,⟨(R u94 Z1552 94),Z5136,(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨Z2621,Z6457,Z2621,Z2621⟩,⟨Z3296,(R Z7012 u104 104),Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3563,(R (R Z7153 u44 44) u108 108),(R Z162 u8 8)⟩,⟨(R Z1036 u82 82),Z4528,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u101 Z1901 101),(R Z5472 u36 36),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2804,(R (R Z6636 u44 44) u108 108),Z2804,Z2804⟩⟩,⟨⟨(R u65 Z437 65),Z3784,(R (R Z7274 u44 44) u108 108),(R u65 Z437 65)⟩,⟨(R (R Z1226 u8 8) u56 56),(R (R Z4795 u8 8) u56 56),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2222,Z5906,Z2222,Z2222⟩,⟨(R u57 Z2949 57),Z6777,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z628,(R (R Z4012 u8 8) u36 36),(R (R Z7653 u44 44) u108 108),Z628⟩,⟨(R u27 Z1401 27),Z4999,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2432,(R Z6140 u104 104),Z2432,Z2432⟩,⟨(R u94 Z3188 94),Z6901,(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩,⟨⟨(R u80 Z813 80),Z4269,(R Z7775 u104 104),(R u80 Z813 80)⟩,⟨(R u91 Z1596 91),Z5196,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2662,Z6476,Z2662,Z2662⟩,⟨Z3313,Z7028,Z3313,Z3313⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3375,(R Z7058 u98 98),(R u65 Z22 65)⟩,⟨(R u18 Z887 18),(R Z4332 u36 36),(R (R (R Z7799 u44 44) u104 104) u108 108),(R u18 Z887 18)⟩,⟨(R u80 Z1649 80),Z5341,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2689,(R Z6546 u98 98),Z2689,Z2689⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3620,Z7176,(R u37 (R u1 Z207 1) 37)⟩,⟨(R u94 (R u85 Z1123 85) 94),Z4604,(R u94 (R u85 Z1123 85) 94),(R u94 (R u85 Z1123 85) 94)⟩,⟨(R u101 Z1998 101),(R Z5611 u36 36),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2856,Z6696,Z2856,Z2856⟩⟩,⟨⟨Z499,Z3825,Z7339,Z499⟩,⟨Z1251,(R (R Z4867 u8 8) u36 36),Z1251,Z1251⟩,⟨Z2341,(R (R Z6004 u44 44) u108 108),Z2341,Z2341⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6850,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u94 (R u80 Z700 80) 94),(R Z4084 u36 36),Z7678,(R u94 (R u80 Z700 80) 94)⟩,⟨(R u94 Z1476 94),(R Z5078 u36 36),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u121 Z2529 121),Z6186,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3234,(R Z6972 u98 98),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3433,Z7114,(R u1 Z42 1)⟩,⟨(R u27 Z954 27),Z4396,(R Z7817 u104 104),(R u27 Z954 27)⟩,⟨(R Z1788 u36 36),(R Z5374 u36 36),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u101 Z2729 101),(R (R Z6576 u44 44) u108 108),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z321 u8 8),Z3670,Z7235,(R Z321 u8 8)⟩,⟨(R Z1170 u21 21),Z4667,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z2117,(R Z5755 u36 36),Z2117,Z2117⟩,⟨(R Z2909 u104 104),(R Z6738 u98 98),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u91 Z544 91),Z3873,(R Z7372 u104 104),(R u91 Z544 91)⟩,⟨(R u94 Z1352 94),Z4907,(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨Z2378,Z6065,Z2378,Z2378⟩,⟨(R Z3099 u108 108),(R (R Z6868 u44 44) u108 108),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z724,Z4144,(R (R Z7745 u98 98) u104 104),Z724⟩,⟨(R u94 Z1539 94),Z5118,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R Z2589 u82 82),(R Z6261 u104 104),(R Z2589 u82 82),(R Z2589 u82 82)⟩,⟨Z3270,(R Z7000 u98 98),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3489,Z7141,(R u1 Z103 1)⟩,⟨(R u18 Z1003 18),Z4472,Z7835,(R u18 Z1003 18)⟩,⟨(R u37 Z1880 37),Z5417,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z6620 u104 104),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z385,Z3743,Z7262,Z385⟩,⟨Z1193,Z4728,Z1193,Z1193⟩,⟨Z2188,(R Z5839 u56 56),Z2188,Z2188⟩,⟨(R u121 Z2937 121),Z6760,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R Z3934 u36 36),Z7394,(R (R Z591 u16 16) u44 44)⟩,⟨(R u91 Z1388 91),Z4940,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2414,Z6095,Z2414,Z2414⟩,⟨(R u121 Z3143 121),Z6884,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u80 Z759 80),(R Z4216 u36 36),(R Z7762 u98 98),(R u80 Z759 80)⟩,⟨(R u27 Z1560 27),(R (R Z5153 u36 36) u56 56),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2630,(R Z6462 u104 104),Z2630,Z2630⟩,⟨Z3300,(R (R Z7016 u44 44) u108 108),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3570,(R (R Z7157 u44 44) u108 108),(R (R Z167 u8 8) u36 36)⟩,⟨Z1040,Z4544,Z1040,Z1040⟩,⟨(R u101 Z1941 101),Z5506,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2821,(R (R Z6644 u44 44) u108 108),Z2821,Z2821⟩⟩,⟨⟨Z455,Z3791,Z7279,Z455⟩,⟨Z1232,(R (R Z4816 u8 8) u36 36),Z1232,Z1232⟩,⟨(R u37 Z2284 37),Z5930,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z2953 57),(R (R Z6822 u44 44) u108 108),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z644,(R Z4028 u8 8),(R (R (R Z7660 u44 44) u104 104) u108 108),Z644⟩,⟨(R u91 Z1421 91),Z5036,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2437,Z6145,Z2437,Z2437⟩,⟨Z3195,(R Z6909 u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u80 Z818 80),Z4279,(R (R Z7779 u44 44) u108 108),(R u80 Z818 80)⟩,⟨Z1615,Z5240,Z1615,Z1615⟩,⟨(R (R Z2673 u36 36) u56 56),Z6483,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,⟨Z3317,Z7032,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3382,Z7062,(R u65 Z27 65)⟩,⟨(R u18 Z898 18),Z4348,(R Z7803 u104 104),(R u18 Z898 18)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5351,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2693,(R Z6552 u98 98),Z2693,Z2693⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3637,(R (R Z7181 u44 44) u108 108),(R (R Z270 u8 8) u38 38)⟩,⟨(R u94 (R u85 Z1130 85) 94),Z4620,(R u94 (R u85 Z1130 85) 94),(R u94 (R u85 Z1130 85) 94)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z5636,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨Z2887,Z6719,Z2887,Z2887⟩⟩,⟨⟨Z506,Z3837,(R Z7356 u98 98),Z506⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4885 u8 8) u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2350 u38 38),Z6016,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6855,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u94 Z705 94),Z4104,(R (R Z7733 u98 98) u104 104),(R u94 Z705 94)⟩,⟨(R u94 Z1527 94),Z5085,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2552,(R Z6201 u104 104),Z2552,Z2552⟩,⟨Z3246,Z6977,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3441,(R (R Z7129 u98 98) u104 104),(R u65 Z62 65)⟩,⟨(R u91 Z973 91),Z4412,(R (R Z7821 u44 44) u108 108),(R u91 Z973 91)⟩,⟨Z1813,(R (R Z5378 u36 36) u56 56),Z1813,Z1813⟩,⟨(R u101 Z2738 101),(R (R (R Z6601 u44 44) u104 104) u108 108),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z326,Z3692,(R (R (R Z7250 u44 44) u98 98) u108 108),Z326⟩,⟨(R u85 Z1177 85),(R Z4680 u56 56),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R Z2140 u44 44),(R (R Z5770 u36 36) u56 56),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 Z2918 57),Z6743,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u91 Z554 91),Z3877,(R Z7376 u104 104),(R u91 Z554 91)⟩,⟨(R u27 Z1365 27),Z4913,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2382,(R Z6072 u104 104),Z2382,Z2382⟩,⟨(R Z3103 u108 108),Z6872,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z742,Z4160,(R (R (R Z7750 u44 44) u98 98) u108 108),Z742⟩,⟨(R u94 Z1544 94),Z5122,(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨(R (R Z2593 u82 82) u98 98),Z6273,(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩,⟨Z3277,Z7004,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3515,(R (R (R Z7145 u44 44) u104 104) u108 108),(R u65 Z118 65)⟩,⟨Z1014,Z4496,Z7843,Z1014⟩,⟨(R u101 Z1890 101),(R Z5460 u56 56),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2793,(R Z6625 u104 104),Z2793,Z2793⟩⟩,⟨⟨(R u80 Z393 80),Z3754,(R Z7266 u104 104),(R u80 Z393 80)⟩,⟨Z1202,(R Z4752 u8 8),Z1202,Z1202⟩,⟨Z2207,(R Z5849 u56 56),Z2207,Z2207⟩,⟨(R u121 Z2941 121),(R Z6769 u98 98),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u80 Z602 80),(R Z3980 u8 8),(R (R Z7644 u98 98) u104 104),(R u80 Z602 80)⟩,⟨(R u91 Z1392 91),Z4979,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2421,Z6122,Z2421,Z2421⟩,⟨Z3160,(R Z6893 u104 104),Z3160,Z3160⟩⟩,⟨⟨(R u80 Z804 80),(R Z4240 u56 56),(R Z7766 u98 98),(R u80 Z804 80)⟩,⟨(R u27 Z1570 27),Z5173,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2642,(R (R Z6466 u44 44) u108 108),Z2642,Z2642⟩,⟨Z3304,(R (R Z7020 u44 44) u108 108),Z3304,Z3304⟩⟩⟩,⟨⟨⟨Z183,Z3577,Z7161,Z183⟩,⟨(R u85 Z1072 85),(R Z4560 u36 36),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u37 Z1960 37),Z5514,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2830 u56 56),(R (R Z6648 u44 44) u108 108),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z466,Z3800,Z7284,Z466⟩,⟨Z1237,(R Z4847 u8 8),Z1237,Z1237⟩,⟨(R u101 Z2304 101),Z5961,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2973 121),Z6826,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z668 u69 69),(R (R Z4036 u8 8) u56 56),(R Z7664 u104 104),(R Z668 u69 69)⟩,⟨(R u91 Z1425 91),(R Z5053 u56 56),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6153,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨(R u94 Z3199 94),Z6913,(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩,⟨⟨(R u80 Z822 80),Z4292,Z7783,(R u80 Z822 80)⟩,⟨(R (R Z1629 u16 16) u30 30),Z5253,(R (R Z1629 u16 16) u30 30),(R (R Z1629 u16 16) u30 30)⟩,⟨Z2677,(R Z6534 u98 98),Z2677,Z2677⟩,⟨Z3326,Z7036,Z3326,Z3326⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39950 ok39950)
