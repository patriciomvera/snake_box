import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s19921 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1134999475544096808) (lf 57349) (lf 57349)) (node (lf 1466531) (lf 84672327663636) (lf 1466531) (lf 1466531)) (lf 69825364418591) (lf 70926889525345)) (node (node (lf 5570256915) (lf 122057803939852) (lf 5570256915) (lf 5570256915)) (node (lf 68723839311931) (lf 14764703776) (lf 68723839311931) (lf 68723839311931)) (lf 7047274597) (lf 3326251)) (node (node (lf 103914386186389) (lf 122057804021854) (lf 103914386186389) (lf 103914386186389)) (node (lf 1153027620231151800) (lf 120959433146436) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 70926084153425) (lf 3408249)) (node (node (lf 15503515811) (lf 140746079141900) (lf 15503515811) (lf 15503515811)) (lf 14698586323) (lf 8523833403) (lf 1134999474403246120))) (node (node (node (lf 1204359) (lf 1135030261869674592) (lf 1204359) (lf 1204359)) (node (lf 466983) (lf 999880487445594132) (lf 466983) (lf 466983)) (lf 53332689952801) (lf 9482770506747171700960)) (node (node (lf 117108525703317) (lf 999897533499818004) (lf 117108525703317) (lf 117108525703317)) (node (lf 139100906021037) (lf 7305757420083579682852) (lf 139100906021037) (lf 139100906021037)) (lf 15906726115) (lf 3350935)) (node (node (lf 52228882915343) (lf 6979436556) (lf 52228882915343) (lf 52228882915343)) (node (lf 127008023044231) (lf 1062958370959196230) (lf 127008023044231) (lf 127008023044231)) (lf 2056437) (lf 3539327)) (node (node (lf 3959808045) (lf 130849265942542) (lf 3959808045) (lf 3959808045)) (lf 990909030104334484) (lf 68727329366077) (lf 1116988374428614702))) (node (node (node (lf 1613957) (lf 9150620980841263448104) (lf 1613957) (lf 1613957)) (node (lf 1515577) (lf 103364428267546) (lf 1515577) (lf 1515577)) (lf 15772475619) (lf 3293453)) (node (node (lf 14429659287) (lf 11006828580) (lf 14429659287) (lf 14429659287)) (node (lf 1564735) (lf 122056797306916) (lf 1564735) (lf 1564735)) (lf 139104127590605) (lf 3293521)) (node (node (lf 1335331) (lf 130849265942540) (lf 1335331) (lf 1335331)) (node (lf 1695949) (lf 14899019870) (lf 1695949) (lf 1695949)) (lf 8389566549) (lf 95667981738030)) (node (node (lf 59927477723149) (lf 107757508788238) (lf 59927477723149) (lf 59927477723149)) (lf 6241869907) (lf 139104664395965) (lf 1116998270033264704))) (node (node (node (lf 92369178378372) (lf 9298240000213807661152) (lf 92369178378372) (lf 92369178378372)) (node (lf 16711622825) (lf 1153006175592972314) (lf 16711622825) (lf 16711622825)) (lf 134706081079493) (lf 3277083)) (node (node (lf 1269787) (lf 655411) (lf 1269787) (lf 1269787)) (node (lf 17114325167) (lf 891816087292264508) (lf 17114325167) (lf 17114325167)) (lf 140203907735727) (lf 3490145)) (node (node (lf 99517413531813) (lf 122052099571724) (lf 99517413531813) (lf 99517413531813)) (node (lf 5436465223) (lf 1153042459476688988) (lf 5436465223) (lf 5436465223)) (lf 2040055) (lf 837756401438113822)) (node (node (lf 16174817455) (lf 15972810766) (lf 16174817455) (lf 16174817455)) (lf 1810525) (lf 9445881521099734106334) (lf 1135033559263707238)))) (node (node (node (node (lf 155655) (lf 1008900885000749100) (lf 155655) (lf 155655)) (node (lf 93091568025198314593337380) (lf 7231862348601457147924) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 123710025162911) (lf 70926621089857)) (node (node (lf 10403111059) (lf 1466382) (lf 10403111059) (lf 10403111059)) (node (lf 35738221977645) (lf 15972810784) (lf 35738221977645) (lf 35738221977645)) (lf 62129454227497) (lf 3522869)) (node (node (lf 103364630364308) (lf 129750358917224) (lf 103364630364308) (lf 103364630364308)) (node (lf 1630403) (lf 130855037943876) (lf 1630403) (lf 1630403)) (lf 16175194349) (lf 3506553)) (node (node (lf 1384489) (lf 9932275726) (lf 1384489) (lf 1384489)) (lf 8043744303020015894674) (lf 16980598971) (lf 864785695783780396))) (node (node (node (lf 1597579) (lf 1135039057962696816) (lf 1597579) (lf 1597579)) (node (lf 1564857) (lf 9932963860) (lf 1564857) (lf 1564857)) (lf 70925010313249) (lf 9482761497348356702400)) (node (node (lf 6641530511650192507012) (lf 12013748250) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 139101174472885) (lf 7305793448880598712356) (lf 139101174472885) (lf 139101174472885)) (lf 1941613) (lf 3473729)) (node (node (lf 122056462254230) (lf 81369229328396) (lf 122056462254230) (lf 122056462254230)) (node (lf 1035945575395639430) (lf 852048) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 2023651) (lf 711652313336627224)) (node (node (lf 1342130966965354530) (lf 11006148622) (lf 1342130966965354530) (lf 1342130966965354530)) (lf 1761367) (lf 141304224768237) (lf 864793392365174842))) (node (node (node (lf 1105927) (lf 9150593961442522431532) (lf 1105927) (lf 1105927)) (node (lf 8120639541) (lf 108861986488346) (lf 8120639541) (lf 8120639541)) (lf 59930162520133) (lf 3260687)) (node (node (lf 14429708439) (lf 12617932860) (lf 14429708439) (lf 14429708439)) (node (lf 8523358271) (lf 140748495257636) (lf 8523358271) (lf 8523358271)) (lf 9298240007368015970476) (lf 3424599)) (node (node (lf 11208532131) (lf 11006148620) (lf 11208532131) (lf 11208532131)) (node (lf 1679499) (lf 15838576744) (lf 1679499) (lf 1679499)) (lf 16712114405) (lf 116558702665812)) (node (node (lf 130304812884133) (lf 107759119400974) (lf 130304812884133) (lf 130304812884133)) (lf 6107586587) (lf 9445872513900345000124) (lf 1026938372113596502))) (node (node (node (lf 17985536013) (lf 9150666049822886068324) (lf 17985536013) (lf 17985536013)) (node (lf 4228341787) (lf 999889283538255904) (lf 4228341787) (lf 4228341787)) (lf 1099008066820260036) (lf 3277089)) (node (node (lf 1270064576834289691) (lf 14765416540) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 35738222010401) (lf 12617318460) (lf 35738222010401) (lf 35738222010401)) (lf 8855513644349823500462) (lf 3285391)) (node (node (lf 125906229436549) (lf 851980) (lf 125906229436549) (lf 125906229436549)) (node (lf 7449731143) (lf 1153043558988316766) (lf 7449731143) (lf 7449731143)) (lf 113643749955258445950943288) (lf 1026907585788018718)) (node (node (lf 1581229) (lf 1062970465587003406) (lf 1581229) (lf 1581229)) (lf 1567305453124927572) (lf 70927023841401) (lf 1135043454868357240)))) (node (node (node (node (lf 548883) (lf 1008905283047260212) (lf 548883) (lf 548883)) (node (lf 101716973625493) (lf 8707601874500905631764) (lf 101716973625493) (lf 101716973625493)) (lf 8265145767599913156766) (lf 141304359002353)) (node (node (lf 46732801155093) (lf 16576741390) (lf 46732801155093) (lf 46732801155093)) (node (lf 11658900736126696767532) (lf 1071977664975962144) (lf 11658900736126696767532) (lf 11658900736126696767532)) (lf 66528037642281) (lf 3506487)) (node (node (lf 1302559) (lf 90162369511436) (lf 1302559) (lf 1302559)) (node (lf 6778691653) (lf 120959567364166) (lf 6778691653) (lf 6778691653)) (lf 958547) (lf 3416479)) (node (node (lf 1333122668064743462) (lf 103358119804942) (lf 1333122668064743462) (lf 1333122668064743462)) (lf 121510330785989) (lf 9372081034554964132026) (lf 1026915282369413164))) (node (node (node (lf 1409392645) (lf 8855446048566051340318) (lf 1409392645) (lf 1409392645)) (node (lf 1466535) (lf 999880488116797460) (lf 1466535) (lf 1466535)) (lf 141302345490653) (lf 3318163)) (node (node (lf 1237015) (lf 1062947928685772826) (lf 1237015) (lf 1237015)) (node (lf 139100905971869) (lf 108862657576996) (lf 139100905971869) (lf 139100905971869)) (lf 68727060930605) (lf 3227973)) (node (node (lf 35736342749209) (lf 84669374873612) (lf 35736342749209) (lf 35736342749209)) (node (lf 7047094343) (lf 1153042459476590672) (lf 7047094343) (lf 7047094343)) (lf 1859795) (lf 1008889888743620632)) (node (node (lf 3020201997) (lf 1071946878649925646) (lf 3020201997) (lf 3020201997)) (lf 122609976631495) (lf 139105067180221) (lf 1116994971498381370))) (node (node (node (lf 1237127) (lf 9371954901322555981888) (lf 1237127) (lf 1237127)) (node (lf 3825541145) (lf 122056126218266) (lf 3825541145) (lf 3825541145)) (lf 59930430971941) (lf 3277077)) (node (node (lf 1261025489527685140) (lf 990899682174271556) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 12953575611) (lf 8707863092075386617892) (lf 12953575611) (lf 12953575611)) (lf 69826572574827) (lf 3195229)) (node (node (lf 29140078370853) (lf 103361072824332) (lf 29140078370853) (lf 29140078370853)) (node (lf 1794243) (lf 140753327095916) (lf 1794243) (lf 1794243)) (lf 16980549845) (lf 131951865454704)) (node (node (lf 4228243471) (lf 1062958370958917646) (lf 4228243471) (lf 4228243471)) (lf 16846135515) (lf 115457138711704186634616894) (lf 1080987065200279648))) (node (node (node (lf 1215997190170861574) (lf 9372081032898448162936) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 138001394393243) (lf 103361072824352) (lf 138001394393243) (lf 138001394393243)) (lf 1892455) (lf 3375401)) (node (node (lf 120407194837147) (lf 974952) (lf 120407194837147) (lf 120407194837147)) (node (lf 96718788228421268288241696) (lf 990895279094595644) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 62129856946281) (lf 3457393)) (node (node (lf 8412526037914533249156) (lf 999920069864292364) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 7449731087) (lf 140754200477940) (lf 1134993976845107230)) (node (node (lf 1974465) (lf 1062971565098647566) (lf 1974465) (lf 1974465)) (lf 139103322218709) (lf 70927023808609) (lf 6346391613663047041048)))) (node (node (node (node (lf 1138821) (lf 1008922875233304660) (lf 1138821) (lf 1138821)) (node (lf 9002857885867424759972) (lf 8191237155624174780436) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 53332690051153) (lf 141304358772929)) (node (node (lf 99516071190675) (lf 882803943187972116) (lf 99516071190675) (lf 99516071190675)) (node (lf 106115557187741) (lf 130849266532384) (lf 106115557187741) (lf 106115557187741)) (lf 893035) (lf 3522875)) (node (node (lf 34636831121423) (lf 5368823820) (lf 34636831121423) (lf 34636831121423)) (node (lf 1026932878448541828) (lf 130855172161606) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 811091) (lf 3383707)) (node (node (lf 12416524453) (lf 120952453333006) (lf 12416524453) (lf 12416524453)) (lf 121510330671253) (lf 70926889492573) (lf 837765197531136046))) (node (node (node (lf 4630683653) (lf 9150593959243499175976) (lf 4630683653) (lf 4630683653)) (node (lf 2023615) (lf 90170288537626) (lf 2023615) (lf 2023615)) (lf 17181712604) (lf 3178765)) (node (node (lf 5838725143) (lf 974880) (lf 5838725143) (lf 5838725143)) (node (lf 9298023808194401697948) (lf 9445624768634053771300) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 13429788193594314407980) (lf 3260747)) (node (node (lf 1297071879269629976) (lf 120952453333004) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 745539) (lf 14764802140) (lf 745539) (lf 745539)) (lf 8389599349) (lf 1134990678310223896)) (node (node (lf 7315234829) (lf 12616957966) (lf 7315234829) (lf 7315234829)) (lf 1108003719927611542) (lf 141304224653501) (lf 963875882702389312))) (node (node (node (lf 13356032135) (lf 9298276011418640646208) (lf 13356032135) (lf 13356032135)) (node (lf 12416622745) (lf 140747824168986) (lf 12416622745) (lf 12416622745)) (lf 64328208785445) (lf 3490073)) (node (node (lf 1261038684137005076) (lf 16577511494) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 12819325103) (lf 9445804912619148918820) (lf 12819325103) (lf 12819325103)) (lf 110621361578709332567834702) (lf 3211615)) (node (node (lf 88255274378863047984037892) (lf 108858631045132) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8634058124478226382986) (lf 8781650099156684619868) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 16443416757) (lf 774706006654812190)) (node (node (lf 130854635823270) (lf 14764703758) (lf 130854635823270) (lf 130854635823270)) (lf 14967070875) (lf 141304358887615) (lf 1080989264223535204))) (node (node (node (lf 1204243) (lf 108859637678092) (lf 1204243) (lf 1204243)) (node (lf 1126004372998078618) (lf 13288128544) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1108016365720846502) (lf 3162411)) (node (node (lf 8043492070650799079562) (lf 15973376110) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953559225) (lf 13153992772) (lf 12953559225) (lf 12953559225)) (lf 70926084202577) (lf 3424627)) (node (node (lf 3154452519) (lf 1062971565098647564) (lf 3154452519) (lf 3154452519)) (lf 7584096337) (lf 140754200477880) (lf 837761898996252712)) (node (node (lf 417827) (lf 140746079141902) (lf 417827) (lf 417827)) (lf 9298167940976811344076) (lf 70927023611969) (lf 1008898685977493544))))) (node (node (node (node (node (lf 155653) (lf 810742501396086828) (lf 155653) (lf 155653)) (node (lf 1466515) (lf 81369229426708) (lf 1466515) (lf 1466515)) (lf 105784551419033653416149022) (lf 70926889525313)) (node (node (lf 10134659219) (lf 12013338636) (lf 10134659219) (lf 10134659219)) (node (lf 33539064504365) (lf 14898937888) (lf 33539064504365) (lf 33539064504365)) (lf 8121032807) (lf 3391797)) (node (node (lf 121506572230805) (lf 122053777490014) (lf 121506572230805) (lf 121506572230805)) (node (lf 565315) (lf 122058944790596) (lf 565315) (lf 565315)) (lf 13577380161132323242088) (lf 3424633)) (node (node (lf 15503581351) (lf 1153051255569743884) (lf 15503581351) (lf 15503581351)) (lf 14295916691) (lf 17114833147) (lf 783720902490964012))) (node (node (node (lf 1335431) (lf 1144037461124431968) (lf 1335431) (lf 1335431)) (node (lf 466967) (lf 1153002877057892372) (lf 466967) (lf 466967)) (lf 70925010329633) (lf 9482770506747171700928)) (node (node (lf 99516071190661) (lf 806234503587856410) (lf 99516071190661) (lf 99516071190661)) (node (lf 139100906021021) (lf 103365099356196) (lf 139100906021021) (lf 139100906021021)) (lf 16846266603) (lf 3375425)) (node (node (lf 122606218076311) (lf 129749619949580) (lf 122606218076311) (lf 122606218076311)) (node (lf 1035945575865442498) (lf 1153030364848783430) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 2007267) (lf 10470121539)) (node (node (lf 1342104577880981538) (lf 882795691481792526) (lf 1342104577880981538) (lf 1342104577880981538)) (lf 1098999269653364884) (lf 68726792364093) (lf 1135002772938129454))) (node (node (node (lf 11074183301) (lf 9150666016837537234984) (lf 11074183301) (lf 11074183301)) (node (lf 4362543157) (lf 882790194729222170) (lf 4362543157) (lf 4362543157)) (lf 15504007331) (lf 3326221)) (node (node (lf 10671546515) (lf 990890335318802468) (lf 10671546515) (lf 10671546515)) (node (lf 4362592315) (lf 11006705700) (lf 4362592315) (lf 4362592315)) (lf 9298240007368016167116) (lf 3342673)) (node (node (lf 303139) (lf 846766893925957644) (lf 303139) (lf 303139)) (node (lf 1679555) (lf 129757271130206) (lf 1679555) (lf 1679555)) (lf 8389566517) (lf 98966516621364)) (node (node (lf 12684992677) (lf 13153894414) (lf 12684992677) (lf 12684992677)) (lf 8255152219) (lf 139104127525053) (lf 1135012668542779456))) (node (node (node (lf 1269899) (lf 9298276029010826690656) (lf 1269899) (lf 1269899)) (node (lf 16711622809) (lf 90165322481696) (lf 16711622809) (lf 16711622809)) (lf 134706081079461) (lf 3293467)) (node (node (lf 32437673615379) (lf 1466448) (lf 32437673615379) (lf 32437673615379)) (node (lf 17114325151) (lf 12617121852) (lf 17114325151) (lf 17114325151)) (lf 140203773452463) (lf 3514795)) (node (node (lf 125906229469349) (lf 140746078945292) (lf 125906229469349) (lf 125906229469349)) (node (lf 6376005711) (lf 8781713149551467921500) (lf 6376005711) (lf 6376005711)) (lf 2089207) (lf 864777999202385950)) (node (node (lf 1974447) (lf 17180917774) (lf 1974447) (lf 1974447)) (lf 68725987057755) (lf 9445881521099734106302) (lf 1117024658312331376)))) (node (node (node (node (lf 286727) (lf 1135001674567352364) (lf 286727) (lf 286727)) (node (lf 93091568025198314593337364) (lf 7305649324896429572116) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 140202833862815) (lf 70926620958785)) (node (node (lf 14161240211) (lf 974862) (lf 14161240211) (lf 14161240211)) (node (lf 68723839311925) (lf 17180917792) (lf 68723839311925) (lf 68723839311925)) (lf 8121032805) (lf 3359031)) (node (node (lf 120956816408724) (lf 140754065293416) (lf 120956816408724) (lf 120956816408724)) (node (lf 1728707) (lf 140750642741316) (lf 1728707) (lf 1728707)) (lf 17248952559) (lf 3187075)) (node (node (lf 1333096278779019300) (lf 882790193923571726) (lf 1333096278779019300) (lf 1333096278779019300)) (lf 1744981) (lf 17114816699) (lf 954857688331354156))) (node (node (node (lf 1335443) (lf 1144046257217454192) (lf 1335443) (lf 1335443)) (node (lf 1515687) (lf 129752305074196) (lf 1515687) (lf 1515687)) (lf 70925010214945) (lf 3162371)) (node (node (lf 7822122132367603810436) (lf 10335739930) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 139101174472861) (lf 882795692287361060) (lf 139101174472861) (lf 139101174472861)) (lf 68727060930667) (lf 3506497)) (node (node (lf 122058542669978) (lf 9932275724) (lf 122058542669978) (lf 122058542669978)) (node (lf 8486466157489704943750) (lf 15838576720) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 2023635) (lf 774702708119928856)) (node (node (lf 1342130966965370914) (lf 990882084149297166) (lf 1342130966965370914) (lf 1342130966965370914)) (lf 12618104422856248672278) (lf 141304224768221) (lf 1008908580441292858))) (node (node (node (lf 1543626759) (lf 8855446067257749012544) (lf 1543626759) (lf 1543626759)) (node (lf 4362543145) (lf 8117459189826991996954) (lf 4362543145) (lf 4362543145)) (lf 55531981545509) (lf 3293455)) (node (node (lf 14429642887) (lf 16577429564) (lf 14429642887) (lf 14429642887)) (node (lf 4228341791) (lf 8191345250811324891172) (lf 4228341791) (lf 4228341791)) (lf 9298226494919463764140) (lf 3490135)) (node (node (lf 15235063971) (lf 1153011673150554124) (lf 15235063971) (lf 15235063971)) (node (lf 1794255) (lf 15972810856) (lf 1794255) (lf 1794255)) (lf 16712114389) (lf 117658214293590)) (node (node (lf 129754989961380) (lf 108857020432398) (lf 129754989961380) (lf 129754989961380)) (lf 8255135771) (lf 9335178535360133824700) (lf 1135024763170685014))) (node (node (node (lf 147337511018500) (lf 9298276037806919712880) (lf 147337511018500) (lf 147337511018500)) (node (lf 94905178124558541550665754) (lf 1062939679260966944) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1099008066820260004) (lf 3326241)) (node (node (lf 1270064576834265106) (lf 16577708126) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 70922862567457) (lf 129754989428796) (lf 70922862567457) (lf 70922862567457)) (lf 9372026984762365821102) (lf 3309935)) (node (node (lf 6641602578041397330052) (lf 15838576652) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5302181903) (lf 8781713150650979549278) (lf 5302181903) (lf 5302181903)) (lf 13872528070710259515448) (lf 1080950781316562974)) (node (node (lf 1974445) (lf 1071977664975962126) (lf 1974445) (lf 1974445)) (lf 1567320846489067610) (lf 70927023841393) (lf 1144050654123114616)))) (node (node (node (node (lf 548899) (lf 864793393506025530) (lf 548899) (lf 548899)) (node (lf 103915996881045) (lf 7231970434992514236436) (lf 103915996881045) (lf 103915996881045)) (lf 9371954918371161129118) (lf 141304359002337)) (node (node (lf 10182836929063844724740) (lf 130853897093134) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11658900734477227950124) (lf 1062971565098647584) (lf 11658900734477227950124) (lf 11658900734477227950124)) (lf 7584161833) (lf 3522871)) (node (node (lf 18144022454287) (lf 103358119657484) (lf 18144022454287) (lf 18144022454287)) (node (lf 11953940565910645915652) (lf 122059079008326) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 958515) (lf 3441021)) (node (node (lf 1333122668064743460) (lf 107756703186958) (lf 1333122668064743460) (lf 1333122668064743460)) (lf 121510330785941) (lf 2072701) (lf 1116987274916986924))) (node (node (node (lf 2483134469) (lf 9371954882630858309662) (lf 2483134469) (lf 2483134469)) (node (lf 1466519) (lf 1062930883168501780) (lf 1466519) (lf 1466519)) (lf 15101313244) (lf 3514795)) (node (node (lf 2080579607) (lf 1071955127940530202) (lf 2080579607) (lf 2080579607)) (node (lf 139100905906333) (lf 8117459195324550135844) (lf 139100905906333) (lf 139100905906333)) (lf 68726792429613) (lf 3342661)) (node (node (lf 53328528793625) (lf 90162369658892) (lf 53328528793625) (lf 53328528793625)) (node (lf 7047094341) (lf 122052770775120) (lf 7047094341) (lf 7047094341)) (lf 1859763) (lf 1026904287253135384)) (node (node (lf 7315234853) (lf 1153011673150554126) (lf 7315234853) (lf 7315234853)) (lf 118211661586583) (lf 139105067049149) (lf 1135009370007896122))) (node (node (node (lf 1368199) (lf 9150666030031676768320) (lf 1368199) (lf 1368199)) (node (lf 8120639529) (lf 10335617050) (lf 8120639529) (lf 8120639529)) (lf 57731139018789) (lf 3375385)) (node (node (lf 10330428900450345598996) (lf 999906881429028932) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12953575599) (lf 8781650068370359042084) (lf 12953575599) (lf 12953575599)) (lf 62129856929839) (lf 3277149)) (node (node (lf 55528357437477) (lf 13153894412) (lf 55528357437477) (lf 55528357437477)) (node (lf 1925339) (lf 140753461313646) (lf 1925339) (lf 1925339)) (lf 16980549813) (lf 136349911965816)) (node (node (lf 7449468943) (lf 655374) (lf 7449468943) (lf 7449468943)) (lf 14832853147) (lf 115457101795695841518534718) (lf 1117015862219309152))) (node (node (node (lf 1216014782356905990) (lf 12012601356) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 855787295844221082) (lf 107757508788256) (lf 855787295844221082) (lf 855787295844221082)) (lf 61029942616163) (lf 3424553)) (node (node (lf 102814874558611) (lf 2023528) (lf 102814874558611) (lf 102814874558611)) (node (lf 11806492703664705568800) (lf 1062952873401057340) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 70926084202605) (lf 3482023)) (node (node (lf 8412526040113556504708) (lf 120953259130892) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 14966972615) (lf 1153058410315284664) (lf 1144001176099864606)) (node (node (lf 1080969475363537064) (lf 1071978764487606286) (lf 1080969475363537064) (lf 1080969475363537064)) (lf 123709890928797) (lf 70927023808577) (lf 8855148807692109463576)))) (node (node (node (node (lf 1204357) (lf 1008923974744932438) (lf 1204357) (lf 1204357)) (node (lf 9002857885867424759956) (lf 108861583835156) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 70925010329693) (lf 141304224751857)) (node (node (lf 117108525670547) (lf 1112496870032703508) (lf 117108525670547) (lf 117108525670547)) (node (lf 103916399665325) (lf 140746079141920) (lf 103916399665325) (lf 103916399665325)) (lf 909419) (lf 3178813)) (node (node (lf 52229017165839) (lf 114700) (lf 52229017165839) (lf 52229017165839)) (node (lf 1026937276495052932) (lf 140750776959046) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 679987) (lf 3408255)) (node (node (lf 1384613) (lf 122052099178510) (lf 1384613) (lf 1384613)) (lf 134705007206549) (lf 70926889492541) (lf 864786795295408174))) (node (node (node (lf 4630814725) (lf 8486529186987256873000) (lf 4630814725) (lf 4630814725)) (node (lf 1368215) (lf 8117306067439661121562) (lf 1368215) (lf 1368215)) (lf 15504023779) (lf 3195149)) (node (node (lf 10268893331) (lf 846775147242684452) (lf 10268893331) (lf 10268893331)) (node (lf 9298023808194401632412) (lf 11006509092) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 13429788191944845590572) (lf 3293515)) (node (node (lf 1297089471455674392) (lf 122052099178508) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 876611) (lf 129757136912476) (lf 876611) (lf 876611)) (lf 8121131109) (lf 86871888715806)) (node (node (lf 33538124849165) (lf 990895278289027086) (lf 33538124849165) (lf 33538124849165)) (lf 1108007568553853078) (lf 141304224522429) (lf 1008911878976176192))) (node (node (node (lf 1253509) (lf 9372062987713613070400) (lf 1253509) (lf 1253509)) (node (lf 16711622837) (lf 999883786651680794) (lf 16711622837) (lf 16711622837)) (lf 130307497681093) (lf 3162395)) (node (node (lf 10268893333) (lf 999907980940656710) (lf 10268893333) (lf 10268893333)) (node (lf 12819325087) (lf 107764756545596) (lf 12819325087) (lf 12819325087)) (lf 110620845065368920025317422) (lf 3318163)) (node (node (lf 88255274414894044026257412) (lf 1062958370958917644) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14832738501) (lf 9445732885811436437596) (lf 14832738501) (lf 14832738501)) (lf 991351) (lf 878296495940796446)) (node (node (lf 1433773) (lf 14898937870) (lf 1433773) (lf 1433773)) (lf 14698569883) (lf 140204578824415) (lf 1117018061242564708))) (node (node (node (lf 1543675923) (lf 417804) (lf 1543675923) (lf 1543675923)) (node (lf 1548349) (lf 655392) (lf 1548349) (lf 1548349)) (lf 1108012517094375590) (lf 3195179)) (node (node (lf 8043618172539944263818) (lf 999920075568562268) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 141300197728441) (lf 999906875724660804) (lf 141300197728441) (lf 141300197728441)) (lf 70926084186217) (lf 3539315)) (node (node (lf 6912548903) (lf 1071978764487606284) (lf 6912548903) (lf 6912548903)) (lf 1513271053890756686) (lf 2056315) (lf 864783496760524840)) (node (node (lf 417811) (lf 1071986461069115406) (lf 417811) (lf 417811)) (lf 9298167940976811278492) (lf 70926889590897) (lf 1026913084487008296))))) (node (node (node (node (node (lf 286725) (lf 837764099160358956) (lf 286725) (lf 286725)) (node (lf 1482805) (lf 9932374036) (lf 1482805) (lf 1482805)) (lf 105785658228184424664121374) (lf 70926889394241)) (node (node (lf 10403094675) (lf 135802974158862) (lf 10403094675) (lf 10403094675)) (node (lf 68723570860085) (lf 852000) (lf 68723570860085) (lf 68723570860085)) (lf 7047274537) (lf 3424565)) (node (node (lf 121508719730843) (lf 1062971569863491678) (lf 121508719730843) (lf 121508719730843)) (node (lf 581699) (lf 13154189380) (lf 581699) (lf 581699)) (lf 13577380161132323209296) (lf 3449251)) (node (node (lf 15503515783) (lf 81366008102926) (lf 15503515783) (lf 15503515783)) (lf 14698602707) (lf 16980599019) (lf 810742500255236140))) (node (node (node (lf 1204363) (lf 1080989265364385892) (lf 1204363) (lf 1204363)) (node (lf 93696104730989123072213014) (lf 120956211920916) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 70925010313297) (lf 9482770506746634698944)) (node (node (lf 117110136316053) (lf 882803943590625306) (lf 117110136316053) (lf 117110136316053)) (node (lf 106115557138605) (lf 846766896878944292) (lf 106115557138605) (lf 106115557138605)) (lf 16040943843) (lf 3408193)) (node (node (lf 122608365592731) (lf 130849265795084) (lf 122608365592731) (lf 122608365592731)) (node (lf 963883583311200390) (lf 14764703824) (lf 963883583311200390) (lf 963883583311200390)) (lf 2007251) (lf 94567328669740)) (node (node (lf 1342130966160048162) (lf 891802890870751246) (lf 1342130966160048162) (lf 1342130966160048162)) (lf 1098995421161226388) (lf 114852675792889672658419772) (lf 1008905281906409524))) (node (node (node (lf 13221666949) (lf 8412526040109193527340) (lf 13221666949) (lf 13221666949)) (node (lf 3825639465) (lf 107762474844186) (lf 3825639465) (lf 3825639465)) (lf 8634112179769926238370) (lf 3162383)) (node (node (lf 14429642899) (lf 1062947929356861476) (lf 14429642899) (lf 14429642899)) (node (lf 4362592303) (lf 129753378816036) (lf 4362592303) (lf 4362592303)) (lf 9298240007368016167084) (lf 3391829)) (node (node (lf 319523) (lf 891802890870751244) (lf 319523) (lf 319523)) (node (lf 1794253) (lf 130856782774366) (lf 1794253) (lf 1794253)) (lf 7852433461) (lf 102265051504698)) (node (node (lf 15906218149) (lf 990899676335603726) (lf 15906218149) (lf 15906218149)) (lf 6241869851) (lf 9445872513900345131228) (lf 1144019867797536832))) (node (node (node (lf 17985282052) (lf 9372063005305799114848) (lf 17985282052) (lf 17985282052)) (node (lf 1531963) (lf 11006148640) (lf 1531963) (lf 1531963)) (lf 130307497435301) (lf 3178785)) (node (node (lf 1270046982769172498) (lf 974928) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 1581121) (lf 120958896275516) (lf 1581121) (lf 1581121)) (lf 9372026984762366017742) (lf 3195245)) (node (node (lf 125905424130181) (lf 14764703756) (lf 125905424130181) (lf 125905424130181)) (node (lf 7449747535) (lf 1062971565098729566) (lf 7449747535) (lf 7449747535)) (lf 2023655) (lf 963857191004717086)) (node (node (lf 1417385) (lf 999920069864292366) (lf 1417385) (lf 1417385)) (lf 68725718605909) (lf 9445881521099733975230) (lf 1135039056821846128)))) (node (node (node (node (lf 548871) (lf 837768497206870068) (lf 548871) (lf 548871)) (node (lf 93091568007182266614972436) (lf 738671708118220820) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 140202699579551) (lf 70926084087873)) (node (node (lf 7748434236364146507923) (lf 120958292295694) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 68723839311917) (lf 120953259130912) (lf 68723839311917) (lf 68723839311917)) (lf 7047258153) (lf 3408183)) (node (node (lf 120958896808090) (lf 84664140283916) (lf 120958896808090) (lf 120958896808090)) (node (lf 1859779) (lf 999906876395864132) (lf 1859779) (lf 1859779)) (lf 17248952557) (lf 3219847)) (node (node (lf 10920940896786378440740) (lf 10334978062) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 51132995510293) (lf 16846250171) (lf 963864887586111532))) (node (node (node (lf 7158066364012550996100) (lf 1135043456009207928) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1515671) (lf 130851816718356) (lf 1515671) (lf 1515671)) (lf 12987084341976450695200) (lf 3227907)) (node (node (lf 7822230218758660702340) (lf 990890334647713818) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 103915996946589) (lf 107763145932836) (lf 103915996946589) (lf 103915996946589)) (lf 68726792478821) (lf 3522881)) (node (node (lf 122058542669974) (lf 738675003700232204) (lf 122058542669974) (lf 122058542669974)) (node (lf 5436399685) (lf 15972810832) (lf 5436399685) (lf 5436399685)) (lf 2056419) (lf 837753102903230488)) (node (node (lf 1417261) (lf 999889283538255886) (lf 1417261) (lf 1417261)) (lf 12618104422856248573974) (lf 141304224768189) (lf 1026922978950807610))) (node (node (node (lf 2617368583) (lf 9150593972437638709312) (lf 2617368583) (lf 2617368583)) (node (lf 4362543129) (lf 891797395594592282) (lf 4362543129) (lf 4362543129)) (lf 64328745951333) (lf 3326223)) (node (node (lf 7895918115861830975622) (lf 891820490371940420) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8523341871) (lf 8707854084876131860516) (lf 8523341871) (lf 8523341871)) (lf 9298240007367613317292) (lf 3539287)) (node (node (lf 1017911383462019235) (lf 891816085010481164) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1925327) (lf 17180917864) (lf 1925327) (lf 1925327)) (lf 16712114357) (lf 123155772432480)) (node (node (lf 1433647) (lf 13288128526) (lf 1433647) (lf 1433647)) (lf 14967087323) (lf 2089087) (lf 1144031962425442390))) (node (node (node (lf 25840603750407) (lf 9372063014101892137072) (lf 25840603750407) (lf 25840603750407)) (node (lf 105016045559963) (lf 1071946878649925664) (lf 105016045559963) (lf 105016045559963)) (lf 1099004218327990436) (lf 3227941)) (node (node (lf 87421711769747) (lf 852019) (lf 87421711769747) (lf 87421711769747)) (node (lf 11806208975238779568160) (lf 130854501072956) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 9372026984762097385646) (lf 3342703)) (node (node (lf 8412526040113757855906) (lf 15972810764) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 7449862223) (lf 9445804952201567518828) (lf 7449862223) (lf 7449862223)) (lf 13872496543863466164280) (lf 1080971123556745246)) (node (node (lf 1581225) (lf 1153042459476590606) (lf 1581225) (lf 1581225)) (lf 1567320846287716436) (lf 70927023841345) (lf 1144052853146370172)))) (node (node (node (node (lf 9518817198302440767492) (lf 1008908581582143546) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 134702859460773) (lf 103364025614356) (lf 134702859460773) (lf 134702859460773)) (lf 9371950412022486253726) (lf 141304359002305)) (node (node (lf 10182981044251920580612) (lf 140749501890574) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11658900736126696718380) (lf 1071978764487606304) (lf 11658900736126696718380) (lf 11658900736126696718380)) (lf 8121032745) (lf 3391803)) (node (node (lf 52229017165851) (lf 107756703039500) (lf 52229017165851) (lf 52229017165851)) (node (lf 125908377247941) (lf 13288407110) (lf 125908377247941) (lf 125908377247941)) (lf 974931) (lf 3539325)) (node (node (lf 11342766245) (lf 5368971278) (lf 11342766245) (lf 11342766245)) (lf 117112149942421) (lf 68727732019293) (lf 1135001673426501676))) (node (node (node (lf 4630618117) (lf 8264916056523206393896) (lf 4630618117) (lf 4630618117)) (node (lf 1564839) (lf 10335027226) (lf 1564839) (lf 1564839)) (lf 140752589668572) (lf 3547567)) (node (node (lf 1677910023) (lf 417824) (lf 1677910023) (lf 1677910023)) (node (lf 7084401006900703232156) (lf 8191246171619522560036) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 13429788193594314408036) (lf 3162443)) (node (node (lf 53330676293663) (lf 5368971276) (lf 53330676293663) (lf 53330676293663)) (node (lf 745551) (lf 140746079141968) (lf 745551) (lf 745551)) (lf 1728691) (lf 1080947482781679640)) (node (node (lf 4094009357) (lf 882808885621522446) (lf 4094009357) (lf 4094009357)) (lf 122609976533143) (lf 141304224719037) (lf 1144016569262653498))) (node (node (node (lf 1630343) (lf 9298239982621621616704) (lf 1630343) (lf 1630343)) (node (lf 12953526453) (lf 129752707727386) (lf 12953526453) (lf 12953526453)) (lf 64328745918533) (lf 3408153)) (node (node (lf 1261038683667218452) (lf 107764152860740) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 12953575583) (lf 8781713118765142343716) (lf 12953575583) (lf 12953575583)) (lf 69826572574767) (lf 3342685)) (node (node (lf 55528894308389) (lf 108857020432396) (lf 55528894308389) (lf 55528894308389)) (node (lf 1794187) (lf 999920070535397468) (lf 1794187) (lf 1794187)) (lf 16443547861) (lf 138548935221372)) (node (node (lf 16040452263) (lf 122052099571726) (lf 16040452263) (lf 16040452263)) (lf 14967070931) (lf 141304358985951) (lf 1135030260728823904))) (node (node (node (lf 1216014783430647814) (lf 98416625664012) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1126004373065261234) (lf 13153894432) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 131407143526599) (lf 3457321)) (node (node (lf 102815008776339) (lf 15839158380) (lf 102815008776339) (lf 102815008776339)) (node (lf 12953575613) (lf 891820483728162884) (lf 12953575613) (lf 12953575613)) (lf 62129856946257) (lf 3539313)) (node (node (lf 8412526040113757855876) (lf 1071977664975962124) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 16040714439) (lf 1153058410315284664) (lf 774711504212951080)) (node (node (lf 434227) (lf 129749620686862) (lf 434227) (lf 434227)) (lf 139103322218653) (lf 70927023743073) (lf 774706007795662878)))) (node (node (node (node (lf 1335429) (lf 1080987066341130336) (lf 1335429) (lf 1335429)) (node (lf 9002839869819446395028) (lf 891794097059708948) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 53332690051105) (lf 141304224751809)) (node (node (lf 117110136283283) (lf 891811142442729492) (lf 117110136283283) (lf 117110136283283)) (node (lf 103916399665309) (lf 1071986461069115424) (lf 103916399665309) (lf 103916399665309)) (lf 1007723) (lf 3277117)) (node (node (lf 17044242358287) (lf 120952453185548) (lf 17044242358287) (lf 17044242358287)) (node (lf 8412670172895966150788) (lf 990900776652734534) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 111830139851395718072385586) (lf 3441023)) (node (node (lf 12416524453) (lf 6979584014) (lf 12416524453) (lf 12416524453)) (lf 134704470204565) (lf 70926889361469) (lf 1008901983371526190))) (node (node (node (lf 1220741) (lf 8855464068462118993960) (lf 1220741) (lf 1220741)) (node (lf 2023575) (lf 8707601877799440515098) (lf 2023575) (lf 2023575)) (lf 15772459235) (lf 3244301)) (node (node (lf 10671562903) (lf 891811143516471332) (lf 10671562903) (lf 10671562903)) (node (lf 9298010295745849426076) (lf 999889283538616356) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 139104396091621) (lf 3178833)) (node (node (lf 1297089473536073758) (lf 6979584012) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 876635) (lf 130856648556636) (lf 876635) (lf 876635)) (lf 8121131093) (lf 92369446854696)) (node (node (lf 59927477723173) (lf 103361072824334) (lf 59927477723173) (lf 59927477723173)) (lf 1794139) (lf 139104664527069) (lf 1026926277485690944))) (node (node (node (lf 1384581) (lf 9372081002112122585152) (lf 1384581) (lf 1384581)) (node (lf 12953526425) (lf 1062934181703385114) (lf 12953526425) (lf 12953526425)) (lf 130307497681061) (lf 3195163)) (node (node (lf 12416393365) (lf 135802974437446) (lf 12416393365) (lf 12416393365)) (node (lf 17114325179) (lf 108864268189756) (lf 17114325179) (lf 17114325179)) (lf 110621361578709332567638062) (lf 3342687)) (node (node (lf 125905424130211) (lf 1153030364848504844) (lf 125905424130211) (lf 125905424130211)) (node (lf 15906480325) (lf 1062970465587101788) (lf 15906480325) (lf 15906480325)) (lf 1040503) (lf 783713205909569566)) (node (node (lf 1433769) (lf 851982) (lf 1433769) (lf 1433769)) (lf 16846119067) (lf 140204578824383) (lf 1135032459752079460))) (node (node (node (lf 1812111379) (lf 1466380) (lf 1812111379) (lf 1812111379)) (node (lf 35738222026805) (lf 122052099571744) (lf 35738222026805) (lf 35738222026805)) (lf 1108016365720617126) (lf 3244331)) (node (node (lf 8043618171440365453450) (lf 120954265862236) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 17248559293) (lf 107759119499332) (lf 17248559293) (lf 17248559293)) (lf 62129722695761) (lf 3252619)) (node (node (lf 3154436131) (lf 129749620686860) (lf 3154436131) (lf 3154436131)) (lf 5839167571) (lf 8523849851) (lf 1026913083346157608)) (node (node (lf 1482931) (lf 1153052355081388046) (lf 1482931) (lf 1482931)) (lf 9298154428528259072156) (lf 70926889590881) (lf 1080956280015552552))))) (node (node (node (node (node (lf 548869) (lf 864785696924631084) (lf 548869) (lf 548869)) (node (lf 33538661720085) (lf 1062930883167911956) (lf 33538661720085) (lf 33538661720085)) (lf 140202833862871) (lf 70926621089889)) (node (node (lf 14161191059) (lf 417806) (lf 14161191059) (lf 14161191059)) (node (lf 68723570860077) (lf 15838576672) (lf 68723570860077) (lf 68723570860077)) (lf 7584161893) (lf 3473717)) (node (node (lf 121508719730837) (lf 129749620686899) (lf 121508719730837) (lf 121508719730837)) (node (lf 1614019) (lf 129755526299716) (lf 1614019) (lf 1614019)) (lf 141303419363565) (lf 3473785)) (node (node (lf 8486285992611741450374) (lf 891794094777597966) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 14430134419) (lf 16980599003) (lf 837764098019508268))) (node (node (node (lf 1335435) (lf 1117024659453182064) (lf 1335435) (lf 1335435)) (node (lf 1515699) (lf 122055723565076) (lf 1515699) (lf 1515699)) (lf 53332555735073) (lf 9482770504547611443392)) (node (node (lf 117110136348821) (lf 891811142845382682) (lf 117110136348821) (lf 117110136348821)) (node (lf 106115557138589) (lf 8707709969688055742500) (lf 106115557138589) (lf 106115557138589)) (lf 16846282987) (lf 3440961)) (node (node (lf 104464276209814) (lf 140746078404620) (lf 104464276209814) (lf 104464276209814)) (node (lf 1035941177349128326) (lf 14898937936) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 2007219) (lf 85772108652568)) (node (node (lf 1342130966965370924) (lf 90165322481678) (lf 1342130966965370924) (lf 1342130966965370924)) (lf 1098999269653250196) (lf 114852675792889672658288700) (lf 1026919680415924276))) (node (node (node (lf 13221798021) (lf 8855446056262632734764) (lf 13221798021) (lf 13221798021)) (node (lf 3825639449) (lf 891797393983979546) (lf 3825639449) (lf 3825639449)) (lf 1876069) (lf 3211535)) (node (node (lf 10671546503) (lf 891816092325429308) (lf 10671546503) (lf 10671546503)) (node (lf 4362592287) (lf 130852890460196) (lf 4362592287) (lf 4362592287)) (lf 8855504637150434525356) (lf 3359063)) (node (node (lf 811043) (lf 90165322481676) (lf 811043) (lf 811043)) (node (lf 1925325) (lf 140752387571806) (lf 1925325) (lf 1925325)) (lf 16980582645) (lf 105563586388032)) (node (node (lf 15906349229) (lf 999906875724562446) (lf 15906349229) (lf 15906349229)) (lf 6376087579) (lf 9445872513900345131196) (lf 1026937272601968724))) (node (node (node (lf 147337511018500) (lf 9150621013826612281444) (lf 147337511018500) (lf 147337511018500)) (node (lf 4094124059) (lf 990882084149297184) (lf 4094124059) (lf 4094124059)) (lf 134705543946405) (lf 3211553)) (node (node (lf 1270064574955216914) (lf 2023504) (lf 1270064574955216914) (lf 1270064574955216914)) (node (lf 35738356260897) (lf 122058407919676) (lf 35738356260897) (lf 35738356260897)) (lf 9372026984762366017710) (lf 3309933)) (node (node (lf 125906229502117) (lf 14898937868) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436465167) (lf 1071978764487688286) (lf 5436465167) (lf 5436465167)) (lf 2023639) (lf 1008893187278503966)) (node (node (lf 16174653609) (lf 120953259130894) (lf 16174653609) (lf 16174653609)) (lf 68725987057749) (lf 2105473) (lf 1144046256076603504)))) (node (node (node (node (lf 286739) (lf 864790094971142196) (lf 286739) (lf 286739)) (node (lf 103916265447589) (lf 90169885884436) (lf 103916265447589) (lf 103916265447589)) (lf 9371954918371161194702) (lf 141304359002361)) (node (node (lf 1220629) (lf 122057803939854) (lf 1220629) (lf 1220629)) (node (lf 11658630518499585720364) (lf 1062970465587003424) (lf 11658630518499585720364) (lf 11658630518499585720364)) (lf 8121098345) (lf 3424567)) (node (node (lf 120958896808084) (lf 2147598348) (lf 120958896808084) (lf 120958896808084)) (node (lf 1613893) (lf 13288210502) (lf 1613893) (lf 1613893)) (lf 974965) (lf 3391869)) (node (node (lf 1333122667058085924) (lf 90162369658894) (lf 1333122667058085924) (lf 1333122667058085924)) (lf 12544308438262509879316) (lf 16846119099) (lf 1008900883859898412))) (node (node (node (lf 1089541) (lf 8855211861385427648542) (lf 1089541) (lf 1089541)) (node (lf 1564851) (lf 140747421515796) (lf 1564851) (lf 1564851)) (lf 12987084341976450596896) (lf 3293443)) (node (node (lf 7822230220957683957892) (lf 999897533902471194) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 139100905971885) (lf 891802891542118436) (lf 139100905971885) (lf 139100905971885)) (lf 68727060930661) (lf 3547567)) (node (node (lf 999903581552459926) (lf 10334978060) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 7047012421) (lf 17180917840) (lf 7047012421) (lf 7047012421)) (lf 2056403) (lf 864774700667502616)) (node (node (lf 4094009381) (lf 1062939679260966926) (lf 4094009381) (lf 4094009381)) (lf 103367511432038389123694614) (lf 139105067180253) (lf 1080966174479351866))) (node (node (node (lf 4764852231) (lf 9298167925027583557696) (lf 4764852231) (lf 4764852231)) (node (lf 8120705081) (lf 10335420442) (lf 8120705081) (lf 8120705081)) (lf 59930430971973) (lf 3227925)) (node (node (lf 1253401) (lf 13154803780) (lf 1253401) (lf 1253401)) (node (lf 8523341855) (lf 8781641061171104284708) (lf 8523341855) (lf 8523341855)) (lf 1957999) (lf 3178845)) (node (node (lf 1351717) (lf 12616957964) (lf 1351717) (lf 1351717)) (node (lf 1695883) (lf 130857722298476) (lf 1695883) (lf 1695883)) (lf 16980549861) (lf 125354795688036)) (node (node (lf 3154436111) (lf 108858631045134) (lf 3154436111) (lf 3154436111)) (lf 14832853203) (lf 115457138711704186634747966) (lf 1026943869671735392))) (node (node (node (lf 43433863536647) (lf 9372081028500401651824) (lf 43433863536647) (lf 43433863536647)) (node (lf 138001528627387) (lf 12616957984) (lf 138001528627387) (lf 138001528627387)) (lf 9003074083391570215076) (lf 3309861)) (node (node (lf 102815008792731) (lf 1466472) (lf 102815008792731) (lf 102815008792731)) (node (lf 11806492703664705601592) (lf 140750105870396) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 1974385) (lf 3441009)) (node (node (lf 8412490009117514285188) (lf 17180917772) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 6375989263) (lf 13872528070710259417144) (lf 1116979578335592478)) (node (node (lf 1974441) (lf 122052770775054) (lf 1974441) (lf 1974441)) (lf 1567320846489067604) (lf 70927023808625) (lf 1008892088639291416)))) (node (node (node (node (lf 1106053) (lf 1008911880117026880) (lf 1106053) (lf 1106053)) (node (lf 134702322458773) (lf 107762072190996) (lf 134702322458773) (lf 134702322458773)) (lf 1843297) (lf 141304358969569)) (node (node (lf 10182981059645083369476) (lf 806234503185203220) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 106115557187765) (lf 129749620686880) (lf 106115557187765) (lf 106115557187765)) (lf 7449976939) (lf 3440955)) (node (node (lf 18144022421519) (lf 108856348885004) (lf 18144022421519) (lf 18144022421519)) (node (lf 954875284410613892) (lf 129755660517446) (lf 954875284410613892) (lf 954875284410613892)) (lf 1007699) (lf 3359103)) (node (node (lf 1384615) (lf 262158) (lf 1384615) (lf 1384615)) (lf 134705007206597) (lf 68727732019261) (lf 1144008872681259052))) (node (node (node (lf 2483200005) (lf 8855211866882985787432) (lf 2483200005) (lf 2483200005)) (node (lf 1564823) (lf 84669374922778) (lf 1564823) (lf 1564823)) (lf 17181712606) (lf 3383707)) (node (node (lf 5838675991) (lf 1466400) (lf 5838675991) (lf 5838675991)) (node (lf 9298023808194401697964) (lf 8707755005684329529380) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 13429734148749317144620) (lf 3195211)) (node (node (lf 53330676293657) (lf 262156) (lf 53330676293657) (lf 53330676293657)) (node (lf 876623) (lf 122060555403356) (lf 876623) (lf 876623)) (lf 9224480056518695862450) (lf 1116976279800709144)) (node (node (lf 7315365933) (lf 891816085010481166) (lf 7315365933) (lf 7315365933)) (lf 1108007568553951382) (lf 141304224653533) (lf 954868683447631936))) (node (node (node (lf 13355901063) (lf 9372026958916594040896) (lf 13355901063) (lf 13355901063)) (node (lf 12416622761) (lf 130852219371546) (lf 12416622761) (lf 12416622761)) (lf 59930162274341) (lf 3424537)) (node (node (lf 1261038684137005078) (lf 13289021510) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 17114341567) (lf 9445795905419894161444) (lf 17114341567) (lf 17114341567)) (lf 69826438324271) (lf 3162463)) (node (node (lf 88253503491431971867082756) (lf 13288128524) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1925259) (lf 8707863122861712195676) (lf 1925259) (lf 1925259)) (lf 16443547829) (lf 139648446849150)) (node (node (lf 16040583343) (lf 6979977230) (lf 16040583343) (lf 16040583343)) (lf 16846151899) (lf 141304358887647) (lf 1144037459983581280))) (node (node (node (lf 1216014783430770703) (lf 108856349188108) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1126003273486450842) (lf 108857020432416) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 131407143297191) (lf 3522857)) (node (node (lf 6862900449933387776138) (lf 15972810803) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 17248559295) (lf 108864805060676) (lf 17248559295) (lf 17248559295)) (lf 62129856913489) (lf 3391859)) (node (node (lf 1368103) (lf 122052770775052) (lf 1368103) (lf 1368103)) (lf 16040845519) (lf 136905708437688) (lf 783718703467708456)) (node (node (lf 483379) (lf 130849266532366) (lf 483379) (lf 483379)) (lf 139103053717661) (lf 70927023743041) (lf 1008893188419354654)))) (node (node (node (node (lf 1138823) (lf 1117015863360159840) (lf 1138823) (lf 1138823)) (node (lf 9002857884217955877012) (lf 9932767252) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 70925010329681) (lf 141304224555201)) (node (node (lf 99516339658901) (lf 12013699092) (lf 99516339658901) (lf 99516339658901)) (node (lf 139100906021045) (lf 7231970443788607258660) (lf 139100906021045) (lf 139100906021045)) (lf 16040960235) (lf 3309885)) (node (node (lf 34636696870927) (lf 122052099031052) (lf 34636696870927) (lf 34636696870927)) (node (lf 1630279) (lf 999907975907491910) (lf 1630279) (lf 1630279)) (lf 2023669) (lf 3506559)) (node (node (lf 1515689) (lf 129749620097038) (lf 1515689) (lf 1515689)) (lf 1098999269653364932) (lf 68727329366109) (lf 1026916381881040942))) (node (node (node (lf 1351813) (lf 9150611973642008690728) (lf 1351813) (lf 1351813)) (node (lf 9076653869361316282518) (lf 7231970438291049119770) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 15369789603) (lf 3260685)) (node (node (lf 10268893319) (lf 12013830180) (lf 10268893319) (lf 10268893319)) (node (lf 9298023808193998979228) (lf 120957285662756) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 132507057823949) (lf 3211601)) (node (node (lf 1297089473536073752) (lf 129749620097036) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 1486246157188972610) (lf 140752253354076) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 8121131061) (lf 94568470110252)) (node (node (lf 59926403915789) (lf 1153024867290284046) (lf 59926403915789) (lf 59926403915789)) (lf 6376104027) (lf 139104664527037) (lf 1080969473014235200))) (node (node (node (lf 1384601) (lf 9150666047623862812768) (lf 1384601) (lf 1384601)) (node (lf 16711688377) (lf 1071941381092343834) (lf 16711688377) (lf 16711688377)) (lf 125909316706469) (lf 3244315)) (node (node (lf 101165338640532) (lf 1062958375723958342) (lf 101165338640532) (lf 101165338640532)) (node (lf 12819226783) (lf 8117459208518689669180) (lf 12819226783) (lf 12819226783)) (lf 140203907735783) (lf 3440993)) (node (node (lf 125906229436579) (lf 655372) (lf 125906229436579) (lf 125906229436579)) (node (lf 15906611405) (lf 1071977664976060508) (lf 15906611405) (lf 15906611405)) (lf 974935) (lf 810734803673841694)) (node (node (lf 1581231) (lf 15838576654) (lf 1581231) (lf 1581231)) (lf 9224371956933029675162) (lf 140203773386943) (lf 1144039659006836836))) (node (node (node (lf 1812127763) (lf 974860) (lf 1812127763) (lf 1812127763)) (node (lf 35738222026797) (lf 6979977248) (lf 35738222026797) (lf 35738222026797)) (lf 66527500755045) (lf 3309867)) (node (node (lf 8043618172539877081226) (lf 1153042462899437660) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 17248559289) (lf 1153029265336959044) (lf 17248559289) (lf 17248559289)) (lf 70926084186193) (lf 3375481)) (node (node (lf 15503532199) (lf 130849266532364) (lf 15503532199) (lf 15503532199)) (lf 14430150867) (lf 8389615675) (lf 1116985075893731368)) (node (node (lf 1532083) (lf 7231817312605183361044) (lf 1532083) (lf 1532083)) (lf 1826911) (lf 70926889590849) (lf 1116985077034582056))))))
set_option maxRecDepth 524288 in
private def p19921 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc1c18e431b860e0c6a0a6c20102992dc62b38b70876f159c1db43bb8ace0eea38cc30718950b1e163871897bb01f45ee806a830f11dc0c34c4b808e0d6c1cb8467063931261ba8358879f0f441e746eb8db61baa18cc30706312ffe24c81b917fd014e0288053047d311e35f8b8b8c7601920bac2250a3a2e2c346416d82ea00740b643cf879e14da622c6310cc51a4e11286af0d251976386865c8c771c3431d4c4386160d62620c5a3097130fe21483ea93db166c2d189ec987b03ac00781a898770dfc29b46f78dee147261cc02302dd30de1f48c358da21afa372c6e50e1a1afa619c397072230aa5ecc56717b1193e37e864e986301f407546c98e0a1b2213ac1ff04e930be131823e8cd71a843354c2d86b230ae25384a50a6d30a62eb84ea984f154429b4c258b1209d2611c30d0a6d30861cc80aa9807037411f4bdf866a2f7a374c30718051a76374869c8c871a8432146698dd219a2368c70d0da10ee62b383b8983b0f342eb8c1c983f0f3460ec4310825306e0318085176530662b385630829305e0ce8060982b300403e8bdc8cc31ba433045b5808201822d6c5ad0b6a14da609c055064d304628584ea981330240334c0f8b46070425c8c0d96f601a21a1c3430692302e1018201005930265bd84b8980f2cdc2138a82980b03740304c03808a0d6c1cc8316980300c40324bff80622ff60358b7b096d1b9e36d86e697f703141db468b8ac60b7434545e58ac617925fcc57d0aba17ac26a85ce97ef07f404f825904352f0e031827383fe09ca5dbc7b30bfe1ec23e2cbb717861f0c2f487c4978717cc2ff87ec8fc72f0c3e087e90c061f8a5f1c1cf17391f4e0a18b788c0b2f8c09586050fa51dbe3b187710bfe1dba5fac6430d421b0a5f9c0630ec61ea4139c2db04e515e62b08578850f1d14143873e97e31d0439f81a10e892fbe3ae875903421d825e7c355069e104c398840e978f1c3437247eb8bee18243f54bb99772082a2bac2630ae91cc603182d50192049a394c7290f762f3c3984729978e1ca43974bc7826e2f1a5f6c029004e006400f834f01822e825f5c5e90bf61f9a5f4c7eb0bd61f8a5f3c465099509ae0fb826a97cb018c3b9c22d0452049a38cc2c305921d8434487728e2f1c6438b4be382561f025f0c3c70242039a5efc07d01cd2f760738bdb8cb618e25ecc0c906fe0ee2359c6430d421aca5ebc6d70e161af2342c7050d091ca609a8728979f04c409b876697932f243cb4bcd80c60a7c5d84bc98f1217cc3c94bc582c6131a3ebc7530bde1d5a380c701041515ce2b085728fa315842ba47818fc61fac2fa87d28c6718cc3e887e30c161efa319c6330f02181c3dd47818c12182c3e843a78f020e9a363cbc90c0e17c43f3456d8ab614f41be856d179e1b1a3c0cbc50fad1dee3c085ff0ef51a2616e8bcc8c6b18d4344420b83ea082a2f0c5630b061782362c7110d892f563a386090ea12f4e3aa85ff0e8d19661fa865897a307f415482550aa6086a32cc0630cb12f3e38c86fe97872f0c2ff85fb0f7d2f0e3f286090f851f86098840b0ee105ee0bb817b02f21f843d184df05c20762379c2530ab62f0a33ac6f30ce9102e031840b02512f3603181ff0b1609e23e5c7550bf61d423b2c0b701661d92097c0b701661f2c09787708faf1f1430587d697971a9c381c7050e052f263e885ef0fad2f1e0998762843f07f410f4bc58be217cc3dd42d180c607fc1684bc3832215b4383c6750de61c1a5e0c1fd04aa086a380c6830e0104ae09587d50bfe1eea095c5fd0c161f0a094c129046e04aa5dfc13b0c761c34333412f85c604ba356c6350d59195e382865685a30b44139412f80c603240974bbd8ac2153412d857297771a0c32a4bb98d4a1a0e38886828d17162c2f246378c6e1a2c1124b898d4e19ce38286728f0b08945c486528de31bcc3784659855604322e4c5830b921712319c7c10c1a1f4a0aac6330cb104be206812e82a707fc2b1858b0a6d05460aa815302a21e9a0aac79102aa1e1210cc1fd043108760fe821c976f1fa43f585ed0f81181630287e8976b06e424c84b88bc7160c2f146518dd219421d2c37f07492ece1e980f8976307fc2c48276975f159c060837f076d2eb60ff8272975715442e54b9d858a0bcc1128b890d4521b62b08b9c90d715940c0844308f114be290852f0745214e429886b0bda21b25d4c55508d12e9e30c82d70bc90bde17f82f7047d1ac637e86b0875b157c1d64ba584be15e2193c309064d17e62b082610af10e9e3f587d30bf21f021d0c3a10a4a0e9a5d1c5210a5e0e7a5d0c0bd017610441aa802c973f098c2bc4b9d84c615da5cdc183087611e25ccc5490ae119e63858678972f113c25b4b9584aa0c025c9c63f0da71ba436945c9838e172233fc1d300e918c6318867e8cdf1b6c3374b9187aa14da33dc70d0cf52e3e03a8b7d96fa19ea5c6c3d906b12de60198b7900cd15d62a3857497171c4437b4b898e321a2a5c3c6790e1618e25c2c04f00e92dce171858316e52e0e03a833703492e0631c86458e16191232dc70b0cb52dfe32e8b7d8e1a191a5bdc6e70db619025bcc15916ef18f4336c6fd0cd92dd622884b687cf0f9c2a085a68dc31b8c370437d86fa0eaa5b9c5630816184c2f2416582ba0594016417f82fe11e25b8c0c1076d2dbe121827d05dd) (ReplayFast.packedGroup 6 0x353e5f5804706393536402880304fa201a6a0c1c51a392bce0dc81b515e502fe0528d40817702fc05d802c9a9700d40334d4986ce01d2382c65b0c8a0dbc3824d478a0e34726a2c0c50059350e330863f00d535062ac821c899b0b140bc84cc973b05e45ce4ce586ce01da38ac53f19c918d631a87149a7f235c19888e29a7b15942b184e49a770cc41978af8993b010c0544be180fa2dfe64e886996fe2f82421c33306622bda41ec83d1086124c243883e908720f4421848d10d120f62478495091620f269cc49706ca1a3a69bc4ab0d1d34d625b8447063530462eb8c109a671bec0344d31878a039a697cc0117272e4c1f44d2d877e0d8c35a4d2b882e04ea692c63b0c8a34940324d2997ea0dea693c6410c96019c692c00100e52eee24c81a88b0f00d403244ad860600d41c680650c7218f431f868f0d621b4c2568312899b092c2c3420d841a2eec06a44c5898a0d1c2664ba78b06101c5d34b8987b203ea2c3c19105e72e2417945858b0a161c1ac4209859a0822691c017004605ca690c30706b60d625fec03308a22ff268fc5830c261712308ca971536166454644e18c220b8427085e2979717fc127856b17960bc268ec49f0991346e2c185e49a330f341bb83589a2f00cc0df806699c70004032471399c61c4a68ac265034d337e66f87109a270d4c2634c51873a3142063c377018d34461e283e89a1f18ec0dc806898f306c40a18c789a1b128c2508397072214da685c64d0d85342608980728fa706c43e94d078b6e0fe2682c6b701fd340e0a18158887f0c2421f843b005a0ca4193837317f5305e06e8c169a0310c41fd4cff86e62eba616c309185933f61b9832699f719146764cf98042018267bc3d9025933d624f84ea97bb2f743484cf387ae0f5466d4cf18076115c1894cef89321a3a676c04f06d601ca675c40307520c92616c375185933a624c81a499cf03f465280f899cb09242b44ce38ce60642670c07d1989337e16d80fc99bb0dfc1d143db87ba0f6c66dc45b08c214da66cc6d118cd335e6338cb50c9a1b5266ac18108860532669c03d07321c3c05580af0aae037410c454f8a9e11aa1b6c36d0d1d334612c821a999f0e4c64b4c67883a319a666c103010a03f2665c35901fa163413a4cc9810e331e1d883888d33057c016451d84d61a6428e4cc5822a0f1c0734ca386ba328a661cc9706b1318e1e2811318c6039a660cc2b17191b3624c81b903522e1c03446938d261b32650c309194132fe0888072997b00fc0cd80609977036c11f4cb980b208fa65ac36f196932de03e8094996b046c0394cb385b609d2658c04f06d6044c657c07317020192656c07901fd32ae1af85bd07360ff2654c49f171b018c5c64ca7822601c2652c2db0d6d328e2328c6a9943127c6244c9f8d662fa2328c0650ca218fa64ec36f024201da64dc0a90ab202aa64cc6470c76019a64bc4a3094214da64ac0a90156324e2ac8218992301f45f04c8f82d605bc231821a991b06c462bc49b0286315a645c30706ba0d62640c36f1901322612d8572990f021c1c44c85805605ba641c3db0a6d310e2de85af079e310c29b4c6b893e07146354c81824201ca63fc35f0b6e130a37dc6410c7218c432286fa98fb0d742328c4a98f7191c31d806898f318ac63bc63900d531d60238465063931ce21d847898e32e1c0d24c6f86fe0eda636c49f18d714242634c698cc20cfa633c3bf07d131961da80cc8c87190c03240c78bae103a061c0c3018e00b2631c6610c9201ca256c4ad07d931860a181a4971b0ddc5c64c5f862e31762aa846a98b701540164c59975e0c9262bc1d30349315631c806898a705240164c51872a14da627c03100d530961088052983b0cf41f54beb88be119c29b4be9871a0c4a5eec6eb09b52dbe32d83c516de039a5d0c65b078a03ac5b7c0110d1d1c4604280f88e1f0d6c022839906391c361ba83248e17019c2c5c00100e90b762c582dd04e91c160908be10dfb00240394197832e067c11f46fb80ea002c0d246f986b6312a37bc0bf17411b8e0188bdc8ba7179c2b9455f97d62fa2189c30306250ebe2af83ae8757157c1d5437d8abe0df22b5c55b0ad515be2ad856e8ad3156c2b445d18aba17422e7c55d0ba508262ae85ce83eb07d4104420d83ea083236dc2c316dd1ade0ff8c248d5f0ddc60e46998d5e1a6233bc6af0ced1a8638286b68d1b1c1434646818d421a02326c6a10c991ad638686b48d971b8c36546d78e221bda35dc7110e1d1a5638886948d3f1b6c34f462d8dfa18b2347c70b0d1d18ae385862a8d731c2c36b451d8df6147235bc6f90a390cfe35c833e8d6b1adc19f46918d760cfa347c6b5067d089634882248d1b1a3c112462f8d1a089200ac62f002918b631680148c5718ac00a4c4d80c604a25c2c36b1709312e02083188aeb15842ba4bf9859a2fe25fdc38717f5178e2b185e2974f158c5d34bb380c62eca5cfc561173d2e662b08b98974b15845d24b9b8aca2e6a07dc06301f503de03180f681fb018c07e40ff80c603fa195c30906550c8e184832284f307fc13c427783fe09da07cc06301f10e2618583888aef15842bb45718ac215c218bc307062d0236101808c843707f410d447b8aca11ea0bfc56502fd11e62b2847888fb159423e432986120ca2192c309064911161868444863b)) (q (ReplayFast.packedGroup 6 0x28e2149c06b0c821a7c3188639085a08141ab834f0fd6072c0b0816703d2076c0f589e309d60a5c2c185930aa6171c2eb84af17760a4c57544af885a018c37a8a530e0a099c57342f384ce28d214bc34f06ae10b403586410c621b7c14b89e309d6276c01483550692018c44582f30212029c1fc840b0e5a26242578c1f0cee1f0a257c7330e6a12bc39c4c1f88161f84098876b095e1da2396c7a90e5a04c43b042f38dbe01ac3208631085a35cc60f87b303461ea43d787790f5a073c0e8860309120bca60fc26714dd278e03189a9131233a40e98aed04ce295a4d4cbbb135206a24edc357069e09943448bbb035213ac4d4c49b169d222e031810c8deb14ec41e46778f7a1ea433b87be85e7092c179818c8cef12bc4c4425b84b6086a29dc25b0aed0a5e21680290e4e1d1c39e874f0e821d4412681790912063433b86730dea1a9c445853a816b02d414b453b8eaa154c39e874f0e820b140148727049a08144d4869d05de14ec2f38c8893531cf43a787510912018c529498980c6356c575488b8c0612bc0e985028fd71b7c0358639085a168415282ad0e8e1fac3aa48878c8218c467447eb86ae018c1a781c303b607ac51c87410ea21c140e9860315822b1c6148ac88f0b042c1f085a68de7096c2a6821882eb05d4025878501a905d63168297010205d229dc7410ea21d4c0bc84890a761bca216c42d135200cc0a18d850dbf00a4102806b0c8219bc0ab81890032007c030442d80c6263421689b904262624102807d1b023614035863d0c9e025c1c580930c761afc31c865b042a083c1a480190dbe27641c6831713851b7e2d08063131a0d541a483fd07f20ab415384170f12265c670813113b61d645ef84310816274c4f185730fd60dea2d0c2b1055e1cfa2cbc2ad053a1e1a216cd851116018c4c68887005208141a782671b12277c03486cd0c8218e4002800f028e1a7c32d869d051e03ac07285970b4616842cd82e5078e0f2408889d913c6276c3508431183e1b7c3948689085a1eaa6c4c063131a099c6c28205069200646c48d8b0b262f3434e8745006a00c44e18989014e0c726c5cd8906ae0d240e284ca9b1300a400c801f02c6018234ec26700d60a4c34e863e9b0f0d5c1a481c50991361601481b11352360e00f8cbc9b0300c40198989042626a26bbc2b117ab2f543a94297816601fc0f3c33500e505861ab834904ae05840e5821903ce155c2a984c2813f0a5c16840298052027a266c3570692064628685b90991027e0c88936805300a40c8809f036206d42e7409f8052027c6c0873f032235dc3aa81db03d607a40f287410ea21d1c39e8603092613326c0c1911ae7018c51a45cf94de084c53242df8dca12e20c8c029013e02941a4806300320c5c0c8873b05be044c5278a450666294a16fc029014a0d2400c831713a6270c160c33313b9064601480a50692006404f831700be1cf406d80630252049c1ff82c105be0b8c16d82d50e821d5c3a2874702f216041258d7d0b9e246c4e98d7313861d5419985ed032217446bfc7170ce1173e2c081790342074c39f85cf03d61c743a88673092606426bec74106ae018c1a7898d03a6068452b873f1af707ac2754d738052027c5e6874504ce26e410982af1ae626a26bbc9370052027c5e6874504ce29bc10982af14ca35ce0d8873e9a5706c455f4bed8e8a1d04541c2d91759283e0e384c8882b044c39d41218242265c08a89da824304840898a828053018c014892f040a033c6bb825906ae0d2406f8937017a044c39d810905620a7415687710eb22fbc0f1876b099212c44b54029840a033c6bb825906ae0d541a48063069e00a45008a4f00620d9c03286390c7a18fc31d86450c9e19a435f8093001201cc03a811103a6295c06f8a35018232d45288bed082a105c2eb813f06f610e452c82eb09de13fc5208a55038e1bde2e184c8805308140678d73004e0064014858700ca01a450b8033035a06e45078a2b033611940b74029840a033c6bb8d7304b218e43828a270c7e19a40678029004e00641a780df140a030437b81131a5535e600680749aef018c4c4891b131a35ce018807d0ca2024a36ec1b900d5100e2a5886c86770cec201464d8c9a1b7261cc03f041e06740b545c18b8214da03fc07f0166039a60bc42706f52e1e01f8c168cc7126c0a181b109b6198c0d2464b8c9601d2376cc3507d5045e025811700e51a0664d839f0155005e00b8c388c97192c37584dc8047008c43583268cc71a04376433b8dba19340394339836232345c38c4e80230ce4008833b1ae6099c3318d758c6206a26b9c26701d535c6109816a9adf06540a4816a9adb020c06d80ac9ad7118c22e85369ad334a46004d67883235961b1837a9a270d14689431b80820c6a6b1c36509ea0dea6b0c16f02da052c10a8536867f12640db8267067e1a44330863101d6003c5dd4ceb8dca12da35cc3bf0d72191420e8cb5023601246754d5f87d6190c36a438987b20ec404583888aa315441d14d5d97b60192683c5b909892e4e1e684311a0d088e5c9806881b302e41be40d181b2088c0684cb980ae32e26adc26714a93566015801d0159355e13a80fc98930c246244cb381fa32cc07c4d55805605c26a9c35b1aa3010418e4cfd837601aa2b5c53d0ad517161f885510b890ee61dc8cfd076d) (ReplayFast.packedGroup 6 0x34021f9c3550692018c14a82ed0b760fea179c1b905e50f2e00c802518410bce51784cd1455059e014807f0e4e047c21683550692018c0d68167055e0a941fd83fd0e8e0bb405a873b006a00c4094843116160e6451741678052006400f816100c1034656d8a75082a099c5e1874480ff047c03180d1055a042408680a700fe00d401983cb05e6059c01482ad03d6018c08686f303962a8c56485b703d2099c0bd86230d12102c396416780c60344156810d0212029c03f803500660bcc00281670e1e2b6c13381c50d9a2c1a179ca4505e628e21e5ca7514ca0bce0b38d5280ff03440d680d300c60ab4086811f085a00a4102807f00d6003c31c86450cb601ec088829503d20bcc218817b0e52164c51a869d14dd0bce0318121146a32d452842959516044c52c407b80c601cc03d8367149d0346068817d8052006400f81ef00c103560dc850d15d5034608f8029040a018c06a817d179a0ac408682f10e561e3c3c3829515de29bc06881330c2a1d645e78128852b018c08682f10b2601a4320869f052a04dc17943af80c6099c52c42f1836a2bbc2db81b915d505f606a817b04f60a9c14e80d100520d5c1a484c9028a1ca45f2811f036206e45628b51042a15dc31440d1823e00a4031872b0f1e1e243c3824d026e0b0c51a82f102fa1a9c018865701a105ee1aa834900c6042408680a707f105160dc8a8681ab10b401483570692018c0a284c902f609ec153829d01aa0ebc62681b103722b145438a551686084c3968a2b03422f821d7c1b9023e018c5a881b108622b14109810a87570b0c12682ef0d461c5c1d687cd0fda02dc1d543ad8b0217421d5c6a50d761a8c38b86a70d9215fc2e881b90f9a169428883aa81ab047c01480630e561e543c48787049a0b0c2bf80d50eb204a420583ff0f2e17440fcc7210d5a0bba06ac78900521cac126811f00c602cc0988a3505e205f435380310cae03520bdc35706920514264811f085a018c086817b04aa027c1c781f90eb20bb452c8a3508620b2e08d8a5083f30b2c17681f8871f018c09482d508620c02176c121022610c454541f98ed61dc43b084b1131105ee031810d06ae0d240a284c9005205ec2188c4d03f20b2c09087630ed61dc414684b115d50b2e03181b5148107e6031872b0eb21e240908131146905ee08f806315de29645a881b502fa099c00286cc828b018c0bd411f80c6179c5de8293028a047c3f18bd502f70ac40fc414584d20a4c2f38bbd028a18141d38bcd09c20b2c0bd87930f4206843d842cb8f121ea40d0879a82f7182c3c7879d03421eaa0a2c02904d20a4c2f38bbd03c610e40408bcd07ea2fc2040c5e7087210dc0f181ef00c61f14344840b080e1dbc14b83f3028a1dfc3e087a10e6e1ec416381790eca04c404041458bce10dc203840b0d120ffc0f181ef00c6156c3bd8145058e17fc39c87b302f604bc3f0808183ee020451a4145828a1cbc3d4879b0f721edc3b281f7059605e434980d8852f2f4c3a942938bce2ef412a8293054e0aa43a981f10f950a4e2f3830103e20b5c2af8293052e19643f487e50bde1fb214bc7d70ea10a4e363878084d307a40f585e7177a018c08f87e3055e2f540fcc3f50219079e2848d4082fb00a439580b50f1105d61ab8349037206c40da81ef15d62f14551415584ae155c0b1821c828f00c405a414584a2092c397411f8bce2ef431940d797ea01a2069c00b0002013205ac04d028a0814216804d00d618e4322865b0016003c03d811f01a602d406b40e38a9a14ea069c24d00d618e405a86450cb6002c007807b023e044c0fc863d0c9e03ac19a83cb079201d40be88b90d1a18dc31786a70ca6034c04b81f9028e1b5c17685410d39035e08981f90103093445c868d0d4e099c176407b83ce039a026c06b0c7a193c31c865b0c8a1904318842d0052081403186df00fe1cac392873f010209ec2d082a70b2e1e543c481f7058615fc126807b0e0a02d40718009009e01340ba820f0426085406b81130eb209a409440d78f12093406b865302aa18dc355855b05e2174c3c94269849a1cfc1aa834900c60444073810b079208943c783f9026e0e2c04b8a04844b102c20487970f1a157434983ae82eb02d4382824d00c623042578637044a194c36580d7075a044c09b878d0eb210243c740e38b2e1c94216862d00fa038c0398367143e084c55d407b83ee09ec2168063115609ac51c869704262804025862d00f61a340e78b828097012c026868c810301fc39f80290e561b7c216820500c60424053878b02ea020451c80291b0502060358639016a02020bac251049a1dd40f68788816b196c32280b4810301ac320863102ea018c39f810d07c204240478725010203520fdc2d5060105d60e882690345020632a86c50ca601ac31c865b0c8a18f4040850f0a26150431b869d039e01346538a6e81030e3c28c85150a2e146c0408175009a18b203fc1e90526071c33b81610e7a00a421686df05260a5c3a38727040a01fc0e28aa280ff093403586390cb6190431882670d3a1d140d481a30d122f0c19e8757082a03ac03f855d0bda07ec5ce467785261b7c03586410c6208141568677052e071455186f304ce1a740f581a90b261f8c24d8ac9158e175c311429780c60a5a33bc639085a018c0e284af94721c145604297838a))) (q (q (ReplayFast.packedGroup 6 0xa9c2cb87950f120b0c058807b01c61e4a058c0290102034c026894f055a1cac1538789049a165c1618063125e246c08981370eb21e3c094840b07fe1e5c058812e81a70204031804d125e246c43d887f00521cfc39380d30eaa04744a782a505361d1c3a2824d0586047c08981370e761d34094840b04d20ffc3ab812f83f20eb208fc0290e4e020439f804d10fe21ec48d8063125e034c3aa811d129e0a943a3829b0e8a0b0c03d80e30ea50476031827b04ce05843a2873d0d12027c5d68bc304a21d5c3a382d90e7617b43a080d5822604745f140d38102018c026892f179a16843a28267129d03460f48786816b0ffc1d640b18bce2ef45e44081809a034c4b580b103de078c05a81b31292085448d808112de142c4b689690a76074c3bb84950f41020605881f101a200a42f38bbd01021812068c0b1016a2f3415887450342078c3a040b1809a02d405880d512de2ef406880d5177a01344b780d312d602d43f182a7023d035606a80b5009a034c4b582fd0bce126413d8063125e02c4495807d123621ec43f8029023e0a7409787350f7e1ebc12682c303420bbc35386a300961c5c5bf8967075a1f9c2eb896d06e2192a097c0b5009a034c4b580d5023e0a7417e85e704f6018c49780b1125601f448d887b10fe00a425887c30e721ecc12682c303420bbc3d186a70d461c5c5bf8967075a1fb42eb82e1025e07640bb868c823f1d44258875481ab02d402680d312d60bf42f3827b00c624bc058892b00fa246c0148bcd05621d443a287470e4e0b0c0d0824d05de1a8c35587170dc22dfc4b383ad0eae175c309896d0e9a13d409b842e81a702d402681ad123613344b78bbd01a613bc284896d03a6035408f804d12da126c48d81d306e2257c5de896f054e18143e284170b9a137437586c106f5047e14b81e10e81035602680b5035a1334069850912da126c48d81d306e225a42778bbd00c624bc25e82b10b8625941e287230ea61d3c23f8bdc81a72ef4026896f016a02c40d6835706921324068cbd11aed02d605881ad00c6013449783570692253c0db826712d625a406884c9098e154c5e681550a7602d43d740d1809a018c497894f04ce246c284896d03a62fb40318108816b1de424887b081630134058896b035a018c497891b06ae0d2449b8113016a253c13380d112de14342648bcd0b6e04343a240d183fa0bac1498bf2816b13345de804d12de0a4c05a8d770fc502d649b895f12de10ac48d850903c625b40e987410f3a041c21c40b1836e06cc4a48213129d01fe0338b7702b501ee29c8bca809b00a4031811f00fe1c9c0588a59146a013409881330e8e1d3404f86190e8a077c6be404d80c6047c0588a5900fe1cec02681ad016a06e42668a54809b10b4069804d00d218e4322865b00f502de031812906aa0d24218874d07f604dc05b8746816301fc06880b101aa05140888bc30e8a0134178826715c90136007800300990516014807f0e4e02c406a873f02c21cf4128811f085a018c39d8415016622d445c8a6f04ce1d1404f8bad0e8e0b645ce874081ab02c403f842d016a10540da8a6e816b06b403f811f06ae0d245e18745016a05143aa828701aa06e42648aea828b047c03f8bc30e8a02d40d68553016e1d1c13f80d502ea1d44574853b0e7a12443a940b780c604a41aa834f0e62187c30a840e816b0ebc57740b181a200a403f8727023e10b413d80b1179a0abc2d082a90e8a1d1c05a8111016e16e459f81b1078a2b2460a821305e502de031812907fe0934161814505de04dc351874d0e2e102c1d68756816b018c39d8415052a16e40a240b1805201fc393842d0162105405a81ad054a0bb43a38147140902d603f835706921cfc0be84c9028902c6068807f00520d540318019069e00940888129016a1cfc058821301560e2c69583c5016e0aec132868905b603a4093865b0d9e0fa40648417081d02de109811f03620bf456440b180fe044405a873f02ce018c09483ff01a2047c10282f3006201f405887470e621d2c05b838b0ca2025a05bc0290e4e02dc1a480190e920c741be855702aa1b2c39e870904a215ac29d87528163018c09483ff0eaa0b9415d868905b61d5c0938279059215f42e880b1019214bc38e874b0e921b241be40b581a200a403f8727035a0a943a380b5000600c41768a2505e334c45ed806885db06b4014807f0e4e0a943a380b5006609ec0688019004a084c05585cf157e0e2c09b83c50445059e014807f0e4e059c0d682a50e8e02d401a80310066285c1098aac82cf01fc1ab83490e7e059c0be81b909922c1a0b3c07f0e7e047c2168029003200942c386390c8a196c0b380ab05e601f45ef80e5034201da0b3c5870c7a1ac401a807f0e7e1d54068842d06ae0d2400f834f07161564189839f088e12cc1bf84cb064a05146588b1681a300a403f8727023e10b41ab83550692018c0b3873f079603441f9873b025210dc58581b9006a161c5a8863d0b86132c35883fd088e0e2c18940d18e7e0d541a4806305e203441fd87550b0e0bb431c873b0e0a04a45f28bc3071e10242058745050e0eac3a343cb80fe059c39f811f085a00a41aa8349079612bc17883fb07fa0bb42ac873b17ca086a257c73f06ae0d2403183f30e7604a421b81b103722b245a885c317cd10de1aa83490b76) (ReplayFast.packedGroup 6 0x17ec24886070bde1ef43ee87cf0fbe2e9c5b982d70b06346c3e487690b8a0ffc05c856d0f8d038e03d8791016a0d5c1a4802700322ef40b980e30fb2131c07587dd02f6151c3e887bd04c21df40a8811d0bee18343ef87cf0d12160c68f85c707ea0ad208ecad70372252a075c07b0f22038c3ec84b106920d5c2638027003202d45de81730bf22e943be87bd02a2180c56b40e3816a2ef43d3807b0f2207bc0f881e30efa1ef43cf824b02a20a240bc80e30fba150c0fa86870cea062a071c0b503de006400f857500c1027e0d087ac80f707a43de809f0fba01ec3d6817703d21ef40ed879f058a07943be824b03d61f6405a80e3023a1f6c248860905de03ac35384a90ce6063208ec09f0fba02d408f40eb858a0bbc4df86a903a61bc428140e3813e1f74159874e813f07a43de81db0f3e0b140f2877d049607ac3ec80b506ae0d242c986030986038c17786a70d461a9434287030e2e1aec1438bf90fb61f7c5de86890f4e027c2a181cb0416023c0b340e386ae07ac1a48593098607a43de81e50efa092c3ec81db0f3e02d413d828105161eb43d38689177a1f7c3ed8bf91afe063205ac5e7016a1eb434487df01c601ec3ee81e903b607ac3de879f0fb2188c1648bf90e421ab4134827b0411038e05a87ad02660b443de879101d61e7c0318bb10fba0a345e182c70d121f7c2f380e30f4e047412181ef05de1f64351871717f1038e05a87ad00c604cc13b8521175a08a416880270032038c0b78218826704cc05a87ad053a1d3a071c0b50f5a2f3434481ef01c6188a099c0b50f5a1a243ef82fd0f7a0b2413d85e70f4e090c17786a30e2e04740f781dd0fb21e7c5fc87dd05461d3a08ec7bd0d121f7c16485e70f4e090c17786a70d0a018c3be815103c207d43ed85430fba162430d827905b207ca05ac0b50f7a07a405a87bd02ea077c3cf40b5844a04740148135026e1ccc3d382430f2209fc16185e7026604c43b481f9016904de0138019023a00a40b987a70f2208942f3816102661da409b814702a21df40ee81a10f3d051e0318154826f018c0d881b9147a044c4d741358f9e00a43d3811d0f2208942f38133026a04dc3b481610e6504ce3c8814702650586121827f0586018c6268be507fe02f406f8127011e0b8c36d81610fbd02d62058c4d016a1f7a08ec11d03d61f6208ec22502ee08543538673023a072c04f81e50efa092c0c680e30fb50476112811d02ee085435386850e0619cc12887dd0afe1a9435d85e703ca1df412582870fb6185c3e783e70f8e152c29d87a70a86018c2d383e10e9e0ab43d3820b011e042a143c539092215a2128c5e70c1e1f6c127818d055e1e9c38a849103ca1df20c6c1cb029e07940ed877d0f3e12440bc818c842b0b0c2f38268823b13bc3ef811d0e421ab43a782c30bce09443e782150fba0a04134c1e505de092c3be421585660fd410a425185ca089420b86250566072c014809e823b04740ed879e844b0d5c1a4850d098616e42db821580c604343a7420980c62eb413b82290a4215da0f0c2530f4e054429f81f482fb154c10c417b8c3a097c3e8417784fa00a43d34133804e00640b98933004e00643c88173026505d60d0879082cf1eb413d87a700c61f7415c85430afe1e120b0c6a70d461a1438b820b075a14fc2f385790fb5055648881131259051e0d88145836624fa099c1b914d504be0cd816e823f151c2b8411d89aa17dc2c0820881d7018c54140e7930606cc4a540d58afa1742069c2d909d503460138019177a17e40b8409f804e0064040c17303ca05c2037c09f01022784068896d000201ac0318a570c7201bc596865b00120d5c1a48a89022634c421580e5167a2d4c13385b70a1a283c576406f965a034c4b68b4f00c6295c04080d1000201ac31c849913c21904318800b19d201b40378b6f167a278c3828b450c7a193c004809f082e0d541a48019003e0794544842b16a610dc2dd810707f228b41c58095019e0182069c96d169e018c52b808101a200040358639093227843208631001633a4036806f16de2cf44d4826513c6027c0148a89165a10ac5a982fd0b760ada068c08112da03440028033158e31544f08029004e006433c819b02d6070c0e289e281a302040318a5713c225b403586390c8a2a24089807306ce2cb204fc06314ae2784544811312da23dc00c801f165a0d9c04080690c7218fc322865b0e0a19a403b8073022e2d1409e813b03a2073c004804f019e09340738061079207943c782250eb102064b68029004e00640d681b1158e066c0b5407b80c60a845d8404d8a9221b2014c04d00c624bc03d826701a60204014896f177a027c0688689179a1f12068c7870f521ec45db85f30c16154c3da87ab07ea172204fc04d00c624bc03d82670102027c0684029809a018c497807b04ce09ec0698081123608141ab834f00520a3c34d80b1039a074c4b6850b09d61a243d486150c3205ea058c6790cb6069c0d1833d001e03aa014c5e7009a018c497807b04ce09ec040891b10f621fc01480b101aa01ec13d804d00c624bc133891b022604740ed879917861d7208ec04d00c624bc03d826712360d5c1a781cd03a625b428584eb0d12175c626876081ab013449b40b180c61cac3c3824d175a2f0c16c875901aa1e0a03dc0d3010201344a782ad0b42)) (q (ReplayFast.packedGroup 6 0x2ee436d46c987b203fa04fc543013d14e65bd85388d8f003469c46c58c72161a332c66502750fd6042827107e91aee233886c875f070c1d746b38c761b7204ac095164d155e2ab85368d5b111c5ff4095883a2c92049c09501260c4414584ba8d57343c35f453b8a7618f2353c50d0d4d1aa62138d68855f16dc15746a78b6e1312352c3cf06b610c41fc86250722175429b46a384ca1b3234ec50d08710eae37383aa8d3710ac27c837a8b3706bc13381f88523166c14844f38b3213ca34cc5a307dd1a5e183804118151a4e0d880668d0f00cc67e42b5856e0ad42e1810a8d0b10ac1bd4683890e124c681468186622ac20fcc14303f119f60da81b1153d19de103815a8ceb00cc0188a0880ff081c03f46738dca14e2336cc4501c9196601f85ba8caf06bc4a6453b8d620c4a185c53b06660c2a32ac427083224ea077c2bf01de042a329c1b1036a2a922e0c1b1118916ce2d985c08ba706e42e942a1884e0a8207ec0fd175a353207ec80301fa201c35b828b1015194669480668b9f06e42e7464b84ba037a317c32d11ad03a607280e9001e0cf40d4460f80ce18e432d86450c8218c4307429185d60a4230fc40b05a1187667b80fc8b9f06d42e7461b82261bf46984619853203fa30bc1b515c5184e2158b1a8c1f099c089860b0dfa0392305c335066e30f22f6c6a10dde140a2cec4250b3a0a9a091c123047d179e0e38d068bc70d4c1fe45e186ca27ca294c49b0a510a7e14f80ae8ba706c455b45d1836229aa2e7c1b1154d14ae295839e8b93046c67645c785ae13aa2d3c1d50b4d171608087108a5300d429445bb83fa08040b545a783ae08fa179c21305e5168608986e28aff044c2bf438f82f20bb4652838e8b2f010c109855b031200ac0a58ba9015d16060e1810505a22eca2bfc2671776003c072457d85fa07ca2bcc3bd01fd15d62c982b68073313c3598038895f1664257456d838607ca2b5c55719a10f1e1e38c69192115a602a83288abf32e41da832a89e7125c27984b48abb115c2278ac2899b084c266401d8056007405744cd899a0622257c4f3095d156e0e181dc86170c2c29d45418a722d2a29dcb29065e2c3a25cc49709ea12e229cc49709ea12da294c3710a43074c28dc6fb00cd146614d80fe81c7075c2ec80e28163099c0588c768a2f166461f436d84260db21c7c103071d051e20e81468a2b09941764205840a05b2289c1cd07cd14466ae8cc48a1f0c340a5802c89db0f4c07f44e79a6e0faa26ec36509b91386271840e89bb125c26d44d7974609e226ac38d07d113360158c9c86d3125c1b4868e822b099c08a44c7998e14da259c14b088912c61e68d00895f125c25c420d8bb61642059c0b304190fce06e83f288ff175c2188626887f022401644378e0e15a2217c1fd040205c2216c0031a6110a624d84da815700f406d80830155102e0ce8195047d0fd608080fc87e7084464e43e7893206cc630433f878a0cfa1e5c421180d0df601f819d06f90f26015816a875f084c15b43ad801e025a1d5c6c1182d0e3e1e983fc86fb08440b5436d810a040464e433b87a603ea146c3d905190c2e1968b1485e7099415e42f199d60a5a177c33312d10bb61e98ccc85c310a416dc2eb02790b660b4869885a3006c64242c983fa08040b942c7833208440b642c5821e0a3408642c3868a0d4c26442bb86fe0e7a15cc8e9071a227a159c56506550ac60e381f6855f0d7c261835307f10ab61df849b06d904561e3811501d10a9e18883ee854b07f40ff82bc8547080c0ff80fc854310842158b5a853b02140808043042602ba14dc3dd19050a5e2108d64852b1afc6b342939a520192147c20f02d90a3604280fe8433155c10c42878ace032411f40ef856e03bc15f42818b72346a13bc2f703e509a605e80de848f111c2c984c483bb084c0b6418d866e0772062c0c503190836123820c84c314a421f4251806631e2125c3670e1503460df8bfc80272e64068401180260042112c1c100d1015e02b8c64807300e45f44215807a35b2105c03f1add02fe12c80be8413159c5fd41f9893606a20fbc35f0ded078e0da878683c3135420241dd877e106426984d71ace2f5c202418d81820ecc340418b91c20ccc476412f807e04ba0bfc43b02fd06260218d7082fb00d464f8c0082f710941bd41798206306a0bbc3d3020a0ff20bac3bf1a5d059e06b8c1682c30304192415586e60d620a8c66d0cf9026604c802c828f0efc1f541378616308a09ac36f0d7104ce1ae8c74823f010418b411d82360dbc20e83bf067503ae07d80ff010a043a071c4ed069a139a05cc30900b2314a05ac0c101bd027e2bf85a680f70d5c1a4802700320d3c05a807b0f22038c3ed809f0efa07b40f781dd0f7a1f64263879f0c12068405c87ad023a1a240b987df09d62f3426a87dd09622db205cc1b10366260a04fc07b013e00a40a8409f813e01ec00c8027031205bc3c880b506ae0d2408e89b318da131c56c81e303a61e7a04fc07b0032009c0c4816f01c61f6c129855b0f2202d41ab8349013e31b426384cb03e2078c3de879f0c1617cc16281790f9e1f7c5b986890bc2178c3b487ad080e08a40fb827f0f9202e421c862f0b861a0c0be81e0813f038c3ed807b0f2203ac3ec81f103c61ef43cf85f30fbe1a2404f40eb81c61f6c12980b50c12) (q (ReplayFast.packedGroup 6 0x11d407843e38d7e0f8c6b1445783721482222c4bd0a9d110e2048c6e8073113c01c443d880e214c20fc407083d106e21e8853080e106a21ec5ef0bee17ac42c441f8c0621c2203c6090be6101a20dc5ef0bd22152203c5ff10dd0fd601a853b00d50fae6338cd70daa0004321435187ba0fd2189cc4b00aa09841524283977e30020bbc041010a040c1cc8cd3050605da176c04118960c5c2aa843d08d50b16251834d00aa047c070837f06490b0e1628b8882ab0f64031830902a90ae632e86450c35024e6198092856b16e46a342a59896317408f42a386be2e4a150c181088611ea14fc11319d90a2603486410c7e1b9c3698c1d09750a0e0838085053e0bb2125c54b19b904de115847880a70e8404283f300c60a0c1258ba3007e014c14480a501b608fc205814902e200b42aa813685130e840428ba319360db41cf83811aad0a0e28f852a849714d4293839e845f20ac41385f1103907fe6a681ff101a09fc40741ff85120a0c4094139827220420fec1fd03fe21342fb886483ff17d4306885a83fb182430385ef10a10766021821302e506f60de8b3f08322cba0dec41b083e2c920bacb47164e109459b413985062052078c4a10889038666d8c4a818f0f340638bd90d5d024e183835b1a3102061af85b71a8d01ee1bb8c2880e7127c1af8d1880db10640ba405d8d7e1af431d86450495016e02381c90dc500be45b805d111221f4040802e80931afc69286bc805f21f4017806906ce044c31c864500e60004024800b0c7e19a431e86b11a4e19bc117823301c2049c036804100da00fc01e805b00f6024c3f8407b80da016c01f803d03d601ec049c89f119e22fc47a845719e202440ad407b82760de43f9406d8402080c03681eb03ca0184067813b06f21dac3b6802c80db1d6c3ac8c0a805f024c017804f10fa0d9c03486390c8a01cc43e802f0126013c1828111023601ec454836703fe080c03486390c7e18ec32286d30d7e01cc65a811101e203fc036846e812721f4040c1ad037219642e0406d877a109c2738c16805f21f403686390102018c0328069005e00cc0d686db0cb222f2040c8b11a2e228c32c81ad00d101b61b3864500da02040498073022204e2049c87d012604e645480f183fe080c276409380aa08bc11981ff024e018c07882ed0db61a5c082803f119e232447a81c10002002c44f88c9117e115c03f408180da191443e836703fe080c45388df00c603c417683d3020a227407f88c70062300408881c10c8218f431f80730dce193c334804900121a5c46688c711be126404080cf197a22f40e581bc8103024c09c406d8c8a0d9c0ff820300da01cc65a811103b2044403d846f10fa0d9c4548055022207fc101806301fe1a5c36b83bd07b21b8425688a080f707fc10188b10d922412036c2a111ea0004024800b0cf221f41b3822f046607fc03d8697069e018c1ab8325024e22b40dc8ce903a6109c35c81cd00da22cc3b388af17de101c6bd407b90fa0d9c03d88a511a2018c36b88990d5213f446a407b840207f4151807b08ae0a9400c80630102228a152c6db007e22fa03dc07b0dae019431e86b105720c4a151c5330a4e11a2150c049114e018c34b862e83b3229c36488da81cb050c01b867680bb22dc02e887d11120764117823301c2049c1b38113054206b40e380690c72191432d80730012039413388c885431964089836701c207fc0fe82a10c7218fc322865b0cd201dc03981cd009200245f780e503421d6c3fa8c0b007a042415a82e503e204f41bc882e854330040328069006606d444b88bb0463041c15241d991120d9c0ec8001000600bc01a803318c6234446181c50dc507661b380650c72191432d861b11d1017645b86f10dea017411888a9180218ec35f863f0da6044404781ff040603c407f810f07b2071c150888d111e051c0ec8d6685430ef41b3811b11f6109c35481d907d508c608881ff040621cc43a811b01fe0f64440405d80ba21f20ecc59309de0b0a02ec6f100ba22a4078c22f046607fc10180f719ee0a8a02ecc010c761afc31f86d30cd218e4322808f046208bc10081ff0406042c0878063038e03c407f8351068a0ef41ec86fb03b21bf41b38073009200b402e84ef0a1a0a841bd405d838e0b0c155805d03e51bee0e3822f0a1234742c985b905020a8421a813d07d620c441985f711fd03c60e38063180218fc334863b0d7e18e4322822f046604b407886fb093e0ddc64588cf066623ba37dc6fb0dfb07fc0fe888d1126109c1b2869b027a225417285b9056d1bd645b86f1045e08cc0ff820311520f4c07f8111025a1bd443e8c010c72191444486fb86ce01dc0e988f88def06d429446f587a6018c24f86df06ee3484317c62f119d1bce0e286588de3222444f86f10de621d403186d71a7e220a379c6f50dee229437080630dae1bcc4668cfb0c711bde34b806311511bd61b380550de618e432288a900aa01240ff8073196a04441468d3f12011bce0348065035a00cc32c88bd066223ba378c62f115200f403186da8dc708040fe846502e51b860ff82030222044c08d88a50d92234a237c1ff040622b436488fa837b12a4299852703fa053c10381bd08ae11bc422465983361962152c5c305491b7e1af8ca08db70804101830918b51b5e1848201040600f462d46cf84fa) (ReplayFast.packedGroup 6 0x2b9c31e820700fe0eb632783ac8b4b317c625457f80c60f7461645638aaa30ea2b0c38b06350866027836b18c6000c6584185988e0b4a0b1c25702c608620c0c19503020614016440598f60a7a0fac28b03e90c262ec84ea860f046c20241958ac20c1c1848af915ee0cc40ca45438922094a0fac54303ea18d42d2456186120c2a218ca8508422ca2167c5610ac6188a0cac3070612065205ec0bd059d01fe01b807e846708cc21840578106015a0c8c1c70321107e02a867684f717dc20f405986ea016207ec27b01f9157e0db857e858b0d1c162407f837601fa218c22d0abd107e277841e818f10c406342d386ca1a6a154c2a91729088616985c683272b8c1338a42831f064c110818e8a4300cc3284243893600c429041f5848607d2326c1b106a9190e0888cae8c1b046c657443784ce03a21e8c42707a1094e12984368bff0d74306405781b6015a13bc19704ed02561e580948be31af432285dd83a63392176c34705d911f603183d30dbd080e1018cb288f7177467a42038406022c6b5421b8456086c105444387ae35aa18cc44306ba0c62220c47b08fa11042ef837709d5178e11a85d908f1173e0eb84ac8ae7190c60041fb8ee607ea1f9c37d00560fca21fc25902d510de21b819280a3018c028843e87f70f341fd41838aca060c11f457189ca060c27544d386ba17c2268c35d062d0c36150847b061a00b2202c3bf06ce109c0f08d2d09a6134403b864d08090f461b382b906f50d4e215850106f50b5624c80d0807700ec16a41f78b8607dc1a985e283b316c42df813308ca0e5433c81d886ab0d9c328434b90be21842ff884a84c30d6c08f8391072e312c02a804106960d541e883230db6098429b43238ace159419144c38a123472259c4750965120e1e7839118563482235c22d045204b2221ccf30be90e9e24c81b3096d07660e481d8849309242e743398aa6086a16ac4531a050b3e16a812c823b0f6407c40b795c602dc57440ff892e0d9c0dc81d30a360014000867519d1032624b82ce816f02dc1988adc816f02dc1998ada816f253c4dc80b715da29bc0648aeb18fa2a8c01980ff15ca311c29c40ff8dd20ce450a40c9929e02dc57684f714de032457286e90df21ab450a40c98d5614e205bca6f06ea304c23a8055064a253c4dc88cb119203fc572835b0dd21be408f8a150aaa0e2c1bf8031180230ac1e786390c7a348432d864f004a018c5208109192232dc20a8ae7016e032420682730906110c5778571074d03fe02a8375064a0ea44a7836707c2047457384c3182e1aa435f8049142a18ec088811300ca29040028033010a0f6407f846b04ca1b3457544c380aa0dd419283b500820c2446588c909de140427e8aef15d6175c1ae82c5195213ac2618a41021a169c5f28414828b17440a24087810e010c0838213072602ba1a9c3531956333a02cc05908ee0c9a2a6c0bb01bd13c624c81b71881100617e86228773127c28482b0859f13c4068425f893e10cc21c83770a0e30a212dc25f0ae507d62a1828b03e9036620082cf01b20354365871e81e7153412d40cb8196351204dc37f077102361c1809b01e602320bdc36509f205ea370c1d30db300cc0d8851a887b0a1421e885c8daf00bc47146d58932303a33acb7d1a911836230860c8c0f181c3ff8493104d181e24a848f0ff917f62fe881f0cea20722fec5fd105a180441345fd8c0e17f22f1c5e303ed179616b85e4829300fc0a445d1837217421e3c113009105160a28932832b0c2c5824149832a05221b7c36f078d1b3e1ae831c8a7b206429e881e8d931fec24988248d8b121c24687fc8d7311ec24046b187962a0233cc14b0a6d06f61a08345082502c60da80b082eb06f40ba45fd8bfa20a233ac5fb0ce905260a4816e88af0dc424b84568bc70d1c2f140d98802036233bc569064a0dd443545eb8ac2158c310422f845e19d430085eb104519d641686071041187651b893d14e2099c0da880489171d44249873c89070b5407bc0f7024d12062418481091a122c42044838c3a120c242883e8c3b20ec24a886681ef187407b467389ea2d7a051c2d9043102660518098895733640f0c11b077e0d9c21386470d7e1b6403b81e1182d051e2558146898713bc27e850115d62bbc2fa849f0bae0f541eb8cf309ca0c742618475184d19661b7811c8c872e0465a462f806a326465a45478ae22e642a384c28a7f084c105453986ca13dc60b453197d6353c29b855902e5148e29c80688597048451a82cb13190e7e2988523073d0eee08d811314b5093e127853f0d9d0c86104802d0642032c1dd460d860e33cc66145f5893e0ddc64545f386ba047a2f8c04519b60c622f4c7050d89179e3398d628b9f14fc3808714880f0a14429840710ad170657585cf0366250a189c0410625153e65a8d0b052d03861ae80e08a97010420dc05500c10a162e6841a82ef0d6c0bb409f850a027a078c45d01e114ee0428cde8a6b0f546644533806a19d2295c50d0bcd110e06484428a4f018c665442f885e358228fc08519be014a08ec6b9023a18e467144ed86de1914347800d1969137627a84dc86d30c141b444e786e2044c5b7863900ca00040018c62895b0ddc608446f844619041c586e71a6911ae01a8adb19462a8a234cc4b06360d0462c42b98d7e0ae435e40f18296))))) (q (q (q (ReplayFast.packedGroup 6 0x14c465a815714c5005602780fb002a18e4322829f8a1e0cbc13eca7f196a2cca03ec0350c1900de5018cb51441000e245821901f62b8c0018037128e24640d7869b126900de07d86170dd203ec00a8639077a191407d829f14fe0cbc53940159a9601ac0198aaa8007127c1af80030baa0f341bb80fb15c6142400a861702120ff439f874303b607a467a87470d1209f43a24015860a251c4948919006e01f41338143035e005208ac03300622832001c0fb15c6000c4b08935022a1984324829f1231000e07d8ae30c2e000c4ca89a713aa00cc6a18114800703ec0018abd08ca29f2001c34d0e0a000c63b43fd86be087c2ac85bd07f9143e5398cb515f5127611e8650891703ec5274465806632c210cc21901f62c9210cc49d08ca122c07d821914f5127624e835d0bee11942458ca3009e0dac07d850f157600cc3068a7a8a8300cc349453182ae2af210cc0fb0432293a287c0fb164d127607d831f1a761272251c1b500d112761858afc82af081c0a180e5091a055a245c0fb12bd119607d89d2877b275c07d832f13810d86031810d09150d46031808500590cc603183db06b10cb627e867284df018c04286d7032b011c0e18213032a143c22f8d2284a316cc29b823f04de0af207dc31f0c6a0d4407d8541077a0cc433c8465065a0d8424e80690c7218fc31d86450da61afc67685c90222094427a81670aa90946342825116962d045a686af167112761de833108ca12a45798678877b150407d84650cf20d84182831f0c6a0cc40dc8499080a01a431c86450d1e33b41de81110b8a294a0e0c2250c7e1b4c0e084270ac103ee18f86350a8203ec1988465095219e457980690c7e1b4c33c846506a20944514803106a21b5c23284a9094619e2128c4270ac22ba207dc31f0c6a15042328679066206e42028a53063e18d42a0867908ca06e403486390c8a33b40888b85039a0d8431d86bf0d0a17241a8833104a2070c36b819b093a28a4018853109de15f448580fb16c114c633c83510a620d5224ec0690c7e19a40e1819b084e059c277857d093a2da22b6c1c30b2d155659c86e91609150619889dc8a6311942548679063e18d40178427145200c4251c541167100760e1801c88cb119432f449d833615b41728555027e033c33a446584a231f41a8c32d06622c120cac35118a20a72099c133073a0e5464b835d08ca065207dc3d306b6011c0e181050b022ecc07d845f0056022c1388530803b06240838213003900a6013802902d511362cf844d09690da600d8d54861b128c33b418183020c3212bc3c3093909461988969065a2b0c0d88b0504ae00cc03386410c7218c432289dd0b92171c12880331962294c5a08b4900c60f642fa86e284a30d8401980670c761afc3428369095218e43228ced02222e140e68cb1009e1904318830505da09443728a5f095a2982128c1110776050c24c82510af206a22e3c5c716711b960a1825107b21b945dd45618b461a642b082888dcb099465646cb884a13fc1aa45c7863e18d401789dd160a1b2c0d8835b006632c403386410c7223cc52986310c8a010437c83170b9211841c88b410b8e1b8e6468b4a8d9700cc0d8854186b632c403386410c722d244798a530dce191402086f900c6172418b84471682024c2a046b593f213e44fb42959a5a0a52356c42705251aae2ac83a2886310c45a045138a2601ea342c4ff0d0915e6347807984ca01e42bc4561888e158232fc331169118b61df84190dda359a1fcc49903660fe200ac04f0c5a005419e8d748c5b01f40a182670c5a197c618434d809e0d3234dc113053e099c0748646886f044c21b4679866225a211ec377047919de1eb835883bb07240ee42e385c633d211ec3d7094e0d6211cc23d0472049c60c40e98cba19ec07442df89fe166416f8c16867f0cfc60b451d87821472293c0850a76149a24ec49d0d6919d600d8cf88ca30ddc69e8b9106b118d612b8a788c33142430c44cb8082066c1ad81c5026611941c88d0d099616bc10e4621838615f230cc1c70b6234720ecc4ff084a0a4a0cac1c903b2132a063c0c7062d01460ca80508187065406140cb832a032a2a6c1950a9902ee0ca80ba8133065404c40a3832a028a190c195064117de0ca8ca880e7065403942d9832a0b622c2c1950b0917560ca8d188a4f065429345c7832a33021f1c195171905960ca816486b306541ac402d832a00b21b4c49709ea00cc0df8d17181218e431d83e306d112be2eb843282f712bc372817a8aab0f6430c811c8963344c67344a1814212c21fdc26517110fe627e8b74869b21a4640433f8d7e2f1c27842ff80220cfa12bc331150908760b7816d0296156429b41f98ab2095c10e40b1882e02c41af85b708b600bc28685eb08c20f3c1fc8d0d099206b403486410cde0ac41cc8465088e02dc50280e514c902c620b850d0b6e17ac01784210b8e0a8c2aa80b108b60e44352853705fe17542bb8620816300bc22382a30aaa16dc1af83fb079a14342f580b1069a127c25184a1192e2c242b183930822285c0888c010c7219142ee89c2816316dc286835f0562132405b81ad038a01a45568641028600cc318807f142e040c5228267016207e40e684ad1611171e22385b70a1a0d7c4758b0308ca116c2308ac1079e00cc1fc838b0732343451382b100ca) (ReplayFast.packedGroup 6 0x45429b4155802a0ee4036801501ca04840aa867d00d1055631c81550e0a2c0a0aac47d14890486036801508fa04a401786e9069a098408486df05961cea072c06d002a0394039807f08fa00bc4a986e9069a04244a7892f04ce044c0bb41158b5e176c28484c303b633d2072c02f063201b41ba8c1308ea0c8c00a802f12a6252423e812906be0dd408f86e9072e120c0c9892b129e24bc09082070ebd01fe0178015126e0d7c5328a7518961ba41a68143088e281403f8a6e802b00541608015005e01b407282b1022a27141a6828e822b00540178115069a270a08ac2b1084e01b40728015005e05544e140e5802a03944e489151326268c4e289c70066109c1b1806505261904337830881cb00bc036834d08660a7a00ac06d00aa0ac40cf8015022a04f41b38375084e0bbc2c380350c7218fc14983330c8a196c36984ef0e1a186c1c08a5307b217140728a28822b045459c8333033d045600a819f05620d9c036837500aa109c1778587006a18e431f82930666191432d81350da613bc609861b14b6335416d8a3101cb071c08a4015833e0ac4036801501ca04f61998b3881cb0d9c1ba8055084e0bbc2c380350c8218e414983330c62191432d84ef18261c345618ae90c360e040dd8a53158600dc66a8143039a0b6c0d1810f07f500560cf82b10952133c072831f031600d41998ac316aa2bc447e81bb0d0e046c210862f06aa18fc3348015027604f428182e7049a012c377431f866625ca072c19f05620d9c036837500aa133c21382ef0b0e00d432086390c7e0a4c199866f0c8a196c09a86d31826186c52d8ac315ce06ec481818b0952335416d80e514610b6e01e8350833f00bc0cf834d160201b4158819f005e0d3416d836706ea109c18f8c1308ea2c145568033052613bc2808b0b05fa14ac2dc85d708da1524311431f833e00bc18cc34d12a50b6e580837505b50c260d8868284ef0c2413b42db92a62c0c556803300ca04d431c419f856201b416d819f16020a3e017837500820554191841708560c6459f8507051d067e03682db056200bc2138155033e0c7a1c0c111081a33940e68cf4833f2ab456d819f16090c7e036802f05620b6c213815512a5097e01e838082ab0dd402a849f06ba010408f8c4b02aa116c3868323021a158c18c874d0872097c2d481db09850b6e16d806d08660a7c58042db80da0b6c219829f15590b6e158842706ce00bc0368375093e0b6c019829300ca13bc31c8d3d0c8a196c09a861b063e2c3413e8a5a863f00cc1ba80650c7204d4573819f8376067a16dc2b1084e00bc036843312a6259c18f811b189a1d9a158c2db005e0ac453a834d869a01b2158c2b1150201b45328937006629d40178375093e0d74020811f02aa0e2c1918319146a01941e2863f0da614241f48417051d0e0666a835085630b6c158838100d90eb60a181b106aa121c2498b78870300bc53a834d86ea01541ae811f1896116c38683230c32158a18fc37500aa127c1ae8041023e312c64584610e1a0c8c1c083db074608245b883b7021a08b464a42b185620b6e1998a84856301b42198a75053f0dd402a835d0082047c609870d19aa0c845d7854b03de0a3e0178375093e34f413e810d0ea20de43a6427d86ba0cc4625427382360a0a08ac38d022a05f20cfc03300ce18ec35f86410cde0d9c3418c1682ef1cec139874481cb039426a844b08b216741e183c10bd901b6001806d033e0ee4587863512ae087c0d88176843f1a0456141778066019c4e681771621067e0368003043e067c55789cb12aa2b8c5238a770066183a123c6310cb610da0cfc003043e01b431a819f048e255c14789a5155209f42c3428f8066019c4e6827d8c72196c320863115ba10dc5244247843e255c13e8033134a091c034427d80ce2734123c1770dd218e432d86410c62292c21b8ade82ef0d9c31c865b0c8a186c524406d800605dc0368101161e000c10c8635038e0ee4001849f06ba0f8c0c884c30866164c123895703622b0c5598ab515721404316424787962022036c17700062ac4587800300da06c44ab406d8006086431a81c707721424001849f06ba01041f1819108660f2c2a388471092091c036848f1639091e4ac850112b905de0018247043e05dc587421f843e25140da8aa082ef000c55886350006086401e849f06ba05dc1f189cd0796255c019806706aa190431f866f0da613441c58683163a319c58f424780062c3c0cfc19f000608620cfc00306ba067a10fc1b10cad086658a833315ed078e20c83bf186e359a036c4d114360e2c0368b12833f255c55880b70d0e19043378a1b033e111c625419f83760392061c0c3047d058e0cf816319261b3a0c9c35d043e15642308d5082af081c343807f075a18f2075c1c9051d01ae2628d131a09000e07d895f0a12127c0758003194603ec18f806b06162702035c0fb15c6000c0e28ca3063e127c035821906be17540f385f717620c2c0c981e280d703ec57180031946128c31c864500d5045612383ee8007127c284800301d70ac410c406b809e03ec14f40038006086201bc37707b233d416e80ea800703ec001895e802b108c16d40038006018c24f835f0baa03ec571861713a603ec00a80370c7201ac0bb8114806f013c07d864519da09f40888179022a00dc03586410cde)) (q (ReplayFast.packedGroup 6 0x34e03180e48173189431485d9185d02a63aa874305161d1a053c2dd01a62eb2051c34b0146218c304884e8147180c30085fb109902563d281f50fa901ae1eb820c80bf0dd426f805e80af159c159404392c62cc4511817d15fd00de01b8ae306ea127c2848d3d0dae003c0e280f1018a015c086810f00c6021402180b90152029c10b8211053632e405184c500d6048c1438c870a6e16a42c18301177a10d44af8a7b012a2cbc0da81fd108d02a60078057021a018c0878043010a02e40628375093e142469e86d7038a328c054846302ca05ac0c582bb083d02a60078057021a018c0878043010a02e406285090dae0714163816300d5015e0628057015103161ba80c480af015c0078055027203ca054c057006e2b8c1ba849f0a1234f436b800f038a02a4231803f0336086c0b580f9024208fc09280c1083d049610a800e8243003c02a825d197903e6007819b038a00fc0b5802b00ae00dc57180a908c6086c1ba849f0a121b5c0ff82dd02421adc5d683dd01f2058c02a8cbd04c6181c0b98623166902a636b800f038a14241ba84c5024a05b45d881ed03fd015e1ba80c5001e010c01b8ae306ea127c2848d3d0dae071465180f10042015c054815904222eb465c82d91b0e1d1439f827f0e8e0aa430a8571011102a600781c50dae0dd424f85091a7a008402180a907e6082c65d415785760332098c02702d503f61c2832481ef0ed4192409187660c9202bc00f06ea03f201bc0370dae003c0e28ca30a1203c41ba80c5175a015c07b8463012200fc02a819b074204c40b581398ad632f2098c375093e34f40158027093a0d14260820d098d024600780f708c6015c01b8375018a2eb40868509038a328c098819b012104c65e081150866205c40a880904fe02da059c7270ea61d4439d873d0e8e1244098861c812304a45d6810d01220454219886d0c0e202409c87f70c3a0eec4de4091829e04541d0843310321fbc40887f70122151405940f780ae03ce007819b001e071428484c5002e05b42a98cd11979020e16587f680af00dc0078375018a2eb4086849f0a1234f436b81c51946010c0108157010601540cd83f300ae03cc04485a7004e061a041c00f038a1b5c1ba849f0a1234f406280210ee603dc11d81628043010c010802b0106102c0b58211047e169c0c341578dae0fcc079811508661d3207ec49f0a1234f436b81c5194631ac163834901e6020c30f40f3808602e404440c5801e07140cd8176811308fc65c80c5064900de0cf83d90bee0dd424f85091a7a1b5c0078193021e049423184c10406176c2c88037011203d40798bc1037a188c21c4037801e0dd436b8193021e0494031803700aa0b6201bc00f033e00dc1ba849f0a1234f40c9810f07b21b5c09282030bb603e4031816509d617dc2608463038a043c0ef8055197a1c34436840902ae188c3038aef130206d407e4125838a14240d182070111048e04281c5058e048a01bc50903ae049401b4123824601aa0b9c285087a101c13d85fb10b505960cc8cb902c9022624f85091a7a071400d802b0112022c0b581731ad6066420585a708f5067e284800f0326043c0cf82070ad6085602a8cbc840f071426281a30672066416841a3896213120cfc193021e0dd424f85091a7a1b5c00781c501e200fc0cd820b02d605b40158463053603e4235816283270dd424f85091a7a1b5c00781c501e201540c9821702b22fdc65e419386ea003c0e2819b02ee015416d80630086021405c849f0a1234f436b8193031505de28481d702ed064e0078ca3033603c436b8375093e142469e81c502da118c14d80af00aa028465e418b9ab2085460140af810a010c28f80ae82ef33d416b81f282c70dd424f85091a7a058c0eb82e282c70a1c65c870c82b30214031821704220a6c29d8ce719720b642624157821e17f20aac58f04e9048616e80d304e9045660384190d61039614d8ca080db00cc1d6405f881a0caa01ec427126d00560188a0a801f0394036801508fa003c55d895f07722b8c30b89d30d0e18e432d86410c6210dc5274015801e2c940078b29022a0054072800f00da017c55d803506ea015424f84530242274c0be80650c721c3402c832311c6293c50f86450cb60ed4089803d1a6200240388509039a13ac2ef823f032e3012090cb2713a617a45274115801e2c940078b29001e2aec00a845300da003c1ba805500be05f46098059143e11d40a682da80bf003c4af4015801e2ca4007801515f2017c36b834c80bf0d7408f810d022a100c284805f0c0d04560078ae300da0dd419180550e1a0d74625845b023e01042a5816303ca07b436b84c303fe16242b14015893e01b41ba8015001e2be200ac06300aa0d7434b8015191503960078a7a80ff109c4ec401598960c8c1ed400f80fe0b0403f89dd002a003c03f802f022a270a007c0150772039403f806d002a11f41af81550242268c4c589c7136a15040198363084214440dd86410526003c3378487092605620aac993131e264408f8c4b0dd200cc1c5844702ae2612072c91b00ff01b400a847d00fe03941998a850772194c2c386410c722ba41238a5281cb0bbc03fc06d002a11f4017807f01ca055408a83b90cfa01a432086390c62196c56d843714890456036837508fa0f3411c835f023e312c1cb839108b6) (q (ReplayFast.packedGroup 6 0x2792081c3d30206149a074c267022603a43238d090016002433681a882b3109c0ac41d98b460a9c14441bd86e606f20dbc267036e182a0eac1b1028631c46a541c98a9e00041aa41bd874a0c920abc003167502b611e81570159024e0498316835f13f45a540f78ace03da0d1c9fb09ee27d20cfcad509ee2b0a0cec6b509ee14044fe4199924213dc492419393d613dc4f3418d836226aa058c4170b6e14340588c7f0bd6343415740c5818a259a075c0eb1685061e0718b56830b2fac21740ad9a9e2fac1ce80ad18a1057e322815e82ef18ec32e842d00c9051e0a3808a81a7359c35f863b01a5057e08d815f011505a627b816882eb00cc326417389361b820b4c37b02cb1af40b1c64503a635e415641618ea61cfc3a1874503d2093c3a3415f831a33920a9c32306ba11840a9408384ea1634041415d9336267427b81e282b3358c61a869882af0e5429a401192a22b0c008893082ab03fc4e64153992e0cc2048c4250b3202440ec41398a162602099c003162d04c60018a86825b267c00189a080230f1424d859b035e18c40088690823b0d9427a833e81170efc276401b823a2e24045801b05a209c42ab4101836e0bfa057c0031611014e10981c9053a04040578053073e0a6c13685bf057902be10980ae82530dcc609805504bd02f61ec82c2813701546098569013602f207cc36301f104964f689ba82470cd419e851a82432c24085c3331695042607d8b1081fb03ec58c40c386ba010408f8c4b00aa11841d1837f01860d3c19240f986ce1782055c1030155034e24c80d30db903de2b2832881e70d3c21d8c1281e3108453a40ef81f6245a055c7110a7602ac09640eb88422a1a071c41908422a3a06ccabf08a22ce2069c0070529033607d8956818b108449b40c380aa0e0c1bf841f005902f61a0811e81770efc20e8222816711ac1344061817e07e403040ad985612ca053c0230641028e2e58bab08ce0c7204ec035030902564898c571285024619a8d5e8113074c6a4408382aa2eb4031835881031bcc265402184620082039cb990241016e02d813280d7159c2b1404386e608ca01bc4a700d500ae28580e2804b0b3c3524021820e07da009c2350881003e36286c88007000c651800e8007000c0098018803f0da404e86aa803308641858af480271b5c010801900e6003c01585b70026170c1ba847d176216bc2de8025079a015402b835f01e2127c29b83b1198e0fdc1f88393003e10443b981fb067218cc57781c503fd00ae010835f008500a604a87ba80330dd402a8057001e00fc010847d06be03c424f8509038a0ee40cd86f318d6079c00c80a7010207cc09484630b5e310c2a38537004a009c01485a7191e036c0664029807e009c0b5837d04b20424059401986be0dd424f8509038a0ee46358d3d044202042318301033203c41138255079e1b7c00c8130804300a41ba800f006e07240bb80210053066c0074021801e00dc0e4802102920dd402a8057007e0b24075823f02c2028c007402186ea015402b800f007e00dc010802b033600a2015c00f033600dc01582f5001e00dc0e48021056a00fc2dd817508c600ac12d843506ea015402b8c7d029e127c28482f90c32079c2f282ab0ae202241d087f9103a14f4411881f0bde150a015c00f0336003c01b81c900420dd40bb800f01e2118c01f80d3005607242dd837500aa015c24f80430b6212f41408d6b0ae2024411f404383ce003a015c055007e07241ba82291872083c013802b194216c407e83de8053072424f85bb024600a4624402b839205ac15b802704f2163c6504021801e118c01b84bf0982008421c802b0aee0bf4072402b8042003c01b8349097e130401f8055068610e411482fb01ca098c0794021893e0dd425f80370042003c0158043044200fc02a834300ae077c274847701ee08fa021c00f007e01541a184bf068a07241ba805500ae003c0cd81f3018a169c1da84e1046500ae0078037004200fc02a83430982118c1ba805718fa0724078822b045230e410782f9056e0afc015818b0202135a015c2bf056e0e84077810b037a0e240a940218866020c24f8375097e010c110800f007e01541a1846300ae31f401b81c9033600ac10980210312082c11f818b01b6055c1b681288057003c01b808300860bf40ba84630aee00fc02a8343098212fc1a4837500ae31f40e480f10742049405e854d01be00ac0af80c101f20af4345822f1036208c40c87f701b22082051c03f0835020e02182f9006d010e219800f0336003c01b8043097e130423185770c5205d401f805506860d241ba8057039207cc06285a70106030420f80ba8107072425f81f303aa00fc02a834309820dd402b8c7d0106084c1d7836d0042135c0564083807e01541a184c10692028c0af80c300a2042c04140a38392006c15b82bf01de042c06682711ad5010e219800f097e0674260822b045a00fc02a834306ea015c02180b900c1010e00784bf0982111c63e8055197a2e1c5cf81750146010c02fcb4d06662c2a00fc37507620f542088c49081e007c02f412387aa110a090cbbd0bf205b2061c20f02be05a4061410d8752196207cc10b05321462079c37500aa015c01f80610e1a0574065840a81cb18a4257862281a70dd402a805700c61b6c06940cd8766033200dc01b0791) (ReplayFast.packedGroup 6 0x4407c804518fa02640248b5916be2b3c210806c813303e40ef89ab031a064c290404998fa012408d85f101320a5a024c173159501160148007002203e400f8b5716c6061c4f4811b16ba13dc024837a80532594003c011003e011400380a1025a2a7454a8c7d083200a2050c0a10be631f41c580a7136227cc0d880ba814f109c1f58b6700da2b4a050c05513f62dac1f5838b023e0d040868324800f011400880f9000e028463e80a90132029a054c5f307160572053cc7d02ca05cc53440a1800e004407c801f133e2a4c0718169152d001e022801101f200bc02a80f7000e0b142f9835d18fa0e2c04480a109ee067456189ef032202ec0dd89bc81431ab40f180331359022663e8089013313dc037c1731585001e022801101f2007c03789f10346305c35686bd000e0ab2037c42701f201540378cbd019e022427b8b6502be046c3324089982e1ab435e80010c8a0222037c06f09ee067c5b2803317160782037cc170d5a1af4019815f15a101164b680110caa03e4022893b121e05a449e40458022007c02285f3071601bc48f819903c501be2f9838b00de14e435e815f12cd01be2558976808b25e4491815f0d7a14e44be4029953201b45364011802201541b98325076200bc07b802906ba030c269806f061900a600f8b4f00230d940088965008a00a44cc809582e6299a022c01112ca0d9400f8c7d013227a40d6849b03a634ca014c01112ca0d9402a8373064a0ec41da8c13003e00bc07b8029058a0d7406184d304fa312c186817f18e616d411a8045024e276420a8173147500a61b28acd02e627a2008c01f002231f45438011013206b400f8029038631f4034863b0d7e18fc33486390cb61914320863100aa32f40678365084e059c09d85390222068c053849b03a6345405e402998fa25aa008c365002200a404a84f7158605cc4ce409580aa0dcc19283b11826007c01780f7150e17cc1ae80c309a6312c047852d061a05fc2da80bf0142100c3a187510e7a1d4c0f884450d3a04ac24a80a9049100a6008836500aa0dcc19283b1076a304c00f802f01ee109c01484ef09f213dc04a817f0b6a033c0118ac318e62e6c019822b046a019406f86390c7e023c16d86450cb619a409f82e503e606b405385f306ba17fc0e380bf0142100c0418160814f068c30d8a5c812b007c625835d169100a6213805506e60c941d883b51826007c01780f706f61aa40b386ad0d7e1b0c0d680330da219ac04a817f087616d4067813f05ca008c6398b9b045607cc06f844505b6029c2f984d30bfe1a7405f84030af6181401440a7935e0f4451e409598960c6c1ae838b142234440948a3c80c308ac2a64011807a0d9402a8373064a0ec400f802f01ee018427c84f7012a25f44c082c506ba054c0c88010812b13dc625835d12f901861b28c1308e2015407b837b0d7e1b0436886eb00c20b142f9827d0716344404a842880c3248c24d8060803f007c06980a716b225d44f58a91065a0a5c2a786bf00021aca053c0d3003e01540538cbd00fe111c06480d501fe266206ac4f5092e03540dc82f081ab03fc4f240c989ea039a053c4f501a6007c07680a71332299c01981bf022a0d52053c0ed01a6007c06a80c9037e2d5421080a681db13d4069801f01cf25c449c891d023617c414b40d3803e03e407380ed01ea2a6427e80d281eb03e407681b900d2029431c863f09fa1b4c5b3814713ed03b632a897b124a25041df897f09fa0dec2a786bd001a33ba073c01f01da039c07a841901fe266a07ac1b9014d03b600f80f90caa358c35e80ed1276058c48740ed8caa358c35e896702be246a073c4f501af06e405240a780aa01042f3844718960d041a48c13014e0c9203fc05508d1007e00f8b3d003e2a2403f801f037206bc052c0690c761afc213837b066a0cdc0f3407f92da007e052801f00fe06b40df809901a901fe03f80a481ab03fc4d540a5803e13d41b2849706e6304c238803d123a358c36086eb00c3074c26d401f80c2007c254807f035a02642e8407f80fe035c6b1407f81fe01fa030c4f5003e0d940dc8166803f12a400f81ad0132051400f81ad00c2026602a8373064a0ed4609802f0082066c65e808d0876008c23c816b0456037c05280990692047a046c05506e60c941d880f700820c6c10e816d014a14ba030c01f035a0d9424b84f506e6304c238803d1ac61b0437584d90b9a136c361866b0d7e2f1c02a8325076212a40208cd501aa018c1ec82db011a00b4073843909e6104c223811101da03d418d82e10aa2018415e85c081ab125c1b28d630d7a02540d08ba0812b074c486408d86e6304c66a801f00aa0c941d883b50082018c16d802d011a0c6c0bf843b0b6a04dc2a6408d835a12a41c5855100c205642e082fd0119007e1b2849709ea0dcc6098471007a358c36086eb09b2136c16683ff02f61afc5e384b901aa1c6c34a85e7088e0c6c1c58c4b0692168c2ca85930b9a19ec3688055064a0ed40208d1104d6007c04a8cd5005a06a416d824b00c207b417e840103d6023615b808d057d07b64938c57129506a64868c571259007e6258349063601541b98325076201040cd801f005a05040d440d381a62a5201ec03d12c9079e020846f00d1011602280a1062d01fe03f899682cb05946b340f181e22c0a0efc4270842)))) (q (q (ReplayFast.packedGroup 6 0x5400680fb06ce005c24c81b90c6a0b7c052806909de18e4322865b0c36070c46e8b23149a15f413781cd00522872040c015001a005c00080030082020402a83750e1a2b0c6098033037e345c23a8cd50d9619042d28631069200b4065838707ce07345a6806785da0154033870c8103005431a800d0002000c07d85d300d20294277801709fe190431886390c7e1b4c0a38ac316462c7c1768512802b005c008800d0dae000400a819b038601ec02a83750e1a03dc2a58c1300de01fc23a844708ce12640dc886d00d613bc27f8b6105fa188400fc4e30c4e007c072407b81f6005c58a4015801a0d9c00b80010006010400a805506ea1c340038ac305da304c5468033037e345c24c847519aa146c31d85a5039a1afc1a48685019600b45b0838700cf142c03d83b6802b03ec588800d0002000c07d85d3002e0d9c04084ff09321ba437c8015088e019c28d8641039e1b9c337863109762ac4041c1430fa62eec0ad82450e26027a040c49901f6303425b84470df22c42035cc0d096d005e00681b90932005c02a800100d632f400881c3033613f436b806f181a12dc223807f811a01fa037c0550e1a03041ba8c1308ea03dc1ad86e90e32047c06f8483004e30e2035c00d09fa01ac24c81b901a20294532406b802e00040018007001a13f424c80d1157d005e00684fd002201ac0cd81c3093206e460684b7088e0c6c00b8149025e16d40a584030d7101ae006821f009313f416a40298062146a008c029001a004457481c1150900a627e8011001a1b5405b401180220184014804913cd018600080550dae000c00380371979012601480010022015436b8049197a00dc59c403d86f62ed420b803c80930004001800d0022016402a870d06ea304c23a802915e60d9c07b86d70082001c0e582ed158605341528a8d0066345c1a484990a3618ec06581cd0d7e1a145b0850b04ed00a6000801100aa003436b84fd005206e4024819b197a00dc03089bb16f60892030c499096e2ed422381250636142c201883c809313f4000800d0006001c16a89aa805302dc008805500021c340068059005232f4060836709fa03dc36b803715020894320863b0dce1afc1bd8685082e2cfc5da850b05ee00f62c980b8806f015438680c106ea304c23a80f706b61ba413086f90e32047c06f806b09062ebc1148be5094e176c041841307e21642014c00d09fa00040018007044a190437380d9074e2afa008c02901f60044570800d038218d2014c4fd01f6004456e86d50019004608480fb139a003431a80fb162a0d9c1ad80fb0002010427e80290c761afc342837b1636031c008402981f6089456e400d8002000c4b5800d12d1007e2d683b10865003648d84fd06ce0004006801f007a00dc066837b0d7e2f1c35e80550e1a066c2a580c101ee0dd401481c30dae010424c893707a204d4497896704de0ec404680df030a111c107825d04e215d425a4037803e003436b800100060104066805506ea016438682ed01ee304c23a82a50692259466a80cb005a0c841c38037158624f449081b306ce126416f898102720bf42e785ad032e08fc07282630a9500de48d84fd06ce24dc4a483ab07f100a60068964803f0004001896b016e246c0068965126e0d9c4b484fd067d003636b800100820d6c00687190336033402a86e904c2047c62583750a961c34191839108be01ac5d780b5185a15fc2ed822904b21dcc013841302d60fc40e18083006d00360008003000e0332000c00100520122000c00d01f60004030819b16320d6c374811f1896152c22f801e80c3003400080071631012607e800d81f60032008c4211625003600680290002004446c8080802300340008029002100560198014802318d41b2804909ee00444e740498092033410f817513990126017830f0c2602c44ab4029805e00041ad802580aa1ba408f80f71a1a0e4407085af1896116c08f801f0a9607bc0f284c8803f010400f8025016a030411584790135009602a8569064a31cc1a78060801b003458b800d02aa255a006c36500020d6c02080550dd2047c6258447004a001c0cd8cbd003e00342b5816b035a00a44cf893f0486281a014c523126d0096000835b023e312c2238391072e015407b86e90dae0d940208007033632f422f8beb003e00342b5816b035a07ac0f480290a4601a431d86bf05a601241bd80eb004a2d42024c36509ee068c1218a3280531b5c01485e712d500a621580c512de00962d58024801b070c006401f804633fc20f400d801a0d3c1b98baf083e30e42a6400d80aa0c940118c390169001e1ad8c4b062603cc1524001800e0424000800c802301bc4ac4001800e18d41b28001002200a400f80fb136e273c27b8045836a059a014c0070c6a0d94044800701990046003863506ca0004008801f01f622144e784f70d521ab44c3803300b6269200fc007000218d4077801186ca02240664001800e18d4000800d800e03f2000c00109ee13d400380fb1641000600380fb00220d94213837b0d7a191400083d106ca109c1bd86bd0c8a1b0437586bf0cf62f1c07d887910ee256c4ac8497023a074c2ee844d09ba352408c84730016003436381ab04ae1472008c9d101ae245a000c6ad000219fa003c01101f2007c0038029008a2a3c4cc8a9118fa0252022c029000e) (ReplayFast.packedGroup 6 0xbc01f804109320c0c1b7800f0002304c3868cbd0ae611d41048b710166002c29286a30a31019e24c81b90b3213ec60440618b3213ec25a401383360ddc28585d700260182015c08500c6065200ec107003a084c0e184cd07360fcc10580db005501762c2805c80c313941508181184a05c202fc347094e1294628831c80b7015438683b506ee304c25685cf0306065c06e854a806f066c2a58067006d00160e98457037200144438068804b0d7436b802480a7016c029405d808e028a026c37102e5012e100818a8003000452740498002239a022c0010a09010e0008b2a80830004593403f80022be2017c001143d00b60008b2c80530004597402380022382010c00111c9007e0008b2880370004587401980022aea00ac00113a500460008b24801f000453d400d92be000600082c100820006016800f003600d41818011001a07140cd802901f60d9c0018001003e008400c813d00aa161c3568cbd0c720c1c00a86450cb62d0430d837314a6008c16d40218666006a00fc01b001e004400681c5033600a407d80010666006402a8cbd002a007c04e8b4c803f23cc28680210dee02da00ac0cf11e6003401f8011000601341b98015004610fc06f401b80022c14007801b06ce00bc0e9801e805f00a400085391601007e35f86bd0c7619142c5806480370004582801106be00a40068367000213dc00d801f06f60b4c421804b161601542db82a3094232f200fc00f002200340e2802906ce000435f86bd0cf619141e3849b03a6177402e8075022206d40058179147e06ac2e1810705e5006e01484f701f600341b380110002007c02a804308c6117400d837b05a6012c58581bd0545006e0078011001a07140cd8029005e000435f86bd0c761914600889b03a6177402e81110226046c0da89ff1432006c5094043802200340e2819b000604bc353886b00e61202014ca85066600a201ec44704090036006802d8022000c0008120801b00b41b38173001a0ccc561402d85de003601e802d001900f600080af002100b61b381730091006e082801a8057084c043810704a10046015833300222d22015c01100022c1a008c02b00220b02015c041002301140158055001e004465e80f706ce0ccc01a819b0dae0004542802d06ea1c3402c8327018211d40218b870b4e08fc24c81b90dba190431f863b0dce1b4c35f868500be142c17b85e30c4200f427580b706f20d1c07481d914a6040c09e404380aa32f41998a85019e010c026ca29168210c4139404380aa32f438680c1006a0d9c1998a850336053c00088ed11e228a406f8c01093206e4120825d04c618e431d851b0c8a1afc0e681d1039e045c342863700be19c437f850b0c42063c2b7847f021e1ffa016c00f002203fc0854011801e00040148011160a03c458184fd03720722008c045001e066c014804d005a0d9c0008b0509fa12640dc8167181a01ac5808bb50b26010c0028031142e004405b80e90d9a1454522404380020d5424684170856010c02f404d81fe003a022c00f008a0d9c199855d1586345c31d86bf150a1a1468b86410c6219bc3738639037e0fd401a8303093207540e78cef09760f94041404b800203c2024c001155901160078001155a012458240438a16175c41b81e90c4900ae07d80010431004e0eb80130055010600089c2805b00045844029800229d200fc00115ed005611b823b008621ac639816e8023041c2b6400f85de00364a980018002000c006801113bd003601483e10022003436b80010006010400a805506ea1c3407b8c13075200b40cd8cbd019e01842138659001e070c03f846710da007c21c804516ca0ec40c283d70bb6104c0888283027628cc333826f02ee2972022c015001a01540168cbd00021c3401483e10dae003c0cd80f706ea304c0e1807f08ce21b400f843900c2109c1b3801100060114515826f14aa2d4415c8352808b35a424784931071003e0148061084e003400a8055005a32f4067800106ce004400184cf15d6003c484890715e601a40b386390c7e19143348117027604fc08c82eb05d2140c377804b0d1a073c03a400f8002000c0088aeb001a00a4030801500aa1c341d483750cb200b465e80c1033603dc02c836707c21b5c0078b870b4e08fc5a185df036a059c277836109d60d1c056400f8002000c0088aeb001a00a4030801500aa00b465e819b06ce0f84087804509de181c026800e805b0004014801100060184213802c80c300040088130805b2b145a4806d001900a600a8029005a066c2a586d700020184033c1c300dd00b60008003002a001c014c01102ae000200bc1050675005607d80010266004600086d7001a004400a8029005a0f840e1819b002e22444ce81b901f602944e784ff00aa0dd4386854b13f2304c03f86bb003d00b600880290386066c00a80170dae000403d854b00de279a014c015002e00340008003008206e403d805506ea1c340038ac31826279c01984990286345c23a8cd5012219042d289f90c620d240d2802d019607341c38066802b005c008800d0dae00040018367002a0f84040814f0336070c014805506ea1c3407b854b182601fc223846710da12640dc801f0872022421382df0512212441a859f04a502261f08a9b0c221094144401f88ea142c17e801f0af900a600880810336)) (q (ReplayFast.packedGroup 5 0x139c000400986e232340a881b10d0600ec24286628007006c01f8c010c721914001802d06e2002c00881d3009a14a403a8019035a00240cd80128017003c00d803f180218e432286410c62000c01683710dee074c24d80b700ea01dc0058111022606ac0008265002d006e001808f0042008c00d80250185008e0108c7d0032000c016804f06e2074c5c78c8c8043010c00180050059001e0168003800e000a009c5870c7a193c018838d02fa00f404b4007801e008424c80070022004c00c800d037212a403486410c7218fc373863101161b4c6308041003e0bb40e6845100c212b401440078042004c00684a9000e06e400c801b001e013c1b583050066345c20286410c7200043188645197e00e2009c499001a06e400786d7009200840238037002201a432086390dce18c432d808b008201140098023016e168c02b84bb0002111c02f83e28047066c36b80490042070c01581890002009c20280ad0035004e00f81b900d218fc36986390cb6190431886e709321b5c024804706920d1c01180b7181e168c02b84fb097600040148447010a016c0094023868e066c02481c30ab6084c29f8189088e0c5402580230b9e00a2022c00f093200440dc80690c72022c02083770c821b9c0cd84a9004200bc018801f00ce00a428580450c4212b405b810f06ae0d1c60785a300ba12ec2448800808b00c40078499002206e403486390116010432286410c621b5c0248021008e07340918ce9034e1684005814104ca000403880510222169c0ed8c39017900de00786d700920084023835b006e006c02784050002018c04983d3001e00840208573005e0e640554039828633bc31580791775008e28b833d0b3206e425d4021807e0084001c00300850086010800d00aa007c2278059001e1b5c024803506ea00e436e84990372190431c83f50dce19bc318865b07162e5c25d84ef09f61a0c0148019033632f45c380db0b4e08fc31085d9016e13ac2d1855f068e00441c780008043006c035800f007e003401a8003008632c400083d9009e0dac01180210072133c197806d0022019465786410c7e06e408886e70d3e1b4c14685c504ca02dc148804480db00e4321817880d7003c00d804f06d600fc020807d001901162d1849909e212ec022844908aa0c4437783ed07820f0c35040618a2e0cf40304057836e040201cc003007e0c2c01f8043007200342ae85330032007c0178c010c8219bc0df868317fd00e600680570086007c017803f037200e202bc00d00aa015c021801f005e00fc008844f0e1a32f41da864b17fe037c27784fb04c611fc014405786ea015402b86d70086) (q (ReplayFast.packedGroup 1 0x401f837103a6126c002804318fa1b6400c40018936074c01a86d7000600bc024801f001200640cd800f000a1bdc02180b703ba117400e801100a6) (ReplayFast.packedGroup 0 0xa800d000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19921 : (runProg 6 (evenMask 217) (s19921,get4 s19921 0) p19921).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [4, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [21] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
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
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [58] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [58] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 51] [58] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6675 := (m.poolC false [46, 51] [58] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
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
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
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
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h14 h21 h24 h36 h38 h44 h68 h72 h85 h88 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u71 := (R u88 (R u72 (R u68 Z385 68) 72) 88)
  have u70 := (R u88 (R u72 (R u68 Z391 68) 72) 88)
  have u80 := (R u88 (R u72 (R u68 Z396 68) 72) 88)
  have u104 := (R u88 (R u72 (R u68 Z398 68) 72) 88)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s19921 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5086 u14 14),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z7181 u44 44) u108 108),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2401,Z3278⟩,⟨⟨(R u1 Z424 1),(R Z6082 u70 70),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1504,(R (R (R Z7468 u44 44) u80 80) u108 108),Z1504,Z1504⟩,(R u36 Z2650 36),Z3525⟩,⟨⟨Z703,(R Z6674 u116 116),Z703,Z703⟩,⟨(R Z1655 u80 80),(R (R Z7748 u44 44) u108 108),(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z2876,Z3859⟩,⟨⟨(R u91 Z977 91),(R (R Z7033 u70 70) u116 116),(R u91 Z977 91),(R u91 Z977 91)⟩,(R u121 Z2096 121),(R u57 Z3118 57),Z4306⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z5176 u14 14),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u27 Z1364 27),(R Z7267 u104 104),(R u27 Z1364 27),(R u27 Z1364 27)⟩,Z2444,Z3311⟩,⟨⟨Z498,Z6214,Z498,Z498⟩,⟨Z1535,Z7513,Z1535,Z1535⟩,(R u101 Z2732 101),Z3613⟩,⟨⟨Z739,(R (R (R Z6897 u70 70) u71 71) u116 116),Z739,Z739⟩,⟨Z1811,(R Z7791 u116 116),Z1811,Z1811⟩,(R u121 Z2931 121),Z3886⟩,⟨⟨(R u21 Z1044 21),(R (R Z7080 u71 71) u80 80),(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R Z2165 u108 108),Z3176,Z4410⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z5409,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1394,(R (R Z7346 u44 44) u108 108),Z1394,Z1394⟩,(R u121 Z2525 121),Z3378⟩,⟨⟨(R u91 Z548 91),(R (R Z6375 u44 44) u108 108),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1553,(R (R Z7547 u44 44) u108 108),Z1553,Z1553⟩,Z2796,Z3694⟩,⟨⟨Z830,(R (R Z6944 u70 70) u80 80),Z830,Z830⟩,⟨(R u101 Z1889 101),(R (R (R Z7823 u44 44) u108 108) u116 116),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u57 Z2952 57),(R Z4134 u14 14)⟩,⟨⟨Z1115,(R (R Z7129 u71 71) u104 104),Z1115,Z1115⟩,(R u37 Z2281 37),Z3203,Z4542⟩⟩,⟨⟨⟨(R (R u68 Z191 68) u100 100),Z5848,(R (R u68 Z191 68) u100 100),(R (R u68 Z191 68) u100 100)⟩,⟨(R u91 Z1429 91),(R Z7394 u116 116),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2584,Z3446⟩,⟨⟨Z618,(R (R (R Z6601 u44 44) u104 104) u108 108),Z618,Z618⟩,⟨(R u91 Z1597 91),(R Z7701 u116 116),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2841,Z3762⟩,⟨⟨Z920,(R (R Z7011 u70 70) u104 104),Z920,Z920⟩,⟨(R u37 Z1959 37),(R Z7839 u116 116),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 (R u91 Z3029 91) 121),Z4206⟩,⟨⟨(R u88 Z1236 88),(R (R (R Z7156 u44 44) u71 71) u108 108),(R u88 Z1236 88),(R u88 Z1236 88)⟩,Z2329,Z3258,Z4702⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z5095 u14 14),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1329,Z7205,Z1329,Z1329⟩,Z2415,Z3282⟩,⟨⟨(R u65 Z443 65),(R (R (R Z6142 u44 44) u71 71) u108 108),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1511,(R (R (R Z7472 u44 44) u80 80) u108 108),Z1511,Z1511⟩,Z2660,Z3570⟩,⟨⟨(R (R Z718 u70 70) u80 80),(R Z6691 u116 116),(R (R Z718 u70 70) u80 80),(R (R Z718 u70 70) u80 80)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z7752 u44 44) u108 108),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u88 Z2889 88),Z3863⟩,⟨⟨Z989,(R (R (R Z7046 u44 44) u71 71) u108 108),Z989,Z989⟩,Z2112,(R u121 Z3138 121),Z4326⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5188 u14 14),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u91 Z1379 91),(R (R (R Z7274 u44 44) u108 108) u116 116),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2451,Z3316⟩,⟨⟨Z506,(R (R Z6266 u44 44) u108 108),Z506,Z506⟩,⟨Z1539,Z7522,Z1539,Z1539⟩,Z2753,Z3617⟩,⟨⟨(R (R Z772 u71 71) u80 80),(R (R Z6909 u70 70) u104 104),(R (R Z772 u71 71) u80 80),(R (R Z772 u71 71) u80 80)⟩,⟨(R Z1815 u100 100),(R (R (R (R Z7799 u44 44) u104 104) u108 108) u116 116),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u121 Z2936 121),Z4054⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),(R (R (R Z7088 u44 44) u71 71) u108 108),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,Z2170,Z3186,Z4470⟩⟩,⟨⟨⟨Z88,Z5491,Z88,Z88⟩,⟨(R u27 Z1398 27),(R (R Z7363 u44 44) u108 108),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2547,Z3386⟩,⟨⟨(R u91 Z557 91),(R (R Z6506 u44 44) u108 108),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1560 27),(R (R Z7551 u44 44) u108 108),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2803,Z3719⟩,⟨⟨(R u65 Z859 65),(R (R (R Z6952 u44 44) u70 70) u108 108),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 Z1893 101),(R (R (R Z7827 u44 44) u108 108) u116 116),(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u121 Z2974 121),(R Z4154 u14 14)⟩,⟨⟨Z1139,(R (R Z7133 u71 71) u116 116),Z1139,Z1139⟩,(R u37 Z2294 37),Z3207,Z4626⟩⟩,⟨⟨⟨(R (R (R (R Z271 u5 5) u8 8) u14 14) u38 38),Z5857,(R (R (R (R Z271 u5 5) u8 8) u14 14) u38 38),(R (R (R (R Z271 u5 5) u8 8) u14 14) u38 38)⟩,⟨(R u21 Z1461 21),(R Z7406 u80 80),(R u21 Z1461 21),(R u21 Z1461 21)⟩,(R Z2588 u116 116),Z3472⟩,⟨⟨(R (R Z642 u5 5) u14 14),(R (R Z6630 u44 44) u108 108),(R (R Z642 u5 5) u14 14),(R (R Z642 u5 5) u14 14)⟩,⟨Z1618,(R (R (R Z7714 u44 44) u108 108) u116 116),Z1618,Z1618⟩,Z2855,Z3823⟩,⟨⟨Z929,(R (R (R (R Z7018 u44 44) u70 70) u108 108) u116 116),Z929,Z929⟩,⟨(R u37 Z1970 37),(R Z7845 u116 116),(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z3074,Z4230⟩,⟨⟨(R u88 (R u72 Z1241 72) 88),(R Z7160 u71 71),(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,(R (R Z2351 u14 14) u38 38),Z3265,Z4722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5120 u14 14),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1347,Z7212,Z1347,Z1347⟩,Z2430,Z3292⟩,⟨⟨Z475,(R (R Z6156 u71 71) u116 116),Z475,Z475⟩,⟨(R Z1524 u14 14),(R Z7477 u80 80),(R Z1524 u14 14),(R Z1524 u14 14)⟩,Z2665,Z3578⟩,⟨⟨Z724,(R (R Z6887 u70 70) u71 71),Z724,Z724⟩,⟨(R u36 Z1726 36),(R (R Z7776 u44 44) u108 108),(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R u57 Z2917 57),Z3875⟩,⟨⟨(R (R Z1014 u4 4) u24 24),(R (R Z7071 u71 71) u80 80),(R (R Z1014 u4 4) u24 24),(R (R Z1014 u4 4) u24 24)⟩,Z2148,Z3155,Z4346⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5294,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 Z1384 91),(R Z7283 u116 116),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2464,Z3326⟩,⟨⟨Z512,Z6282,Z512,Z512⟩,⟨Z1545,(R (R Z7532 u44 44) u108 108),Z1545,Z1545⟩,Z2768,Z3635⟩,⟨⟨Z783,(R (R Z6928 u70 70) u116 116),Z783,Z783⟩,⟨(R u36 Z1824 36),(R Z7807 u104 104),(R u36 Z1824 36),(R u36 Z1824 36)⟩,(R u121 Z2942 121),Z4094⟩,⟨⟨(R u21 Z1101 21),(R Z7093 u71 71),(R u21 Z1101 21),(R u21 Z1101 21)⟩,Z2207,Z3193,Z4502⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z5737,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u27 Z1402 27),(R (R Z7378 u44 44) u108 108),(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2554,Z3417⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z6546,(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨(R u91 Z1580 91),Z7558,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2808,Z3743⟩,⟨⟨Z894,(R (R Z6988 u70 70) u116 116),Z894,Z894⟩,⟨(R u101 Z1898 101),(R (R Z7831 u44 44) u108 108),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z2978 121),(R Z4174 u14 14)⟩,⟨⟨(R u21 Z1162 21),(R Z7142 u71 71),(R u21 Z1162 21),(R u21 Z1162 21)⟩,(R u101 Z2310 101),Z3234,Z4658⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),Z5872,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1483,(R (R Z7440 u80 80) u116 116),Z1483,Z1483⟩,Z2594,Z3508⟩,⟨⟨Z648,(R (R (R Z6639 u44 44) u108 108) u116 116),Z648,Z648⟩,⟨Z1629,(R Z7719 u116 116),Z1629,Z1629⟩,Z2860,Z3829⟩,⟨⟨Z933,(R Z7022 u70 70),Z933,Z933⟩,(R u37 Z1974 37),(R (R Z3099 u108 108) u116 116),Z4246⟩,⟨⟨(R u88 (R u72 Z1247 72) 88),(R Z7164 u71 71),(R u88 (R u72 Z1247 72) 88),(R u88 (R u72 Z1247 72) 88)⟩,Z2367,Z3270,Z4922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5158 u14 14),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1355,Z7252,Z1355,Z1355⟩,Z2437,Z3300⟩,⟨⟨Z488,Z6194,Z488,Z488⟩,⟨Z1529,(R (R Z7484 u80 80) u116 116),Z1529,Z1529⟩,(R u37 (R u21 Z2710 21) 37),Z3596⟩,⟨⟨Z732,(R (R (R Z6893 u70 70) u71 71) u104 104),Z732,Z732⟩,⟨(R Z1761 u100 100),(R (R Z7780 u44 44) u108 108),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u57 Z2926 57),Z3881⟩,⟨⟨(R u88 Z1026 88),(R (R Z7076 u71 71) u80 80),(R u88 Z1026 88),(R u88 Z1026 88)⟩,Z2161,Z3172,Z4374⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5400,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u91 Z1389 91),(R (R Z7313 u44 44) u108 108),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R (R (R Z2487 u80 80) u104 104) u108 108),Z3372⟩,⟨⟨(R u27 Z531 27),(R (R (R Z6323 u44 44) u80 80) u108 108),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1549,Z7538,Z1549,Z1549⟩,(R Z2777 u38 38),Z3666⟩,⟨⟨(R (R Z798 u8 8) u14 14),(R (R Z6940 u70 70) u80 80),(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,⟨(R u37 Z1882 37),(R (R (R Z7819 u44 44) u108 108) u116 116),(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R u57 Z2947 57),Z4114⟩,⟨⟨(R u21 Z1105 21),(R (R (R Z7121 u44 44) u71 71) u108 108),(R u21 Z1105 21),(R u21 Z1105 21)⟩,(R Z2220 u108 108),Z3199,Z4522⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5750,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1423 91),(R (R Z7382 u44 44) u108 108),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2561,Z3437⟩,⟨⟨(R (R Z591 u4 4) u44 44),(R (R Z6576 u44 44) u108 108),(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨(R u91 Z1590 91),Z7566,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2827,Z3752⟩,⟨⟨Z906,(R (R Z7005 u70 70) u116 116),Z906,Z906⟩,⟨(R u101 Z1904 101),Z7835,(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R u121 Z2982 121),Z4194⟩,⟨⟨(R (R Z1200 u71 71) u85 85),(R (R (R Z7152 u44 44) u71 71) u108 108),(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,(R u101 Z2317 101),Z3246,Z4678⟩⟩,⟨⟨⟨Z406,(R Z6067 u70 70),Z406,Z406⟩,⟨(R Z1499 u85 85),(R (R (R Z7454 u44 44) u80 80) u108 108),(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R Z2642 u116 116),Z3517⟩,⟨⟨Z666,(R (R Z6646 u44 44) u108 108),Z666,Z666⟩,⟨(R u88 Z1643 88),(R (R (R Z7741 u44 44) u104 104) u108 108),(R u88 Z1643 88),(R u88 Z1643 88)⟩,Z2867,Z3837⟩,⟨⟨(R u27 Z941 27),(R Z7028 u70 70),(R u27 Z941 27),(R u27 Z941 27)⟩,(R u36 Z2028 36),(R (R Z3103 u108 108) u116 116),Z4266⟩,⟨⟨(R u57 (R u27 Z1269 27) 57),(R (R Z7169 u71 71) u116 116),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,Z2376,Z3274,(R Z5081 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5089 u14 14),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z7194 u80 80) u104 104),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2404,Z3279⟩,⟨⟨(R u65 Z434 65),(R (R Z6086 u70 70) u116 116),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1505,(R (R (R Z7469 u44 44) u80 80) u108 108),Z1505,Z1505⟩,(R u36 Z2655 36),Z3564⟩,⟨⟨Z704,(R Z6675 u116 116),Z704,Z704⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z7749 u44 44) u108 108),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R Z2881 u24 24),Z3860⟩,⟨⟨(R u91 Z980 91),(R Z7035 u70 70),(R u91 Z980 91),(R u91 Z980 91)⟩,(R u121 Z2100 121),(R u121 Z3132 121),Z4314⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5177 u14 14),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z1365 27),(R Z7271 u104 104),(R u27 Z1365 27),(R u27 Z1365 27)⟩,Z2445,Z3312⟩,⟨⟨Z499,Z6238,Z499,Z499⟩,⟨Z1536,(R (R Z7515 u44 44) u108 108),Z1536,Z1536⟩,(R u101 Z2734 101),Z3614⟩,⟨⟨Z763,(R (R Z6898 u70 70) u71 71),Z763,Z763⟩,⟨(R Z1812 u100 100),(R Z7793 u116 116),(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u121 Z2932 121),(R Z3903 u14 14)⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),(R Z7085 u71 71),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,(R Z2166 u108 108),Z3178,Z4414⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5412,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u27 Z1395 27),(R Z7354 u104 104),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u121 Z2529 121),Z3380⟩,⟨⟨(R u91 Z550 91),Z6378,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1554 27),(R (R (R Z7548 u44 44) u108 108) u116 116),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2800,Z3696⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z6948 u70 70),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u101 Z1890 101),(R (R Z7824 u44 44) u108 108),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u57 Z2953 57),(R Z4138 u14 14)⟩,⟨⟨(R u88 Z1132 88),(R (R (R Z7130 u44 44) u71 71) u108 108),(R u88 Z1132 88),(R u88 Z1132 88)⟩,(R u37 Z2284 37),Z3204,Z4546⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z5850,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1430 91),(R (R Z7403 u80 80) u104 104),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2585,Z3447⟩,⟨⟨Z630,(R (R (R Z6602 u44 44) u104 104) u108 108),Z630,Z630⟩,⟨(R u91 Z1598 91),(R (R (R Z7705 u44 44) u104 104) u108 108),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2850,Z3763⟩,⟨⟨Z924,(R (R Z7015 u70 70) u104 104),Z924,Z924⟩,⟨(R u37 Z1960 37),Z7840,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 (R u91 Z3038 91) 121),Z4210⟩,⟨⟨(R u88 (R u72 Z1237 72) 88),(R (R (R Z7157 u44 44) u71 71) u108 108),(R u88 (R u72 Z1237 72) 88),(R u88 (R u72 Z1237 72) 88)⟩,Z2332,Z3259,Z4710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z5100 u14 14),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1330,Z7206,Z1330,Z1330⟩,Z2418,Z3283⟩,⟨⟨(R u65 Z450 65),(R (R (R Z6143 u44 44) u71 71) u108 108),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1513,(R (R (R Z7473 u44 44) u80 80) u108 108),Z1513,Z1513⟩,(R u36 Z2661 36),Z3572⟩,⟨⟨(R (R Z719 u70 70) u80 80),(R Z6700 u116 116),(R (R Z719 u70 70) u80 80),(R (R Z719 u70 70) u80 80)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z7753 u44 44) u108 108),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u88 Z2894 88),Z3866⟩,⟨⟨(R (R Z1010 u4 4) u24 24),(R Z7058 u71 71),(R (R Z1010 u4 4) u24 24),(R (R Z1010 u4 4) u24 24)⟩,Z2117,(R u121 Z3144 121),Z4334⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5189 u14 14),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z1380 91),(R (R Z7275 u44 44) u108 108),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2455,Z3317⟩,⟨⟨Z507,(R (R Z6267 u44 44) u108 108),Z507,Z507⟩,⟨Z1542,(R Z7523 u104 104),Z1542,Z1542⟩,Z2755,Z3618⟩,⟨⟨(R (R Z774 u71 71) u80 80),(R (R (R Z6910 u44 44) u70 70) u108 108),(R (R Z774 u71 71) u80 80),(R (R Z774 u71 71) u80 80)⟩,⟨Z1817,(R (R (R Z7800 u44 44) u104 104) u108 108),Z1817,Z1817⟩,(R u121 Z2937 121),Z4062⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),(R Z7089 u71 71),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,(R Z2193 u44 44),Z3187,Z4486⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5734,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u27 Z1399 27),Z7364,(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2551,Z3388⟩,⟨⟨(R u91 Z558 91),(R (R Z6508 u44 44) u108 108),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1565 27),Z7552,(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2804,Z3722⟩,⟨⟨(R u65 Z866 65),(R Z6958 u70 70),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 Z1895 101),(R (R (R Z7828 u44 44) u108 108) u116 116),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2975 121),(R Z4158 u14 14)⟩,⟨⟨(R (R Z1146 u70 70) u85 85),(R (R Z7137 u71 71) u104 104),(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,(R u37 Z2296 37),Z3209,Z4642⟩⟩,⟨⟨⟨(R (R (R Z272 u5 5) u14 14) u38 38),Z5869,(R (R (R Z272 u5 5) u14 14) u38 38),(R (R (R Z272 u5 5) u14 14) u38 38)⟩,⟨Z1470,(R Z7408 u80 80),Z1470,Z1470⟩,(R Z2589 u116 116),Z3475⟩,⟨⟨(R (R Z643 u5 5) u14 14),(R (R Z6636 u44 44) u108 108),(R (R Z643 u5 5) u14 14),(R (R Z643 u5 5) u14 14)⟩,⟨Z1622,(R (R Z7715 u44 44) u108 108),Z1622,Z1622⟩,Z2856,Z3824⟩,⟨⟨Z930,(R (R (R Z7019 u44 44) u70 70) u108 108),Z930,Z930⟩,⟨(R u37 Z1971 37),Z7846,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R Z3075 u44 44),Z4238⟩,⟨⟨(R u88 (R u72 Z1243 72) 88),(R Z7161 u71 71),(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,(R (R Z2353 u14 14) u38 38),Z3266,Z4726⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5127 u14 14),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1350,Z7238,Z1350,Z1350⟩,Z2432,Z3293⟩,⟨⟨(R Z480 u14 14),(R Z6162 u71 71),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R Z1525 u14 14),(R Z7480 u80 80),(R Z1525 u14 14),(R Z1525 u14 14)⟩,(R u36 Z2666 36),Z3579⟩,⟨⟨Z726,(R (R Z6890 u70 70) u71 71),Z726,Z726⟩,⟨(R Z1737 u38 38),(R (R Z7777 u44 44) u108 108),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u57 Z2918 57),Z3876⟩,⟨⟨(R (R Z1015 u4 4) u24 24),(R (R Z7072 u71 71) u80 80),(R (R Z1015 u4 4) u24 24),(R (R Z1015 u4 4) u24 24)⟩,Z2150,Z3158,Z4358⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5297,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z1385 91),(R Z7287 u116 116),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R (R (R Z2483 u80 80) u104 104) u108 108),Z3337⟩,⟨⟨(R u27 Z518 27),Z6286,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1546,Z7533,Z1546,Z1546⟩,Z2771,Z3641⟩,⟨⟨Z784,(R (R Z6932 u70 70) u80 80),Z784,Z784⟩,⟨(R u36 Z1830 36),(R (R Z7808 u104 104) u116 116),(R u36 Z1830 36),(R u36 Z1830 36)⟩,(R u121 Z2943 121),Z4098⟩,⟨⟨(R u21 Z1102 21),(R Z7094 u71 71),(R u21 Z1102 21),(R u21 Z1102 21)⟩,Z2211,Z3194,Z4506⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z5747,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u27 Z1403 27),(R (R (R Z7379 u44 44) u108 108) u116 116),(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2557,Z3432⟩,⟨⟨(R Z588 u44 44),Z6550,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1584 91),Z7559,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2810,Z3746⟩,⟨⟨Z896,(R (R (R Z6994 u44 44) u70 70) u108 108),Z896,Z896⟩,⟨(R u101 Z1901 101),(R (R Z7832 u44 44) u108 108),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2979 121),(R Z4178 u14 14)⟩,⟨⟨(R u21 Z1164 21),(R (R (R (R Z7145 u44 44) u71 71) u104 104) u108 108),(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R u101 Z2311 101),Z3237,Z4662⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),(R (R Z6030 u70 70) u71 71),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R Z1494 u85 85),(R (R Z7445 u80 80) u104 104),(R Z1494 u85 85),(R Z1494 u85 85)⟩,Z2595,Z3510⟩,⟨⟨Z650,(R (R (R Z6640 u44 44) u108 108) u116 116),Z650,Z650⟩,⟨(R Z1631 u24 24),(R Z7727 u116 116),(R Z1631 u24 24),(R Z1631 u24 24)⟩,Z2861,Z3830⟩,⟨⟨Z934,(R (R Z7023 u70 70) u116 116),Z934,Z934⟩,(R u101 Z1995 101),(R Z3100 u116 116),Z4250⟩,⟨⟨(R u88 Z1249 88),(R Z7165 u71 71),(R u88 Z1249 88),(R u88 Z1249 88)⟩,Z2368,Z3271,Z4933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5165 u14 14),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1356,(R (R Z7258 u44 44) u108 108),Z1356,Z1356⟩,Z2438,Z3301⟩,⟨⟨Z492,Z6196,Z492,Z492⟩,⟨Z1531,(R (R Z7485 u80 80) u116 116),Z1531,Z1531⟩,(R u37 (R u21 Z2716 21) 37),Z3598⟩,⟨⟨Z733,(R (R (R (R Z6894 u44 44) u70 70) u71 71) u108 108),Z733,Z733⟩,⟨(R Z1762 u100 100),(R (R Z7781 u44 44) u108 108),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u57 Z2928 57),Z3882⟩,⟨⟨(R u88 (R u68 Z1027 68) 88),(R (R Z7077 u71 71) u80 80),(R u88 (R u68 Z1027 68) 88),(R u88 (R u68 Z1027 68) 88)⟩,Z2162,Z3173,Z4378⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5403,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z1390 91),Z7314,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u121 Z2516 121),Z3373⟩,⟨⟨(R u91 Z541 91),Z6358,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1550,(R (R (R Z7539 u44 44) u104 104) u108 108),Z1550,Z1550⟩,(R Z2778 u38 38),Z3668⟩,⟨⟨(R (R Z799 u8 8) u14 14),(R (R Z6941 u70 70) u80 80),(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,⟨(R u37 Z1883 37),(R (R Z7820 u44 44) u108 108),(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u57 Z2948 57),(R Z4122 u14 14)⟩,⟨⟨Z1112,(R Z7122 u71 71),Z1112,Z1112⟩,(R Z2221 u108 108),Z3200,Z4526⟩⟩,⟨⟨⟨(R u72 (R u68 Z178 68) 72),Z5751,(R u72 (R u68 Z178 68) 72),(R u72 (R u68 Z178 68) 72)⟩,⟨(R u91 Z1424 91),(R Z7388 u116 116),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2573,Z3441⟩,⟨⟨(R u68 Z593 68),Z6582,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u91 Z1591 91),(R (R Z7690 u44 44) u108 108),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2829,Z3756⟩,⟨⟨Z908,(R Z7006 u70 70),Z908,Z908⟩,⟨(R u101 Z1936 101),Z7836,(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u57 (R u27 Z3003 27) 57),Z4196⟩,⟨⟨(R u88 (R u72 Z1230 72) 88),(R (R (R Z7153 u44 44) u71 71) u108 108),(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,(R u101 Z2320 101),Z3251,Z4682⟩⟩,⟨⟨⟨(R u1 Z408 1),(R (R (R Z6073 u44 44) u70 70) u108 108),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1500,(R (R (R (R Z7461 u44 44) u80 80) u104 104) u108 108),Z1500,Z1500⟩,(R Z2644 u116 116),Z3519⟩,⟨⟨Z668,Z6654,Z668,Z668⟩,⟨Z1645,(R Z7743 u104 104),Z1645,Z1645⟩,Z2870,Z3841⟩,⟨⟨(R u27 Z945 27),(R Z7029 u70 70),(R u27 Z945 27),(R u27 Z945 27)⟩,(R (R Z2035 u8 8) u38 38),Z3105,Z4270⟩,⟨⟨(R u57 (R u27 Z1270 27) 57),(R Z7170 u71 71),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,Z2379,Z3275,(R Z5082 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5090 u14 14),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1307,(R (R (R Z7195 u44 44) u80 80) u108 108),Z1307,Z1307⟩,Z2406,Z3280⟩,⟨⟨(R u65 Z437 65),(R Z6136 u71 71),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1507,(R (R (R (R Z7470 u44 44) u80 80) u108 108) u116 116),Z1507,Z1507⟩,(R u36 Z2657 36),Z3566⟩,⟨⟨Z707,Z6678,Z707,Z707⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R (R Z7750 u44 44) u108 108) u116 116),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R Z2884 u24 24),Z3861⟩,⟨⟨(R u91 Z982 91),(R (R Z7038 u71 71) u80 80),(R u91 Z982 91),(R u91 Z982 91)⟩,(R u121 Z2102 121),(R u121 Z3136 121),Z4318⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5179 u14 14),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u27 Z1377 27),(R (R Z7272 u44 44) u108 108),(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2449,Z3314⟩,⟨⟨Z501,Z6254,Z501,Z501⟩,⟨Z1537,(R Z7518 u116 116),Z1537,Z1537⟩,(R u101 Z2738 101),Z3615⟩,⟨⟨Z766,(R (R Z6899 u70 70) u71 71),Z766,Z766⟩,⟨(R Z1813 u100 100),(R (R (R Z7797 u44 44) u104 104) u108 108),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u121 Z2933 121),Z3915⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),(R Z7086 u71 71),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,(R Z2167 u108 108),Z3180,Z4442⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5437,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u27 Z1396 27),(R (R Z7355 u44 44) u108 108),(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2537,Z3382⟩,⟨⟨(R u91 Z554 91),Z6390,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1558 27),(R (R Z7549 u44 44) u108 108),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2801,Z3708⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z6950 u70 70),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u101 Z1891 101),(R (R Z7825 u44 44) u108 108),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u57 Z2956 57),(R Z4142 u14 14)⟩,⟨⟨(R u88 Z1134 88),(R Z7131 u71 71),(R u88 Z1134 88),(R u88 Z1134 88)⟩,(R u37 Z2285 37),Z3205,Z4550⟩⟩,⟨⟨⟨(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38),Z5851,(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38),(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38)⟩,⟨Z1447,(R (R (R Z7404 u44 44) u80 80) u108 108),Z1447,Z1447⟩,Z2586,Z3469⟩,⟨⟨(R (R Z639 u5 5) u14 14),(R (R (R Z6603 u44 44) u104 104) u108 108),(R (R Z639 u5 5) u14 14),(R (R Z639 u5 5) u14 14)⟩,⟨Z1606,(R (R Z7712 u44 44) u108 108),Z1606,Z1606⟩,Z2853,Z3811⟩,⟨⟨Z925,(R (R (R Z7016 u44 44) u70 70) u108 108),Z925,Z925⟩,⟨(R u37 Z1961 37),(R Z7843 u116 116),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 (R u91 Z3040 91) 121),Z4222⟩,⟨⟨(R u88 (R u72 Z1239 72) 88),(R Z7158 u71 71),(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,Z2335,Z3260,Z4714⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z5115 u14 14),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1331,(R Z7207 u104 104),Z1331,Z1331⟩,Z2427,Z3284⟩,⟨⟨Z455,(R Z6146 u71 71),Z455,Z455⟩,⟨Z1515,(R (R Z7475 u80 80) u116 116),Z1515,Z1515⟩,(R u36 Z2663 36),Z3574⟩,⟨⟨(R (R Z721 u70 70) u80 80),(R (R Z6885 u70 70) u71 71),(R (R Z721 u70 70) u80 80),(R (R Z721 u70 70) u80 80)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z7759 u116 116),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u88 Z2900 88),Z3868⟩,⟨⟨(R Z1011 u24 24),(R (R (R Z7061 u44 44) u71 71) u108 108),(R Z1011 u24 24),(R Z1011 u24 24)⟩,Z2135,(R u121 Z3149 121),Z4338⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5190 u14 14),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u91 Z1381 91),(R (R Z7276 u44 44) u108 108),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R Z2458 u44 44),Z3321⟩,⟨⟨Z509,Z6270,Z509,Z509⟩,⟨Z1543,(R (R Z7524 u44 44) u108 108),Z1543,Z1543⟩,Z2758,Z3619⟩,⟨⟨(R (R Z775 u71 71) u80 80),(R Z6918 u70 70),(R (R Z775 u71 71) u80 80),(R (R Z775 u71 71) u80 80)⟩,⟨(R u36 Z1819 36),(R (R (R Z7801 u44 44) u104 104) u108 108),(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R u121 Z2939 121),Z4074⟩,⟨⟨Z1095,(R Z7090 u71 71),Z1095,Z1095⟩,(R Z2195 u44 44),Z3188,Z4490⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5735,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u27 Z1400 27),(R Z7366 u116 116),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2552,Z3390⟩,⟨⟨Z560,Z6534,Z560,Z560⟩,⟨(R u27 Z1571 27),Z7554,(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2805,Z3724⟩,⟨⟨(R Z878 u85 85),(R Z6983 u70 70),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u101 Z1896 101),(R (R (R Z7829 u44 44) u108 108) u116 116),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2976 121),(R Z4162 u14 14)⟩,⟨⟨Z1148,(R (R (R Z7138 u44 44) u71 71) u108 108),Z1148,Z1148⟩,(R u101 Z2304 101),Z3211,Z4646⟩⟩,⟨⟨⟨Z317,Z5870,Z317,Z317⟩,⟨Z1476,(R Z7409 u80 80),Z1476,Z1476⟩,(R Z2591 u116 116),Z3491⟩,⟨⟨Z645,(R (R (R Z6637 u44 44) u108 108) u116 116),Z645,Z645⟩,⟨(R Z1627 u24 24),(R (R Z7716 u44 44) u108 108),(R Z1627 u24 24),(R Z1627 u24 24)⟩,Z2857,Z3825⟩,⟨⟨Z931,(R (R (R Z7020 u44 44) u70 70) u108 108),Z931,Z931⟩,⟨(R u37 Z1972 37),Z7852,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R Z3076 u44 44),Z4240⟩,⟨⟨(R u88 (R u72 Z1244 72) 88),(R Z7162 u71 71),(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,(R (R Z2354 u14 14) u38 38),Z3268,Z4730⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z5131 u14 14),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1351,(R (R Z7241 u44 44) u108 108),Z1351,Z1351⟩,Z2434,Z3294⟩,⟨⟨(R Z481 u14 14),(R Z6166 u71 71),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R Z1526 u14 14),(R Z7481 u80 80),(R Z1526 u14 14),(R Z1526 u14 14)⟩,(R u36 Z2667 36),Z3591⟩,⟨⟨Z728,(R (R Z6891 u70 70) u71 71),Z728,Z728⟩,⟨Z1755,(R (R (R Z7778 u44 44) u108 108) u116 116),Z1755,Z1755⟩,(R u57 Z2921 57),Z3879⟩,⟨⟨(R u68 Z1018 68),(R (R (R Z7074 u71 71) u80 80) u104 104),(R u68 Z1018 68),(R u68 Z1018 68)⟩,Z2152,Z3166,Z4362⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5320,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z1387 91),(R (R (R Z7300 u44 44) u80 80) u108 108),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R (R Z2485 u80 80) u104 104),Z3339⟩,⟨⟨(R u27 Z520 27),(R (R (R Z6321 u44 44) u80 80) u108 108),(R u27 Z520 27),(R u27 Z520 27)⟩,⟨Z1547,Z7534,Z1547,Z1547⟩,(R Z2774 u38 38),Z3661⟩,⟨⟨Z787,(R (R (R Z6938 u70 70) u80 80) u104 104),Z787,Z787⟩,⟨(R u37 Z1879 37),(R (R Z7814 u104 104) u116 116),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z2944 121),Z4106⟩,⟨⟨(R u21 Z1103 21),(R Z7118 u71 71),(R u21 Z1103 21),(R u21 Z1103 21)⟩,Z2214,Z3197,Z4510⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z5748,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u91 Z1421 91),(R (R Z7380 u44 44) u108 108),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2558,Z3433⟩,⟨⟨(R (R Z589 u4 4) u44 44),(R Z6554 u116 116),(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R u91 Z1585 91),Z7564,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2815,Z3749⟩,⟨⟨Z898,(R (R Z7001 u70 70) u104 104),Z898,Z898⟩,⟨(R u101 Z1902 101),(R Z7833 u116 116),(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u121 Z2980 121),(R Z4182 u14 14)⟩,⟨⟨(R u88 Z1181 88),(R (R Z7147 u71 71) u104 104),(R u88 Z1181 88),(R u88 Z1181 88)⟩,(R u101 Z2313 101),Z3240,Z4666⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u8 8),(R Z6038 u70 70),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R Z1495 u85 85),(R (R (R Z7446 u44 44) u80 80) u108 108),(R Z1495 u85 85),(R Z1495 u85 85)⟩,Z2632,Z3512⟩,⟨⟨Z656,(R (R Z6642 u44 44) u108 108),Z656,Z656⟩,⟨(R u88 Z1634 88),(R Z7733 u104 104),(R u88 Z1634 88),(R u88 Z1634 88)⟩,Z2862,Z3832⟩,⟨⟨Z935,(R Z7025 u70 70),Z935,Z935⟩,(R u101 Z1996 101),(R Z3101 u108 108),Z4254⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),(R (R Z7167 u71 71) u116 116),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2371,Z3272,(R Z5058 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5174 u14 14),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1357,(R Z7261 u116 116),Z1357,Z1357⟩,Z2439,Z3303⟩,⟨⟨Z495,Z6198,Z495,Z495⟩,⟨Z1532,(R Z7486 u80 80),Z1532,Z1532⟩,(R u37 (R u21 Z2720 21) 37),Z3602⟩,⟨⟨Z735,(R (R Z6895 u70 70) u71 71),Z735,Z735⟩,⟨Z1763,(R Z7783 u116 116),Z1763,Z1763⟩,(R u57 Z2929 57),Z3883⟩,⟨⟨(R u68 Z1029 68),(R (R (R Z7078 u71 71) u80 80) u116 116),(R u68 Z1029 68),(R u68 Z1029 68)⟩,Z2163,Z3174,Z4394⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z5404,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u91 Z1392 91),Z7317,(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u121 Z2519 121),Z3375⟩,⟨⟨(R u91 Z544 91),Z6366,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1551,(R Z7541 u104 104),Z1551,Z1551⟩,Z2790,Z3689⟩,⟨⟨(R (R Z801 u8 8) u14 14),(R (R (R Z6942 u70 70) u80 80) u116 116),(R (R Z801 u8 8) u14 14),(R (R Z801 u8 8) u14 14)⟩,⟨(R u37 Z1885 37),(R (R Z7821 u44 44) u108 108),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u57 Z2949 57),(R Z4126 u14 14)⟩,⟨⟨Z1113,(R (R Z7124 u71 71) u116 116),Z1113,Z1113⟩,Z2276,Z3201,Z4530⟩⟩,⟨⟨⟨(R u72 (R u68 Z179 68) 72),Z5752,(R u72 (R u68 Z179 68) 72),(R u72 (R u68 Z179 68) 72)⟩,⟨(R u91 Z1426 91),(R Z7392 u116 116),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2574,Z3443⟩,⟨⟨(R u68 Z605 68),(R Z6588 u116 116),(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u91 Z1592 91),(R (R Z7698 u44 44) u108 108),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2830,Z3757⟩,⟨⟨Z913,(R Z7008 u70 70),Z913,Z913⟩,⟨(R u101 Z1937 101),(R Z7837 u116 116),(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u57 (R u27 Z3012 27) 57),Z4198⟩,⟨⟨(R u88 (R u72 Z1233 72) 88),(R (R (R (R Z7154 u44 44) u71 71) u108 108) u116 116),(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,(R u101 Z2322 101),Z3252,Z4686⟩⟩,⟨⟨⟨(R u1 Z411 1),(R (R (R Z6074 u44 44) u70 70) u108 108),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1501,(R (R Z7463 u80 80) u104 104),Z1501,Z1501⟩,(R Z2645 u116 116),Z3521⟩,⟨⟨Z669,(R Z6659 u116 116),Z669,Z669⟩,⟨(R u88 Z1647 88),(R (R Z7744 u104 104) u116 116),(R u88 Z1647 88),(R u88 Z1647 88)⟩,Z2871,Z3854⟩,⟨⟨(R u27 Z947 27),(R (R Z7031 u70 70) u116 116),(R u27 Z947 27),(R u27 Z947 27)⟩,(R u57 Z2067 57),(R u57 Z3106 57),Z4290⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),(R Z7172 u71 71),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2380,Z3276,(R Z5084 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5091 u14 14),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1324,(R Z7199 u80 80),Z1324,Z1324⟩,Z2414,Z3281⟩,⟨⟨(R u65 Z441 65),(R (R (R Z6141 u44 44) u71 71) u108 108),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1509,(R (R (R Z7471 u44 44) u80 80) u108 108),Z1509,Z1509⟩,(R u36 Z2659 36),Z3568⟩,⟨⟨Z716,(R Z6689 u116 116),Z716,Z716⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z7751 u44 44) u108 108),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2887,Z3862⟩,⟨⟨Z985,(R Z7044 u71 71),Z985,Z985⟩,(R u121 Z2106 121),(R u121 Z3137 121),Z4322⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5187 u14 14),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z1378 91),(R (R Z7273 u44 44) u108 108),(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2450,Z3315⟩,⟨⟨Z504,Z6258,Z504,Z504⟩,⟨Z1538,Z7519,Z1538,Z1538⟩,(R u101 Z2740 101),Z3616⟩,⟨⟨(R (R Z771 u71 71) u80 80),(R (R Z6900 u70 70) u71 71),(R (R Z771 u71 71) u80 80),(R (R Z771 u71 71) u80 80)⟩,⟨(R Z1814 u100 100),(R (R (R Z7798 u44 44) u104 104) u108 108),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u121 Z2934 121),(R Z4050 u14 14)⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),(R (R Z7087 u71 71) u104 104),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,(R Z2169 u108 108),Z3181,Z4446⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5490,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u27 Z1397 27),(R Z7362 u104 104),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2541,Z3384⟩,⟨⟨(R u91 Z555 91),Z6498,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1559 27),(R (R Z7550 u44 44) u108 108),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2802,Z3716⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R (R Z6951 u70 70) u104 104),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u101 Z1892 101),(R (R Z7826 u44 44) u108 108),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u121 Z2973 121),(R Z4146 u14 14)⟩,⟨⟨(R u88 Z1136 88),(R Z7132 u71 71),(R u88 Z1136 88),(R u88 Z1136 88)⟩,(R u37 Z2291 37),Z3206,Z4598⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z5854,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1455 21),(R Z7405 u80 80),(R u21 Z1455 21),(R u21 Z1455 21)⟩,Z2587,Z3470⟩,⟨⟨(R (R Z640 u5 5) u14 14),(R (R (R Z6604 u44 44) u104 104) u108 108),(R (R Z640 u5 5) u14 14),(R (R Z640 u5 5) u14 14)⟩,⟨Z1609,(R (R Z7713 u44 44) u108 108),Z1609,Z1609⟩,Z2854,Z3816⟩,⟨⟨Z927,(R (R (R Z7017 u44 44) u70 70) u108 108),Z927,Z927⟩,⟨(R u37 Z1962 37),(R Z7844 u116 116),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 (R u91 Z3041 91) 121),Z4226⟩,⟨⟨(R u88 Z1240 88),(R (R Z7159 u71 71) u116 116),(R u88 Z1240 88),(R u88 Z1240 88)⟩,Z2341,Z3264,Z4718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5116 u14 14),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1344,(R (R Z7208 u44 44) u108 108),Z1344,Z1344⟩,Z2429,Z3291⟩,⟨⟨Z459,(R Z6150 u71 71),Z459,Z459⟩,⟨(R Z1521 u14 14),(R Z7476 u80 80),(R Z1521 u14 14),(R Z1521 u14 14)⟩,(R u36 Z2664 36),Z3575⟩,⟨⟨(R (R Z723 u70 70) u80 80),(R (R (R Z6886 u70 70) u71 71) u80 80),(R (R Z723 u70 70) u80 80),(R (R Z723 u70 70) u80 80)⟩,⟨Z1712,(R (R (R Z7769 u44 44) u104 104) u108 108),Z1712,Z1712⟩,(R u57 Z2914 57),Z3874⟩,⟨⟨(R (R Z1012 u4 4) u24 24),(R (R Z7068 u71 71) u80 80),(R (R Z1012 u4 4) u24 24),(R (R Z1012 u4 4) u24 24)⟩,(R Z2140 u44 44),(R u121 Z3150 121),Z4342⟩⟩,⟨⟨⟨Z35,Z5218,Z35,Z35⟩,⟨(R u91 Z1383 91),(R (R Z7277 u44 44) u108 108),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R Z2460 u44 44),Z3325⟩,⟨⟨Z510,Z6274,Z510,Z510⟩,⟨Z1544,(R Z7531 u104 104),Z1544,Z1544⟩,Z2764,Z3620⟩,⟨⟨(R Z776 u71 71),(R (R (R Z6925 u44 44) u70 70) u108 108),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u36 Z1821 36),(R (R (R Z7802 u44 44) u104 104) u108 108),(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R u121 Z2940 121),Z4078⟩,⟨⟨(R u21 Z1100 21),(R Z7092 u71 71),(R u21 Z1100 21),(R u21 Z1100 21)⟩,Z2196,Z3192,Z4498⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5736,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u27 Z1401 27),(R (R (R Z7370 u44 44) u104 104) u108 108),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2553,Z3415⟩,⟨⟨Z565,(R (R Z6542 u44 44) u108 108),Z565,Z565⟩,⟨(R u27 Z1572 27),Z7555,(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2806,Z3742⟩,⟨⟨Z883,(R (R (R Z6985 u44 44) u70 70) u108 108),Z883,Z883⟩,⟨(R u101 Z1897 101),(R (R Z7830 u44 44) u108 108),(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u121 Z2977 121),(R Z4166 u14 14)⟩,⟨⟨(R u21 Z1160 21),(R (R Z7141 u71 71) u116 116),(R u21 Z1160 21),(R u21 Z1160 21)⟩,(R u101 Z2307 101),Z3233,Z4650⟩⟩,⟨⟨⟨Z319,Z5871,Z319,Z319⟩,⟨Z1477,(R (R (R Z7437 u44 44) u80 80) u108 108),Z1477,Z1477⟩,Z2592,Z3495⟩,⟨⟨Z647,(R (R (R Z6638 u44 44) u108 108) u116 116),Z647,Z647⟩,⟨(R Z1628 u24 24),(R (R Z7717 u44 44) u108 108),(R Z1628 u24 24),(R Z1628 u24 24)⟩,Z2859,Z3828⟩,⟨⟨Z932,(R (R (R Z7021 u44 44) u70 70) u108 108),Z932,Z932⟩,(R u37 Z1973 37),(R Z3077 u44 44),Z4242⟩,⟨⟨(R u88 (R u72 Z1246 72) 88),(R (R Z7163 u71 71) u116 116),(R u88 (R u72 Z1246 72) 88),(R u88 (R u72 Z1246 72) 88)⟩,(R (R Z2355 u14 14) u38 38),Z3269,(R Z4914 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5141 u14 14),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1353,(R (R Z7250 u44 44) u108 108),Z1353,Z1353⟩,Z2435,Z3296⟩,⟨⟨(R Z484 u14 14),Z6178,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1527,(R (R Z7483 u80 80) u116 116),Z1527,Z1527⟩,(R u37 Z2703 37),Z3593⟩,⟨⟨Z729,(R (R Z6892 u70 70) u71 71),Z729,Z729⟩,⟨(R Z1760 u100 100),(R (R Z7779 u44 44) u108 108),(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u57 Z2924 57),Z3880⟩,⟨⟨(R u88 (R u68 Z1021 68) 88),(R (R (R (R Z7075 u44 44) u71 71) u80 80) u108 108),(R u88 (R u68 Z1021 68) 88),(R u88 (R u68 Z1021 68) 88)⟩,Z2160,Z3167,Z4366⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5323,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u91 Z1388 91),(R (R Z7303 u80 80) u116 116),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R (R (R Z2486 u80 80) u104 104) u108 108),Z3341⟩,⟨⟨(R u27 Z522 27),(R (R (R Z6322 u44 44) u80 80) u108 108),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1548,Z7536,Z1548,Z1548⟩,(R Z2776 u38 38),Z3663⟩,⟨⟨Z796,(R (R (R (R Z6939 u44 44) u70 70) u80 80) u108 108),Z796,Z796⟩,⟨(R u37 Z1880 37),(R (R Z7818 u44 44) u108 108),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 Z2945 121),Z4110⟩,⟨⟨(R u21 Z1104 21),(R Z7119 u71 71),(R u21 Z1104 21),(R u21 Z1104 21)⟩,(R Z2219 u108 108),Z3198,Z4518⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5749,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z1422 91),(R (R Z7381 u44 44) u108 108),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2560,Z3434⟩,⟨⟨(R (R Z590 u4 4) u44 44),(R (R Z6574 u44 44) u108 108),(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R u91 Z1586 91),Z7565,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2821,Z3750⟩,⟨⟨Z904,(R (R (R Z7002 u44 44) u70 70) u108 108),Z904,Z904⟩,⟨(R u101 Z1903 101),Z7834,(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u121 Z2981 121),(R Z4186 u14 14)⟩,⟨⟨(R u88 Z1183 88),(R (R (R Z7148 u71 71) u104 104) u116 116),(R u88 Z1183 88),(R u88 Z1183 88)⟩,(R u101 Z2316 101),Z3245,Z4670⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),(R Z6065 u70 70),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R Z1498 u85 85),(R (R Z7453 u80 80) u104 104),(R Z1498 u85 85),(R Z1498 u85 85)⟩,Z2639,Z3515⟩,⟨⟨Z665,(R (R Z6645 u44 44) u108 108),Z665,Z665⟩,⟨(R u88 Z1641 88),(R (R Z7734 u44 44) u108 108),(R u88 Z1641 88),(R u88 Z1641 88)⟩,Z2865,Z3835⟩,⟨⟨Z936,(R (R Z7027 u70 70) u116 116),Z936,Z936⟩,(R u101 Z1998 101),(R (R Z3102 u108 108) u116 116),Z4258⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),(R (R Z7168 u71 71) u116 116),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2374,Z3273,(R Z5066 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5175 u14 14),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1358,(R (R (R Z7265 u44 44) u104 104) u108 108),Z1358,Z1358⟩,Z2443,Z3306⟩,⟨⟨Z497,(R (R Z6206 u44 44) u108 108),Z497,Z497⟩,⟨Z1533,Z7512,Z1533,Z1533⟩,(R u101 Z2729 101),Z3603⟩,⟨⟨Z738,(R (R Z6896 u70 70) u71 71),Z738,Z738⟩,⟨Z1765,(R Z7787 u116 116),Z1765,Z1765⟩,(R u121 Z2930 121),Z3885⟩,⟨⟨(R u88 (R u68 Z1032 68) 88),(R (R Z7079 u71 71) u80 80),(R u88 (R u68 Z1032 68) 88),(R u88 (R u68 Z1032 68) 88)⟩,(R Z2164 u108 108),Z3175,Z4398⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z5405,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u91 Z1393 91),Z7343,(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u121 Z2523 121),Z3376⟩,⟨⟨(R u91 Z546 91),(R (R Z6374 u44 44) u108 108),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1552,(R (R Z7546 u44 44) u108 108),Z1552,Z1552⟩,Z2791,Z3690⟩,⟨⟨(R (R Z803 u8 8) u14 14),(R (R Z6943 u70 70) u80 80),(R (R Z803 u8 8) u14 14),(R (R Z803 u8 8) u14 14)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z7822 u44 44) u108 108),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u57 Z2950 57),(R Z4130 u14 14)⟩,⟨⟨Z1114,(R Z7127 u71 71),Z1114,Z1114⟩,(R u37 Z2278 37),Z3202,Z4538⟩⟩,⟨⟨⟨(R u72 (R u68 Z184 68) 72),Z5847,(R u72 (R u68 Z184 68) 72),(R u72 (R u68 Z184 68) 72)⟩,⟨(R u91 Z1427 91),(R Z7393 u116 116),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2577,Z3445⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z6590,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u91 Z1596 91),Z7699,(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2837,Z3760⟩,⟨⟨Z918,(R (R (R (R Z7009 u44 44) u70 70) u104 104) u108 108),Z918,Z918⟩,⟨(R u101 Z1939 101),(R Z7838 u116 116),(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u57 (R u27 Z3015 27) 57),Z4202⟩,⟨⟨(R u88 (R u72 Z1235 72) 88),(R (R (R Z7155 u44 44) u71 71) u108 108),(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,Z2325,Z3257,Z4690⟩⟩,⟨⟨⟨(R u1 Z417 1),(R (R (R Z6075 u44 44) u70 70) u108 108),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1502,(R (R (R Z7464 u80 80) u104 104) u116 116),Z1502,Z1502⟩,Z2649,Z3524⟩,⟨⟨Z670,Z6670,Z670,Z670⟩,⟨(R u88 Z1650 88),(R Z7747 u104 104),(R u88 Z1650 88),(R u88 Z1650 88)⟩,Z2873,Z3858⟩,⟨⟨(R u91 Z971 91),(R (R Z7032 u70 70) u116 116),(R u91 Z971 91),(R u91 Z971 91)⟩,(R u121 Z2093 121),(R u57 Z3112 57),Z4302⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),Z7178,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2382,Z3277,(R Z5085 u14 14)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19921 ok19921)
