import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s38664 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408183) (lf 130851414065166) (lf 57349)) (node (lf 6912532515) (lf 1026916381881040942) (lf 6912532515) (lf 6912532515)) (node (lf 936859236700815496) (lf 864776896805077020) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 139104396091621) (lf 1117024664285020260) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7379454317793297612932) (lf 3211625) (lf 8191246162823429537812) (lf 7379454317793297612932)) (node (lf 11363716797751741530132) (lf 1116998270033264704) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1080978823360118984) (lf 1035914782559698974) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 1859795) (lf 1112496872717058108) (lf 1859795) (lf 1859795))) (node (node (lf 10268893319) (lf 1026904287253135384) (lf 130855843250256) (lf 10268893319)) (node (lf 1548349) (lf 136352529055840) (lf 1548349) (lf 1548349)) (node (lf 136353804877976) (lf 1080981569856520236) (lf 136353804877976) (lf 136353804877976)) (node (lf 114852675792889672658288700) (lf 7305757404690416893960) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14832345229) (lf 1135014319085289502) (lf 9445723872015111913552) (lf 14832345229)) (node (lf 17114325179) (lf 7896044216647034552344) (lf 17114325179) (lf 17114325179)) (node (lf 1585337444088905808) (lf 1080989267377553466) (lf 1585337444088905808) (lf 1585337444088905808)) (node (lf 141304224686273) (lf 17181016192) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 1335435) (lf 3547567) (lf 9445615749340171108366) (lf 1335435)) (node (lf 3288670217) (lf 954870335466537012) (lf 3288670217) (lf 3288670217)) (node (lf 1925315) (lf 1035913683048071196) (lf 1925315) (lf 1925315)) (node (lf 1957999) (lf 1146931) (lf 1957999) (lf 1957999))) (node (node (lf 9597722761) (lf 3391859) (lf 114359544709146) (lf 9597722761)) (node (lf 1564857) (lf 126457260564582) (lf 1564857) (lf 1564857)) (node (lf 12544308438262509879364) (lf 1026930677478359080) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16712114405) (lf 666609719791747080) (lf 16712114405) (lf 16712114405))) (node (node (lf 10268893333) (lf 774704907143184412) (lf 936857579513495600) (lf 10268893333)) (node (lf 68723839311901) (lf 131956831969382) (lf 68723839311901) (lf 68723839311901)) (node (lf 14698569883) (lf 864786792409727022) (lf 14698569883) (lf 14698569883)) (node (lf 139104664527069) (lf 8781641045777941495816) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14966579355) (lf 92368305651752) (lf 14966579355) (lf 14966579355)) (node (lf 17248559295) (lf 9298275989428408090648) (lf 17248559295) (lf 17248559295)) (node (lf 134706081079493) (lf 1116998268757999680) (lf 134706081079493) (lf 134706081079493)) (node (lf 3547567) (lf 990899679557025860) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221601413) (lf 3342667) (lf 9445732842930482954254) (lf 13221601413)) (node (lf 61026184060943) (lf 878307492936286266) (lf 61026184060943) (lf 61026184060943)) (node (lf 1695823) (lf 9372080982320913285148) (lf 1695823) (lf 1695823)) (node (lf 140203773452463) (lf 129754385711212) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14161207443) (lf 3416479) (lf 13153894448) (lf 14161207443)) (node (lf 3825639465) (lf 1035944471856726100) (lf 3825639465) (lf 3825639465)) (node (lf 134705007206597) (lf 1144046258022760488) (lf 134705007206597) (lf 134705007206597)) (node (lf 2023655) (lf 8117206978352254140424) (lf 2023655) (lf 2023655))) (node (node (lf 102815008792731) (lf 85771235885084) (lf 9445615774628938547260) (lf 102815008792731)) (node (lf 106115557138589) (lf 1144052853146370172) (lf 106115557138589) (lf 106115557138589)) (node (lf 1135028616763703452) (lf 9297996781644673400884) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 141304358985951) (lf 693635715870965780) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 1581213) (lf 878300894926897196) (lf 1581213) (lf 1581213)) (node (lf 125908377215173) (lf 9150341751067296202780) (lf 125908377215173) (lf 125908377215173)) (node (lf 1108016365720846502) (lf 125357748158560) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3375385) (lf 999920072951316572) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11208351879) (lf 3195229) (lf 130851816718356) (lf 11208351879)) (node (lf 1369129474381430828) (lf 1144016569262653498) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 16040714439) (lf 9297969747952281223198) (lf 16040714439) (lf 16040714439)) (node (lf 140753663525072) (lf 12617932860) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 117108525703317) (lf 878294296514854936) (lf 108864805060676) (lf 117108525703317)) (node (lf 12416524441) (lf 131955758227542) (lf 12416524441) (lf 12416524441)) (node (lf 122609976631495) (lf 1080966176693501996) (lf 122609976631495) (lf 122609976631495)) (node (lf 16980599003) (lf 7674539163777948139528) (lf 16980599003) (lf 16980599003))) (node (node (lf 10478164998020038606868) (lf 783713205909569566) (lf 8707863109667572662340) (lf 10478164998020038606868)) (node (lf 4362592315) (lf 900806797093486616) (lf 4362592315) (lf 4362592315)) (node (lf 105785658228184424395685918) (lf 9298194940028278063156) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 70927023808577) (lf 891797398010511386) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 15369412777) (lf 1116999921515298860) (lf 15369412777) (lf 15369412777)) (node (lf 127007083520135) (lf 1080959578549895196) (lf 127007083520135) (lf 127007083520135)) (node (lf 8255299691) (lf 1144052857240010876) (lf 8255299691) (lf 8255299691)) (node (lf 3522851) (lf 8191020979543525720078) (lf 3522851) (lf 3522851))))) (node (node (node (node (lf 548871) (lf 3522871) (lf 990869989521489934) (lf 548871)) (node (lf 11342766243) (lf 1116988374428614702) (lf 11342766243) (lf 11342766243)) (node (lf 876635) (lf 109961632546844) (lf 876635) (lf 876635)) (node (lf 139104396091565) (lf 1135043461646352504) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1171595) (lf 3195245) (lf 8781587009179482718228) (lf 1171595)) (node (lf 16443187381) (lf 1144019867797536832) (lf 16443187381) (lf 16443187381)) (node (lf 14295916691) (lf 1144001175227203614) (lf 14295916691) (lf 14295916691)) (node (lf 8389599349) (lf 990899682174271556) (lf 8389599349) (lf 8389599349))) (node (node (lf 10671546503) (lf 131951597019160) (lf 130856648556636) (lf 10671546503)) (node (lf 68723839311931) (lf 138551552344160) (lf 68723839311931) (lf 68723839311931)) (node (lf 1794139) (lf 131952938844204) (lf 1794139) (lf 1794139)) (node (lf 141304224768237) (lf 8707745983091911983112) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 121508719730837) (lf 878296496611885096) (lf 8707863122861712195676) (lf 121508719730837)) (node (lf 9371810785588751483038) (lf 900825488791437336) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15772475619) (lf 9298276008120105762874) (lf 15772475619) (lf 15772475619)) (node (lf 1157564759124410560) (lf 114358605185072) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 1597603) (lf 3260741) (lf 8707754993589701623822) (lf 1597603)) (node (lf 101166412513416) (lf 1026919680415924276) (lf 101166412513416) (lf 101166412513416)) (node (lf 8634058124478226382986) (lf 1144000075715575836) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 13503516619794991923246) (lf 16577036336) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1712271) (lf 3309941) (lf 140747824168986) (lf 1712271)) (node (lf 1564851) (lf 136352864755832) (lf 1564851) (lf 1564851)) (node (lf 14832804051) (lf 1135017068535447592) (lf 14832804051) (lf 14832804051)) (node (lf 16980549845) (lf 846753704886894600) (lf 16980549845) (lf 16980549845))) (node (node (lf 10268876937) (lf 783712101566103580) (lf 990906273405468720) (lf 10268876937)) (node (lf 68723570745373) (lf 1135033563021803622) (lf 68723570745373) (lf 68723570745373)) (node (lf 68725987057749) (lf 1144024268192858158) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445872513900345131228) (lf 9445795890026731372552) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14966579343) (lf 1035920282600914984) (lf 14966579343) (lf 14966579343)) (node (lf 1153027620231151800) (lf 7895918118056491204636) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1099008066820260036) (lf 1080990367291850816) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3227913) (lf 1153029266142658628) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1105927) (lf 3260753) (lf 7674539170375017906196) (lf 1105927)) (node (lf 131404458745999) (lf 963872584167505978) (lf 131404458745999) (lf 131404458745999)) (node (lf 5436465167) (lf 774706003769131038) (lf 5436465167) (lf 5436465167)) (node (lf 8855513644349823500462) (lf 1062927584633184270) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 29139004497941) (lf 3383707) (lf 14898937904) (lf 29139004497941)) (node (lf 4362543129) (lf 1117009265149542484) (lf 4362543129) (lf 4362543129)) (node (lf 1761367) (lf 1080959579623637036) (lf 1761367) (lf 1761367)) (node (lf 17249018101) (lf 81372987424776) (lf 17249018101) (lf 17249018101))) (node (node (lf 120409073868947) (lf 1035913685531148316) (lf 8191246189211708604484) (lf 120409073868947)) (node (lf 139101174472861) (lf 6346382606463792283672) (lf 139101174472861) (lf 139101174472861)) (node (lf 1826911) (lf 954873084245606452) (lf 1826911) (lf 1826911)) (node (lf 140204578824383) (lf 882786900220870676) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1368227) (lf 878307491996762156) (lf 1368227) (lf 1368227)) (node (lf 7822338331541218279556) (lf 6862963500321660567580) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8121016421) (lf 139651399532640) (lf 8121016421) (lf 8121016421)) (node (lf 3522841) (lf 1062971567246245982) (lf 3522841) (lf 3522841)))) (node (node (node (lf 7305658333200028598407) (lf 3342685) (lf 999880487445331988) (lf 7305658333200028598407)) (node (lf 434227) (lf 954868683447631936) (lf 434227) (lf 434227)) (node (lf 16040714383) (lf 9150422816960100646942) (lf 16040714383) (lf 16040714383)) (node (lf 1007699) (lf 16577511494) (lf 1007699) (lf 1007699))) (node (node (lf 6641530511650192507012) (lf 837753102903230488) (lf 129755526299716) (lf 6641530511650192507012)) (node (lf 1531963) (lf 1135024766928781398) (lf 1531963) (lf 1531963)) (node (lf 14430150857) (lf 864785692898099244) (lf 14430150857) (lf 14430150857)) (node (lf 17114816699) (lf 108860778528776) (lf 17114816699) (lf 17114816699))) (node (node (lf 10537361549) (lf 878307491057238046) (lf 8191291226307494019142) (lf 10537361549)) (node (lf 4228341807) (lf 9297870665461944008728) (lf 4228341807) (lf 4228341807)) (node (lf 1144036915530088654) (lf 9298276004821570879540) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 70926889394241) (lf 1062934183850901530) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 15369347205) (lf 810743599766863918) (lf 15369347205) (lf 15369347205)) (node (lf 7896134315035445444742) (lf 900818891990007836) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040943843) (lf 1135039061720793172) (lf 16040943843) (lf 16040943843)) (node (lf 3440943) (lf 6936669404126758780942) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1204357) (lf 3506491) (lf 7305757407988951777294) (lf 1204357)) (node (lf 15503515811) (lf 1144021519413788718) (lf 15503515811) (lf 15503515811)) (node (lf 1794253) (lf 1135017067730141212) (lf 1794253) (lf 1794253)) (node (lf 130307497500845) (lf 666607519627640840) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7527046286980775231620) (lf 3342701) (lf 8781641052375011262484) (lf 7527046286980775231620)) (node (lf 16443154581) (lf 117661167083606) (lf 16443154581) (lf 16443154581)) (node (lf 8043744303020015894674) (lf 1080959579355201576) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389566565) (lf 1071964475467087940) (lf 8389566565) (lf 8389566565))) (node (node (lf 1253401) (lf 1134990678310223896) (lf 130857722298476) (lf 1253401)) (node (lf 33539064438813) (lf 131956697292900) (lf 33539064438813) (lf 33539064438813)) (node (lf 6376087579) (lf 1117024660526923820) (lf 6376087579) (lf 6376087579)) (node (lf 139105067180221) (lf 8191246156226359771144) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 17044242358287) (lf 837761898996252712) (lf 17044242358287) (lf 17044242358287)) (node (lf 70922862534705) (lf 131954818351128) (lf 70922862534705) (lf 70922862534705)) (node (lf 6778806341) (lf 1117002671636545600) (lf 6778806341) (lf 6778806341)) (node (lf 3162371) (lf 130851279847472) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630585349) (lf 3211591) (lf 8191291195521168441358) (lf 4630585349)) (node (lf 12684992653) (lf 131954483036212) (lf 12684992653) (lf 12684992653)) (node (lf 14027432077) (lf 1080990364875931676) (lf 14027432077) (lf 14027432077)) (node (lf 140203907735783) (lf 135802974732358) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1712265) (lf 3424633) (lf 999883785980215322) (lf 1712265)) (node (lf 1564823) (lf 139651399639166) (lf 1564823) (lf 1564823)) (node (lf 121510330785941) (lf 963862685677174824) (lf 121510330785941) (lf 121510330785941)) (node (lf 16443416757) (lf 990868892963012616) (lf 16443416757) (lf 16443416757))) (node (node (lf 10268876937) (lf 837755301926486044) (lf 999920069864292400) (lf 10268876937)) (node (lf 139101174472891) (lf 138554572365948) (lf 139101174472891) (lf 139101174472891)) (node (lf 12839492374438441861204) (lf 1144009971320225838) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9335178535360133824700) (lf 882783601685987342) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10671595673) (lf 1116985075893731368) (lf 10671595673) (lf 10671595673)) (node (lf 1630403) (lf 6346436651858344083484) (lf 1630403) (lf 1630403)) (node (lf 7449927751) (lf 9298276011418640646208) (lf 7449927751) (lf 7449927751)) (node (lf 3211535) (lf 1062958373106712646) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1543626759) (lf 3391829) (lf 9932505108) (lf 1543626759)) (node (lf 130854635823246) (lf 1026922978950807610) (lf 130854635823246) (lf 130854635823246)) (node (lf 7449862223) (lf 7895990176750040891422) (lf 7449862223) (lf 7449862223)) (node (lf 141303419363565) (lf 12013699092) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 46732801187861) (lf 3277185) (lf 107764756545596) (lf 46732801187861)) (node (lf 8120639513) (lf 1144030862913814612) (lf 8120639513) (lf 8120639513)) (node (lf 12618104419007622332438) (lf 7822230229749414133804) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2056315) (lf 7674512142180183867400) (lf 2056315) (lf 2056315))) (node (node (lf 8043618171440365453450) (lf 1116978478823964700) (lf 8117504248913009967172) (lf 8043618171440365453450)) (node (lf 139100905906333) (lf 7895909108658213191704) (lf 139100905906333) (lf 139100905906333)) (node (lf 53332690001951) (lf 1144024268595511348) (lf 53332690001951) (lf 53332690001951)) (node (lf 9445881521099733975230) (lf 999880490532716564) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 15369314467) (lf 107213927219244) (lf 15369314467) (lf 15369314467)) (node (lf 1630279) (lf 774704904257503260) (lf 1630279) (lf 1630279)) (node (lf 197920146899044) (lf 1144039663100477540) (lf 197920146899044) (lf 197920146899044)) (node (lf 3375389) (lf 1153051256375214188) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1188972293469052934) (lf 3318163) (lf 7305793440084505690132) (lf 1188972293469052934)) (node (lf 1482931) (lf 105562445185088) (lf 1482931) (lf 1482931)) (node (lf 184724396580942) (lf 1080969474288910366) (lf 184724396580942) (lf 184724396580942)) (node (lf 2007251) (lf 14764925020) (lf 2007251) (lf 2007251))) (node (node (lf 7822230220957683957892) (lf 109961364463640) (lf 120959567364166) (lf 7822230220957683957892)) (node (lf 138001528627387) (lf 125357412614240) (lf 138001528627387) (lf 138001528627387)) (node (lf 14430052505) (lf 9371810775139363586092) (lf 14430052505) (lf 14430052505)) (node (lf 2072701) (lf 129751499767816) (lf 2072701) (lf 2072701))) (node (node (lf 103914386186389) (lf 963877533244899358) (lf 8191345269503022563398) (lf 103914386186389)) (node (lf 8523341871) (lf 900815593186639896) (lf 8523341871) (lf 8523341871)) (node (lf 1144036915261587614) (lf 1026930678686318650) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 141304359002361) (lf 12617613372) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1026915284316078212) (lf 878307492130979886) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 114912455614661) (lf 9150395794262824747036) (lf 114912455614661) (lf 114912455614661)) (node (lf 68726792429613) (lf 131956696973408) (lf 68726792429613) (lf 68726792429613)) (node (lf 3309873) (lf 9529851918) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1204359) (lf 3408193) (lf 7305793436785970806798) (lf 1204359)) (node (lf 1384489) (lf 878307492533633076) (lf 1384489) (lf 1384489)) (node (lf 1794255) (lf 8486466129995403804700) (lf 1794255) (lf 1794255)) (node (lf 8855504637150434525356) (lf 1112503466297262088) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 9961593105864873598986) (lf 3309935) (lf 10335158298) (lf 9961593105864873598986)) (node (lf 417815) (lf 13423370336) (lf 417815) (lf 417815)) (node (lf 64327672045637) (lf 1080969474959999016) (lf 64327672045637) (lf 64327672045637)) (node (lf 7852564533) (lf 1153057307581481030) (lf 7852564533) (lf 7852564533))) (node (node (lf 1261038683667218452) (lf 711654512359882780) (lf 990899676335603760) (lf 1261038683667218452)) (node (lf 35738221977629) (lf 1135032459752079460) (lf 35738221977629) (lf 35738221977629)) (node (lf 14832853147) (lf 9372062976718496792620) (lf 14832853147) (lf 14832853147)) (node (lf 141304224719037) (lf 8781587002582412951560) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10551960982613777367054) (lf 109964250382376) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 11806492703664705601584) (lf 963853889584152600) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 13134604257418382426180) (lf 1080980471687053376) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3326211) (lf 999902480765272124) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1122437) (lf 3162443) (lf 8781641049076476379150) (lf 1122437)) (node (lf 129754989961356) (lf 1135014320561684532) (lf 129754989961356) (lf 129754989961356)) (node (lf 15906611405) (lf 1135039057962696732) (lf 15906611405) (lf 15906611405)) (node (lf 132507191861423) (lf 120955675050035) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 10134659219) (lf 3187075) (lf 9445615755937240875034) (lf 10134659219)) (node (lf 2023575) (lf 116557561462868) (lf 2023575) (lf 2023575)) (node (lf 14832803989) (lf 1080989266169593896) (lf 14832803989) (lf 14832803989)) (node (lf 974951) (lf 1152998479548645384) (lf 974951) (lf 974951))) (node (node (lf 32437673631771) (lf 109964250284060) (lf 1071986461069115440) (lf 32437673631771)) (node (lf 103916399599773) (lf 1135043454868357240) (lf 103916399599773) (lf 103916399599773)) (node (lf 139103053766869) (lf 7896044232040197341236) (lf 139103053766869) (lf 139103053766869)) (node (lf 115457138711704186634747998) (lf 999877191997833230) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 12953313433) (lf 1144006673658003496) (lf 12953313433) (lf 12953313433)) (node (lf 1459221260487139394) (lf 756690505747988508) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 131407143526599) (lf 131955624050772) (lf 131407143526599) (lf 131407143526599)) (node (lf 3326223) (lf 999913475881549904) (lf 3326223) (lf 3326223)))) (node (node (node (lf 10134560903) (lf 3424599) (lf 114359142055956) (lf 10134560903)) (node (lf 35737416622125) (lf 1116994971498381370) (lf 35737416622125) (lf 35737416622125)) (node (lf 14966989007) (lf 7822230222052832739358) (lf 14966989007) (lf 14966989007)) (node (lf 140753663541484) (lf 135800021188634) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 99516339626131) (lf 878287699444989976) (lf 122058407919676) (lf 99516339626131)) (node (lf 16711622837) (lf 1026938372113596502) (lf 16711622837) (lf 16711622837)) (node (lf 14430134423) (lf 9371756731943835041836) (lf 14430134423) (lf 14430134423)) (node (lf 8523833403) (lf 8781316786604770230280) (lf 8523833403) (lf 8523833403))) (node (node (lf 51129237069845) (lf 1144000076588236828) (lf 8191345268403510935620) (lf 51129237069845)) (node (lf 9298023808194401632412) (lf 6198817661073102192664) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 69825364418591) (lf 9298122882434240004148) (lf 69825364418591) (lf 69825364418591)) (node (lf 70927023841401) (lf 10335911962) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 12148121769) (lf 1035935128222482476) (lf 12148121769) (lf 12148121769)) (node (lf 98531217821735768159698950) (lf 6641611578635998052380) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925227) (lf 136355549610104) (lf 1925227) (lf 1925227)) (node (lf 3408159) (lf 6936642382528994508814) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13490004101) (lf 3490145) (lf 8707745989688981749780) (lf 13490004101)) (node (lf 1482805) (lf 1035933476740448320) (lf 1482805) (lf 1482805)) (node (lf 14027448521) (lf 954849988864278558) (lf 14027448521) (lf 14027448521)) (node (lf 2023603) (lf 15972810803) (lf 2023603) (lf 2023603))) (node (node (lf 5838675991) (lf 963853892469833752) (lf 140750776959046) (lf 5838675991)) (node (lf 1126004373065261234) (lf 16107266144) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 16711852185) (lf 954857685445673004) (lf 16711852185) (lf 16711852185)) (node (lf 68727329366109) (lf 891787497708060680) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10537312397) (lf 1035935127282958366) (lf 8781650087062056714310) (lf 10537312397)) (node (lf 12953575583) (lf 9150395792063801491480) (lf 12953575583) (lf 12953575583)) (node (lf 70925010329681) (lf 963872581281824826) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304358969537) (lf 14765097052) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 1368103) (lf 954870335063883822) (lf 1368103) (lf 1368103)) (node (lf 13490512009) (lf 837755299040804892) (lf 13490512009) (lf 13490512009)) (node (lf 1639378441399468076) (lf 1135043453861691488) (lf 1639378441399468076) (lf 1639378441399468076)) (node (lf 3424565) (lf 114358739402766) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 155653) (lf 3424567) (lf 140747018862606) (lf 155653)) (node (lf 3154436103) (lf 1035935128356700206) (lf 3154436103) (lf 3154436103)) (node (lf 745551) (lf 1080969474154692636) (lf 745551) (lf 745551)) (node (lf 132507057823949) (lf 1135039062794535012) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 122891) (lf 3228009) (lf 8781541973183208931348) (lf 122891)) (node (lf 12685090997) (lf 1116999922857476160) (lf 12685090997) (lf 12685090997)) (node (lf 5839167571) (lf 131951999320094) (lf 5839167571) (lf 5839167571)) (node (lf 1859763) (lf 891820483057057843) (lf 1859763) (lf 1859763))) (node (node (lf 14429659287) (lf 1026927927625547800) (lf 140751448047696) (lf 14429659287)) (node (lf 35738222026805) (lf 138546787385355) (lf 35738222026805) (lf 35738222026805)) (node (lf 1117010369560772760) (lf 9371909854331165917228) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 114852675792889672121417788) (lf 8117414143935113560072) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14832607389) (lf 1144001176099864606) (lf 8781650092559614853200) (lf 14832607389)) (node (lf 12819226783) (lf 837753100017549336) (lf 12819226783) (lf 12819226783)) (node (lf 6913040483) (lf 9150620990736868098106) (lf 6913040483) (lf 6913040483)) (node (lf 141303956250817) (lf 103363488743472) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 1597579) (lf 3178821) (lf 7674737325460087685134) (lf 1597579)) (node (lf 3825541129) (lf 963869285632622644) (lf 3825541129) (lf 3825541129)) (node (lf 1925339) (lf 131951865102364) (lf 1925339) (lf 1925339)) (node (lf 61030076833839) (lf 1466508) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1171597) (lf 3424627) (lf 120956614574106) (lf 1171597)) (node (lf 1515687) (lf 16107765899) (lf 1515687) (lf 1515687)) (node (lf 12544308438262509879316) (lf 1035937876733116456) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16712114389) (lf 693631317556019208) (lf 16712114389) (lf 16712114389))) (node (node (lf 84122774184073) (lf 878296495806578716) (lf 990900775847247920) (lf 84122774184073)) (node (lf 33538661785629) (lf 1117019160754192486) (lf 33538661785629) (lf 33538661785629)) (node (lf 16846119067) (lf 109962840506414) (lf 16846119067) (lf 16846119067)) (node (lf 139104664527037) (lf 9445723832432693313544) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10671546511) (lf 107213658783784) (lf 10671546511) (lf 10671546511)) (node (lf 12953559225) (lf 6420178592157042720796) (lf 12953559225) (lf 12953559225)) (node (lf 16443613413) (lf 1135012667535917120) (lf 16443613413) (lf 16443613413)) (node (lf 3383707) (lf 999906878811783236) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1220741) (lf 3178833) (lf 9445795893325266255886) (lf 1220741)) (node (lf 11142328850567662002214) (lf 109963646165050) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 5436465223) (lf 6641602572536254922782) (lf 5436465223) (lf 5436465223)) (node (lf 140203773255855) (lf 135805524869228) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 14161240211) (lf 3441021) (lf 13288128560) (lf 14161240211)) (node (lf 3825639449) (lf 1035944475614822484) (lf 3825639449) (lf 3825639449)) (node (lf 121510330671253) (lf 9298275998224501112872) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023639) (lf 8190993954647226564616) (lf 2023639) (lf 2023639))) (node (node (lf 102814874558611) (lf 107212853477404) (lf 8117459208518689669180) (lf 102814874558611)) (node (lf 139101174472885) (lf 1144052856904466556) (lf 139101174472885) (lf 139101174472885)) (node (lf 1135028616763637916) (lf 864790090944610356) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 141304358887647) (lf 9933258772) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1581209) (lf 837764098019508268) (lf 1581209) (lf 1581209)) (node (lf 125908377247941) (lf 9297915703657241051164) (lf 125908377247941) (lf 125908377247941)) (node (lf 1108012517094375590) (lf 16107765856) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3408153) (lf 1062970467734618204) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13355835527) (lf 3244381) (lf 140747421515796) (lf 13355835527)) (node (lf 1369129474381430824) (lf 1144021520219095098) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 13893165199) (lf 900822190659158046) (lf 13893165199) (lf 13893165199)) (node (lf 1007733) (lf 13153894451) (lf 1007733) (lf 1007733))) (node (node (lf 99516071190661) (lf 783709907374686232) (lf 114362363281476) (lf 99516071190661)) (node (lf 16711622825) (lf 1117010364661170262) (lf 16711622825) (lf 16711622825)) (node (lf 122609976631447) (lf 9297996777246626889772) (lf 122609976631447) (lf 122609976631447)) (node (lf 16980598971) (lf 9127198728) (lf 16980598971) (lf 16980598971))) (node (node (lf 1279072875734867994) (lf 878297595452440606) (lf 8781650085962545086532) (lf 1279072875734867994)) (node (lf 4362592303) (lf 7822131139562495524888) (lf 4362592303) (lf 4362592303)) (node (lf 140202699612375) (lf 1117024661063794740) (lf 140202699612375) (lf 140202699612375)) (node (lf 70927023611969) (lf 936833394284298266) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 15369314437) (lf 1135001673426501676) (lf 15369314437) (lf 15369314437)) (node (lf 127008023109831) (lf 9297942725255005323292) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040960235) (lf 131955623198804) (lf 16040960235) (lf 16040960235)) (node (lf 3375405) (lf 8707529813608332689422) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359035) (lf 999877188910448654) (lf 77978150488493595035746308)) (node (lf 11745435815) (lf 1116999921649516590) (lf 11745435815) (lf 11745435815)) (node (lf 12175328519692063621130) (lf 1026930676673052700) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 132507057627309) (lf 1144050660901109880) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1269899) (lf 3244397) (lf 9445669795834234535956) (lf 1269899)) (node (lf 12685058197) (lf 1144021520621748288) (lf 12685058197) (lf 12685058197)) (node (lf 14698602707) (lf 774711501327269928) (lf 14698602707) (lf 14698602707)) (node (lf 8121131109) (lf 1112511166905303108) (lf 8121131109) (lf 8121131109))) (node (node (lf 14429708439) (lf 131954482806808) (lf 140752253354076) (lf 14429708439)) (node (lf 33539064504365) (lf 139647305891936) (lf 33539064504365) (lf 33539064504365)) (node (lf 6376104027) (lf 1116987273641721900) (lf 6376104027) (lf 6376104027)) (node (lf 141304224768221) (lf 8781532959386884407304) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 121508719730829) (lf 783718703467708456) (lf 8781650099156684619868) (lf 121508719730829)) (node (lf 1581121) (lf 864774697781821464) (lf 1581121) (lf 1581121)) (node (lf 15504007331) (lf 954873085050912832) (lf 15504007331) (lf 15504007331)) (node (lf 1157564759124345024) (lf 120955675050032) (lf 1157564759124345024) (lf 1157564759124345024)))) (node (node (node (lf 7158066364012550996100) (lf 3293509) (lf 8781541969884674048014) (lf 7158066364012550996100)) (node (lf 1417261) (lf 1035926879670681652) (lf 1417261) (lf 1417261)) (node (lf 14027432133) (lf 8486529180390187106332) (lf 14027432133) (lf 14027432133)) (node (lf 13503584176538449985582) (lf 135802303643708) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1155209) (lf 3252619) (lf 882790193923751962) (lf 1155209)) (node (lf 1466535) (lf 136352865214584) (lf 1466535) (lf 1466535)) (node (lf 14295916741) (lf 1144024267790204968) (lf 14295916741) (lf 14295916741)) (node (lf 16980549813) (lf 882782501905924104) (lf 16980549813) (lf 16980549813))) (node (node (lf 12416393365) (lf 878297595318222876) (lf 999913472794427440) (lf 12416393365)) (node (lf 95509714830349899516968988) (lf 1144040762276560998) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 53332555767837) (lf 131953073061934) (lf 53332555767837) (lf 53332555767837)) (node (lf 9445872513900345131196) (lf 666610819571810318) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14966841503) (lf 1035935127954047016) (lf 14966841503) (lf 14966841503)) (node (lf 565315) (lf 711654509474201628) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 1117024661869101120) (lf 1892455) (lf 1892455)) (node (lf 3293449) (lf 936857583540109382) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1006706695) (lf 3293521) (lf 8117261028144852451348) (lf 1006706695)) (node (lf 104465350049934) (lf 963877535123947578) (lf 104465350049934) (lf 104465350049934)) (node (lf 6375989319) (lf 9297933719155262193694) (lf 6375989319) (lf 6375989319)) (node (lf 9372026984762365821102) (lf 1062927585371848718) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 46731190542357) (lf 3408255) (lf 15838576688) (lf 46731190542357)) (node (lf 8120705081) (lf 1117009268907638868) (lf 8120705081) (lf 8120705081)) (node (lf 52232641470535) (lf 6862999537914772619308) (lf 52232641470535) (lf 52232641470535)) (node (lf 16712114361) (lf 666607514862911496) (lf 16712114361) (lf 16712114361))) (node (node (lf 6862900449933387776138) (lf 1035935127148740636) (lf 8707755023276515573828) (lf 6862900449933387776138)) (node (lf 103915996946589) (lf 6420169582758764707864) (lf 103915996946589) (lf 103915996946589)) (node (lf 69825498701915) (lf 109963243159604) (lf 69825498701915) (lf 69825498701915)) (node (lf 140203773386943) (lf 891794099475628052) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1859747) (lf 109964250415148) (lf 1859747) (lf 1859747)) (node (lf 8412634141899923931268) (lf 7084324429206577840156) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6913040425) (lf 1035953272043389028) (lf 6913040425) (lf 6913040425)) (node (lf 3162395) (lf 1071978766501003358) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1122313) (lf 3162463) (lf 1062930883168043028) (lf 1122313)) (node (lf 483379) (lf 954870336271843392) (lf 483379) (lf 483379)) (node (lf 8781650092566125265038) (lf 9297996769550045495326) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 111830139851395718072385586) (lf 13960110160) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7822122132367603810436) (lf 878304192119652376) (lf 130855037943876) (lf 7822122132367603810436)) (node (lf 11585104751533025091634) (lf 1144031962425442390) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 16711868629) (lf 1080969475228434476) (lf 16711868629) (lf 16711868629)) (node (lf 16846250171) (lf 114358336749576) (lf 16846250171) (lf 16846250171))) (node (node (lf 12684861595) (lf 109961767116830) (lf 8707800060372300988486) (lf 12684861595)) (node (lf 4228341791) (lf 774702705234247704) (lf 4228341791) (lf 4228341791)) (node (lf 1004422578034032798) (lf 864793389479493690) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 70926620958785) (lf 1071941383105658906) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 15369412741) (lf 878300895061114926) (lf 15369412741) (lf 15369412741)) (node (lf 8486430125394151096454) (lf 810733701276532764) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846282987) (lf 1144046260975550548) (lf 16846282987) (lf 16846282987)) (node (lf 3178801) (lf 7305604285601620901902) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1335429) (lf 3277117) (lf 8117414147233648443406) (lf 1335429)) (node (lf 15503581351) (lf 837768496066019380) (lf 15503581351) (lf 15503581351)) (node (lf 1925325) (lf 1144024266984898588) (lf 1925325) (lf 1925325)) (node (lf 139104127393965) (lf 12013600776) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1171471) (lf 3162479) (lf 9445723839029763080212) (lf 1171471)) (node (lf 9002857885867424759956) (lf 117661167542358) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1744981) (lf 1080962877890134056) (lf 1744981) (lf 1744981)) (node (lf 8389566549) (lf 1112519962998456388) (lf 8389566549) (lf 8389566549))) (node (node (lf 31337759285257) (lf 1135014318682636312) (lf 140753327095916) (lf 31337759285257)) (node (lf 68723570860077) (lf 131956697751652) (lf 68723570860077) (lf 68723570860077)) (node (lf 14967087323) (lf 1135039059036438572) (lf 14967087323) (lf 14967087323)) (node (lf 139105067049149) (lf 9445624753240890982408) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 52228882915343) (lf 864783496760524840) (lf 52228882915343) (lf 52228882915343)) (node (lf 11806208975238779568176) (lf 1135017067461705752) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7315693637) (lf 1135017070146060352) (lf 7315693637) (lf 7315693637)) (node (lf 3195139) (lf 882808890453426236) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630683653) (lf 3227975) (lf 9445669792535699652622) (lf 4630683653)) (node (lf 15906349229) (lf 1116991672963498036) (lf 15906349229) (lf 15906349229)) (node (lf 14832738501) (lf 9150620974244193681436) (lf 14832738501) (lf 14832738501)) (node (lf 132507192058031) (lf 114358605185075) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 114358739894408) (lf 3449251) (lf 1062934181702926362) (lf 114358739894408)) (node (lf 2023615) (lf 139651400097918) (lf 2023615) (lf 2023615)) (node (lf 117112149942421) (lf 131952670408744) (lf 117112149942421) (lf 117112149942421)) (node (lf 9298276040562678857908) (lf 999876092217769992) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 12416393353) (lf 878304192388087836) (lf 1062970465587003440) (lf 12416393353)) (node (lf 103916399665325) (lf 138554572824700) (lf 103916399665325) (lf 103916399665325)) (node (lf 12839366271999406669852) (lf 7084387492795500675124) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 9445872510601273245884) (lf 891790800940744718) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1302685) (lf 1116999921246863400) (lf 1302685) (lf 1302685)) (node (lf 1728707) (lf 6641584557038233780252) (lf 1728707) (lf 1728707)) (node (lf 7449927719) (lf 9372062987713613070400) (lf 7449927719) (lf 7449927719)) (node (lf 3244303) (lf 1071965572361470022) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4764852231) (lf 3490133) (lf 103364025614356) (lf 4764852231)) (node (lf 1071961176664227982) (lf 1035935129162006586) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6375989263) (lf 783713203023888414) (lf 6375989263) (lf 6375989263)) (node (lf 132507192107217) (lf 81371846803476) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 83418980732527781374738436) (lf 3309953) (lf 108864268189756) (lf 83418980732527781374738436)) (node (lf 12953526453) (lf 1144030866671910996) (lf 12953526453) (lf 12953526453)) (node (lf 12618104422856248573974) (lf 810742497369554988) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8523849851) (lf 8117233999950018412552) (lf 8523849851) (lf 8523849851))) (node (node (lf 8043618172539877081226) (lf 1116999920441557020) (lf 8707800059272789360708) (lf 8043618172539877081226)) (node (lf 7084401006900703232156) (lf 702645111196188696) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 69825498701855) (lf 954862083492184116) (lf 69825498701855) (lf 69825498701855)) (node (lf 9445881518900173848766) (lf 1062930885316018196) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 12148121763) (lf 1026915282369413164) (lf 12148121763) (lf 12148121763)) (node (lf 12027736550504854511682) (lf 1080958479038251036) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 197918938923048) (lf 131956832010342) (lf 197918938923048) (lf 197918938923048)) (node (lf 3440925) (lf 1153052355886841966) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1188972293469052932) (lf 3375457) (lf 7674728321559367811092) (lf 1188972293469052932)) (node (lf 1532083) (lf 107215269396544) (lf 1532083) (lf 1532083)) (node (lf 22549241934) (lf 109961766764574) (lf 22549241934) (lf 22549241934)) (node (lf 2007219) (lf 16577708126) (lf 2007219) (lf 2007219))) (node (node (lf 7822230220957885309060) (lf 109964250251288) (lf 122059079008326) (lf 7822230220957885309060)) (node (lf 138001394393243) (lf 126453166162016) (lf 138001394393243) (lf 138001394393243)) (node (lf 16711868569) (lf 109962706288684) (lf 16711868569) (lf 16711868569)) (node (lf 70926889492573) (lf 130851011411976) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 121506572230805) (lf 86870747512862) (lf 8781641079862801956934) (lf 121506572230805)) (node (lf 8523341855) (lf 6862999526919656341528) (lf 8523341855) (lf 8523341855)) (node (lf 9371950412022486253726) (lf 131954818629690) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304359002353) (lf 13154484292) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 1026919682362589316) (lf 109962840858670) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 13490512069) (lf 9297969746852769595420) (lf 13490512069) (lf 13490512069)) (node (lf 1639378441399517284) (lf 136355548954720) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3326257) (lf 103363622961166) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1335431) (lf 3440961) (lf 8117450176030667472910) (lf 1335431)) (node (lf 2751782921) (lf 109963243511860) (lf 2751782921) (lf 2751782921)) (node (lf 1925327) (lf 9298122869240100470812) (lf 1925327) (lf 1925327)) (node (lf 9298240007368015970476) (lf 81373256114196) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 11745222791) (lf 3342703) (lf 103364428267546) (lf 11745222791)) (node (lf 516119) (lf 125357748478052) (lf 516119) (lf 516119)) (node (lf 51132995510293) (lf 9150449844055423057960) (lf 51132995510293) (lf 51132995510293)) (node (lf 7852433461) (lf 990906279244038224) (lf 7852433461) (lf 7852433461))) (node (node (lf 10330428896601853558792) (lf 878288799225069596) (lf 999906875724562480) (lf 10330428896601853558792)) (node (lf 68723839311925) (lf 1135032463510175844) (lf 68723839311925) (lf 68723839311925)) (node (lf 14967070931) (lf 9372080991117006307372) (lf 14967070931) (lf 14967070931)) (node (lf 141304224653533) (lf 9445669789237164769288) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10671579287) (lf 954855489308098600) (lf 10671579287) (lf 10671579287)) (node (lf 11806492703664705568816) (lf 9298122867041077215256) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 130307497681093) (lf 1026926274868412480) (lf 130307497681093) (lf 130307497681093)) (node (lf 3416479) (lf 1071960074803331132) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221568645) (lf 3195211) (lf 9445723835731228196878) (lf 13221568645)) (node (lf 1433647) (lf 1144013270727770164) (lf 1433647) (lf 1433647)) (node (lf 14832738445) (lf 1144046257217454108) (lf 14832738445) (lf 14832738445)) (node (lf 131407411994799) (lf 120955675271260) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10403094675) (lf 3219847) (lf 8781587012478017601562) (lf 10403094675)) (node (lf 9076653869361316282518) (lf 116561319559252) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16443416773) (lf 1080990365681238056) (lf 16443416773) (lf 16443416773)) (node (lf 974935) (lf 5460875831733246869512) (lf 974935) (lf 974935))) (node (node (lf 32437673615379) (lf 954848892238331932) (lf 7305793462074738245692) (lf 32437673615379)) (node (lf 139100906021037) (lf 1135043458626453624) (lf 139100906021037) (lf 139100906021037)) (node (lf 139103053717661) (lf 837768493180338228) (lf 139103053717661) (lf 139103053717661)) (node (lf 115457138711704186634747966) (lf 1062927586781134862) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1581215) (lf 1144021519011135528) (lf 1581215) (lf 1581215)) (node (lf 1459212463387459588) (lf 8412471988117571960860) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 131407143526567) (lf 1135023667752697940) (lf 131407143526567) (lf 131407143526567)) (node (lf 3227925) (lf 1062963870664851536) (lf 3227925) (lf 3227925)))) (node (node (node (lf 11208302727) (lf 3490135) (lf 120956211920916) (lf 11208302727)) (node (lf 35737416622121) (lf 1116999922454822970) (lf 35737416622121) (lf 35737416622121)) (node (lf 16040730831) (lf 810734800788160542) (lf 16040730831) (lf 16040730831)) (node (lf 132507124990160) (lf 417840) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 117108525670547) (lf 711652313336627224) (lf 129754989428796) (lf 117108525670547)) (node (lf 12953526441) (lf 1035945571368353878) (lf 12953526441) (lf 12953526441)) (node (lf 14967038151) (lf 7084387488397454164012) (lf 14967038151) (lf 14967038151)) (node (lf 8255266875) (lf 9445399573259522048008) (lf 8255266875) (lf 8255266875))) (node (node (lf 51131384569883) (lf 1144021518205829148) (lf 8707854102468317904964) (lf 51131384569883)) (node (lf 9298010295745849426076) (lf 6420178589958019465240) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 105785658228184424664186958) (lf 131953475715124) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 70927023841377) (lf 84671790972954) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 11611218053) (lf 131952939196460) (lf 11611218053) (lf 11611218053)) (node (lf 118211393167559) (lf 7895990175650529263644) (lf 118211393167559) (lf 118211393167559)) (node (lf 7449976939) (lf 138554572865660) (lf 7449976939) (lf 7449976939)) (node (lf 3440927) (lf 7231790287708884205582) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11342651529) (lf 3514795) (lf 8781532965983954173972) (lf 11342651529)) (node (lf 11363464596172608782356) (lf 1035935129564659776) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 16174948559) (lf 963857188119035934) (lf 16174948559) (lf 16174948559)) (node (lf 2056419) (lf 135804584968240) (lf 2056419) (lf 2056419))) (node (node (lf 5838725143) (lf 963877532842246168) (lf 120960238452816) (lf 5838725143)) (node (lf 9224227824150620029082) (lf 16106913859) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16711753881) (lf 1080980470344876076) (lf 16711753881) (lf 16711753881)) (node (lf 68726792364093) (lf 990866690986606600) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12684861589) (lf 1116979578335592478) (lf 9445732873716808532038) (lf 12684861589)) (node (lf 17114341567) (lf 9297969744653746339864) (lf 17114341567) (lf 17114341567)) (node (lf 70925010313297) (lf 131953878368314) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304358904001) (lf 14899314782) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 3154452519) (lf 963865987097739310) (lf 3154452519) (lf 3154452519)) (node (lf 14027399365) (lf 9150422815860589019164) (lf 14027399365) (lf 14027399365)) (node (lf 139104127639781) (lf 1144050653250650208) (lf 139104127639781) (lf 139104127639781)) (node (lf 3506485) (lf 120955809267726) (lf 3506485) (lf 3506485)))))) (node (node (node (node (node (lf 90119) (lf 3473719) (lf 882783596853985294) (lf 90119)) (node (lf 6912598055) (lf 131953073414190) (lf 6912598055) (lf 6912598055)) (node (lf 876623) (lf 9298023790048298139676) (lf 876623) (lf 876623)) (node (lf 132507057823917) (lf 1117024664419237990) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 221195) (lf 3309929) (lf 8117504222524730900500) (lf 221195)) (node (lf 103916265447573) (lf 1135012668542779456) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430150867) (lf 1116979577060327454) (lf 14430150867) (lf 14430150867)) (node (lf 9224480056518695862450) (lf 1112497972765573188) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10671546515) (lf 1035911486507892760) (lf 122060555403356) (lf 10671546515)) (node (lf 35738222026797) (lf 138547794247776) (lf 35738222026797) (lf 35738222026797)) (node (lf 136353804779672) (lf 1026915279752134700) (lf 136353804779672) (lf 136353804779672)) (node (lf 114852565098911132447113276) (lf 8117450172732132589576) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 103914386137229) (lf 1144021518340046878) (lf 9445732879214366670928) (lf 103914386137229)) (node (lf 17114325167) (lf 9150422813661565763608) (lf 17114325167) (lf 17114325167)) (node (lf 6913024035) (lf 1117024661466447930) (lf 6913024035) (lf 6913024035)) (node (lf 1157564759124410608) (lf 107761535320112) (lf 1157564759124410608) (lf 1157564759124410608)))) (node (node (node (lf 1335443) (lf 3195205) (lf 8117459183229922230286) (lf 1335443)) (node (lf 11342766217) (lf 98965375418420) (lf 11342766217) (lf 11342766217)) (node (lf 1794187) (lf 1116978477548699676) (lf 1794187) (lf 1794187)) (node (lf 69826438291503) (lf 1146999) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14026924173) (lf 3506547) (lf 122056126218266) (lf 14026924173)) (node (lf 1515671) (lf 16107765827) (lf 1515671) (lf 1515671)) (node (lf 12544308434414017740820) (lf 131954818482216) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16712114357) (lf 9396355080) (lf 16712114357) (lf 16712114357))) (node (node (lf 10268893321) (lf 783712100156669963) (lf 999907975236206640) (lf 10268893321)) (node (lf 68723570810925) (lf 1117019164512288870) (lf 68723570810925) (lf 68723570810925)) (node (lf 9224371956933029675162) (lf 131954818531374) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139104664395965) (lf 8707863076682223829000) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14966579351) (lf 1026913083346157608) (lf 14966579351) (lf 14966579351)) (node (lf 17248559293) (lf 6641539521041959993372) (lf 17248559293) (lf 17248559293)) (node (lf 15906676933) (lf 1144019866924875840) (lf 15906676933) (lf 15906676933)) (node (lf 3178761) (lf 1062957273595084868) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221666949) (lf 3211601) (lf 84672327663636) (lf 13221666949)) (node (lf 11142328850567594819598) (lf 109964250529850) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6376005711) (lf 7084324430306089467934) (lf 6376005711) (lf 6376005711)) (node (lf 9372026984762366017742) (lf 135799215882254) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 7748434236364146507923) (lf 3539325) (lf 13959299120) (lf 7748434236364146507923)) (node (lf 8120639541) (lf 131955623551060) (lf 8120639541) (lf 8120639541)) (node (lf 134704470204565) (lf 9372080988917983051816) (lf 134704470204565) (lf 134704470204565)) (node (lf 2039929) (lf 8707502788712033533960) (lf 2039929) (lf 2039929))) (node (node (lf 120407060603027) (lf 1026906486276390940) (lf 7674737355146901635140) (lf 120407060603027)) (node (lf 106115557073053) (lf 5829873772398985314328) (lf 106115557073053) (lf 106115557073053)) (node (lf 9298154428528259072156) (lf 1080969475765305396) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 141304358887615) (lf 81373256089620) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 105563720745112) (lf 878304193461829676) (lf 105563720745112) (lf 105563720745112)) (node (lf 117111747289221) (lf 6420241642551826022428) (lf 117111747289221) (lf 117111747289221)) (node (lf 1108016365720617126) (lf 136352864600160) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3424537) (lf 1071977666989375580) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13355901063) (lf 3277149) (lf 882786895388868628) (lf 13355901063)) (node (lf 1369129474381414440) (lf 109964048818240) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 16040845519) (lf 7822257243650597011486) (lf 16040845519) (lf 16040845519)) (node (lf 958547) (lf 13154312260) (lf 958547) (lf 958547))) (node (node (lf 117110136316053) (lf 878297595049787416) (lf 120959433146436) (lf 117110136316053)) (node (lf 16711622809) (lf 1117010368419266646) (lf 16711622809) (lf 16711622809)) (node (lf 118211661586583) (lf 900825490133614636) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114816747) (lf 103363220307976) (lf 17114816747) (lf 17114816747))) (node (node (lf 1279072875734867988) (lf 810734803673841694) (lf 9445732872617296904260) (lf 1279072875734867988)) (node (lf 4362592287) (lf 711652310450946072) (lf 4362592287) (lf 4362592287)) (node (lf 140202699579599) (lf 1135039059573309492) (lf 140202699579599) (lf 140202699579599)) (node (lf 70926889590881) (lf 990876589812842522) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 12148121733) (lf 1135014320024813612) (lf 12148121733) (lf 12148121733)) (node (lf 127008023044231) (lf 6862999529118679597084) (lf 127008023044231) (lf 127008023044231)) (node (lf 15906726115) (lf 1117009263874277460) (lf 15906726115) (lf 15906726115)) (node (lf 3359023) (lf 8781316789903305113614) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1106053) (lf 3391803) (lf 1062927584633159694) (lf 1106053)) (node (lf 11342766215) (lf 1135002772938129454) (lf 11342766215) (lf 11342766215)) (node (lf 1695949) (lf 131954818383900) (lf 1695949) (lf 1695949)) (node (lf 139104127590605) (lf 1144052859924365436) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11611119757) (lf 3260781) (lf 8191345242015231868948) (lf 11611119757)) (node (lf 16443220149) (lf 116561655455828) (lf 16443220149) (lf 16443220149)) (node (lf 14430134419) (lf 1080958479843557416) (lf 14430134419) (lf 14430134419)) (node (lf 8121131093) (lf 1112518863486812228) (lf 8121131093) (lf 8121131093))) (node (node (lf 14429642887) (lf 1116976279800709144) (lf 129757271130206) (lf 14429642887)) (node (lf 33539064504349) (lf 139651063988320) (lf 33539064504349) (lf 33539064504349)) (node (lf 6241869851) (lf 1135001672419639340) (lf 6241869851) (lf 6241869851)) (node (lf 141304224768189) (lf 7674737322161552801800) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 8117414155484147122316) (lf 810740301231980584) (lf 8781713149551467921500) (lf 8117414155484147122316)) (node (lf 35738222010417) (lf 1080969473886257176) (lf 35738222010417) (lf 35738222010417)) (node (lf 8634112179769926238370) (lf 109964048465984) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 1157564758855909568) (lf 122055186694192) (lf 1157564758855909568) (lf 1157564758855909568)))) (node (node (node (lf 1089541) (lf 3342661) (lf 9445624756539425865742) (lf 1089541)) (node (lf 59927477755949) (lf 1035935128759353396) (lf 59927477755949) (lf 59927477755949)) (node (lf 14832771277) (lf 1080989265364287516) (lf 14832771277) (lf 14832771277)) (node (lf 13503584176538181550126) (lf 135802840514628) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 14026907785) (lf 3375481) (lf 936833390257504282) (lf 14026907785)) (node (lf 1466519) (lf 138551888011388) (lf 1466519) (lf 1466519)) (node (lf 14295916693) (lf 954855486422417448) (lf 14295916693) (lf 14295916693)) (node (lf 16443547861) (lf 891789701160681480) (lf 16443547861) (lf 16443547861))) (node (node (lf 1253525) (lf 810733704162213916) (lf 1062963868517138480) (lf 1253525)) (node (lf 106115557187765) (lf 136355549110392) (lf 106115557187765) (lf 106115557187765)) (node (lf 68725987057693) (lf 1116988373153349678) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445872513900345000124) (lf 9530605582) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 122606218076303) (lf 131952670761000) (lf 122606218076303) (lf 122606218076303)) (node (lf 581699) (lf 8486213928416270598172) (lf 581699) (lf 581699)) (node (lf 7449927779) (lf 1135039060378615872) (lf 7449927779) (lf 7449927779)) (node (lf 3326217) (lf 990900779068653638) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1543577607) (lf 3342673) (lf 8707556838504631844884) (lf 1543577607)) (node (lf 130854635823270) (lf 102263910301754) (lf 130854635823270) (lf 130854635823270)) (node (lf 7449731143) (lf 9371720695450234617886) (lf 7449731143) (lf 7449731143)) (node (lf 9372026984762097385646) (lf 693635714461679636) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 29138736029701) (lf 3441023) (lf 15972810800) (lf 29138736029701)) (node (lf 3825541145) (lf 1135023663659057236) (lf 3825541145) (lf 3825541145)) (node (lf 52232641372183) (lf 7084360466799689891884) (lf 52232641372183) (lf 52232641372183)) (node (lf 17249018041) (lf 6936642379230459625480) (lf 17249018041) (lf 17249018041))) (node (node (lf 8043492070650799079562) (lf 131951865454620) (lf 8781541999571487998020) (lf 8043492070650799079562)) (node (lf 139100905971885) (lf 6641530511643681980440) (lf 139100905971885) (lf 139100905971885)) (node (lf 53332690034719) (lf 131954818580532) (lf 53332690034719) (lf 53332690034719)) (node (lf 9445881521099734106334) (lf 936830095749414932) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 11611218083) (lf 954857688331354156) (lf 11611218083) (lf 11611218083)) (node (lf 8412670170696942895236) (lf 900814493943431196) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8121016361) (lf 131956697792612) (lf 8121016361) (lf 8121016361)) (node (lf 3195163) (lf 1153043559793819742) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1188963496369373188) (lf 3211615) (lf 1071938082557001748) (lf 1188963496369373188)) (node (lf 417827) (lf 963875882702389312) (lf 417827) (lf 417827)) (node (lf 1712209) (lf 900825489194090526) (lf 1712209) (lf 1712209)) (node (lf 2056437) (lf 16577593424) (lf 2056437) (lf 2056437))) (node (node (lf 7822230220957885309074) (lf 864774700667502616) (lf 140750642741316) (lf 7822230220957885309074)) (node (lf 94905178124558541550665754) (lf 1144031966183538774) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14430150809) (lf 9150449846254446313516) (lf 14430150809) (lf 14430150809)) (node (lf 16846119099) (lf 120955406614536) (lf 16846119099) (lf 16846119099))) (node (node (lf 14832345243) (lf 109964250300446) (lf 8781587036667273412678) (lf 14832345243)) (node (lf 8523341883) (lf 1080958478769815576) (lf 8523341883) (lf 8523341883)) (node (lf 1144036915530088606) (lf 1080969476167958586) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 14167680482238421270592) (lf 1153006176398475290) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 810742502202294404) (lf 837765197531136046) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 8486466154191170060422) (lf 8486313007608072929308) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941613) (lf 9298276022413756923988) (lf 1941613) (lf 1941613)) (node (lf 3211569) (lf 8707556835206096961550) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 8781496933888400261134) (lf 1597573)) (node (lf 15503515783) (lf 878304193998700596) (lf 15503515783) (lf 15503515783)) (node (lf 1679499) (lf 1080980469271134236) (lf 1679499) (lf 1679499)) (node (lf 9298240007368016167116) (lf 1112497968739041288) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 9961593097067773902854) (lf 3211631) (lf 8781650059574266019860) (lf 9961593097067773902854)) (node (lf 516153) (lf 13422559243) (lf 516153) (lf 516153)) (node (lf 51132995625029) (lf 900825489865179176) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389566517) (lf 1112503470458011718) (lf 8389566517) (lf 8389566517))) (node (node (lf 10330428896601853558792) (lf 1143997877564981272) (lf 891820483057057840) (lf 10330428896601853558792)) (node (lf 68723570860061) (lf 1117018061242564708) (lf 68723570860061) (lf 68723570860061)) (node (lf 14832853203) (lf 1144046258291195948) (lf 14832853203) (lf 14832853203)) (node (lf 141304224719085) (lf 8117504215927661133832) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10551816850382935736334) (lf 878307491728326696) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 96718788228421268288241712) (lf 1144024266716463128) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7852564549) (lf 1144024269400817728) (lf 7852564549) (lf 7852564549)) (node (lf 3227907) (lf 891816089708183612) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9463472261) (lf 3293511) (lf 8191345238716696985614) (lf 9463472261)) (node (lf 15906218125) (lf 1116999922052169780) (lf 15906218125) (lf 15906218125)) (node (lf 15906480325) (lf 9298194926834138529820) (lf 15906480325) (lf 15906480325)) (node (lf 140203907735759) (lf 114361222922320) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1204243) (lf 3506553) (lf 8191201130125690634266) (lf 1204243)) (node (lf 1368215) (lf 963886877818667092) (lf 1368215) (lf 1368215)) (node (lf 14832804037) (lf 1134999473396383784) (lf 14832804037) (lf 14832804037)) (node (lf 991351) (lf 1062926487001071624) (lf 991351) (lf 991351))) (node (node (lf 1253513) (lf 878307490923020316) (lf 1062971565098647600) (lf 1253513)) (node (lf 103916399665309) (lf 139654083993726) (lf 103916399665309) (lf 103916399665309)) (node (lf 12839492374438441861148) (lf 900822192135553076) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2089087) (lf 936826797214531598) (lf 2089087) (lf 2089087))) (node (node (lf 12953313437) (lf 1134999474403246120) (lf 12953313437) (lf 12953313437)) (node (lf 1859779) (lf 900812294920142876) (lf 1859779) (lf 1859779)) (node (lf 6912794663) (lf 9372081002112122585152) (lf 6912794663) (lf 6912794663)) (node (lf 3260687) (lf 1153030365654286406) (lf 3260687) (lf 3260687)))) (node (node (node (lf 4764917767) (lf 3359063) (lf 107762072190996) (lf 4764917767)) (node (lf 1071961176664227982) (lf 131953878720570) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7449731087) (lf 6862999530218191224862) (lf 7449731087) (lf 7449731087)) (node (lf 141303419363537) (lf 936847138716516372) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 83418980840616371454885892) (lf 3342721) (lf 114361826410556) (lf 83418980840616371454885892)) (node (lf 12416622761) (lf 117657073090646) (lf 12416622761) (lf 12416622761)) (node (lf 14967038163) (lf 1080962878158569516) (lf 14967038163) (lf 14967038163)) (node (lf 8389615675) (lf 8191020976244990836744) (lf 8389615675) (lf 8389615675))) (node (node (lf 1286173) (lf 1134992877333479452) (lf 8781587035567761784900) (lf 1286173)) (node (lf 9298023808194401697964) (lf 8486204919017992585240) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 52232909938719) (lf 1080980470881746996) (lf 52232909938719) (lf 52232909938719)) (node (lf 9408965512754617893054) (lf 1071938084570775572) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 15369347235) (lf 1026927928967725100) (lf 15369347235) (lf 15369347235)) (node (lf 12027664488512300269574) (lf 9150359765465805717532) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 197920146898984) (lf 1117019164847833190) (lf 197920146898984) (lf 197920146898984)) (node (lf 3490077) (lf 81373390077966) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11342520455) (lf 3408225) (lf 8117450179329202356244) (lf 11342520455)) (node (lf 1466531) (lf 1026926277485690944) (lf 1466531) (lf 1466531)) (node (lf 184724396580942) (lf 131954818400286) (lf 184724396580942) (lf 184724396580942)) (node (lf 2056439) (lf 15838576691) (lf 2056439) (lf 2056439))) (node (node (lf 1237015) (lf 954846693215076376) (lf 129755660517446) (lf 1237015)) (node (lf 138001528610971) (lf 126456924258400) (lf 138001528610971) (lf 138001528610971)) (node (lf 16711852233) (lf 131954818514988) (lf 16711852233) (lf 16711852233)) (node (lf 70926889492541) (lf 140746616209416) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 121506572230797) (lf 107212987695134) (lf 9445723866517553774662) (lf 121506572230797)) (node (lf 12953575611) (lf 7896017195049270280216) (lf 12953575611) (lf 12953575611)) (node (lf 53332690051153) (lf 1135017069743407162) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304359002305) (lf 13288702022) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1026919682631024772) (lf 109964250431534) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 110514274869385) (lf 7084387479601361141788) (lf 110514274869385) (lf 110514274869385)) (node (lf 1639370194860933164) (lf 138554572243040) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3375413) (lf 107761669537806) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1597575) (lf 3506497) (lf 8707745986390446866446) (lf 1597575)) (node (lf 31339370061833) (lf 109964250480692) (lf 31339370061833) (lf 31339370061833)) (node (lf 1695883) (lf 9371909845535072895004) (lf 1695883) (lf 1695883)) (node (lf 9298226494919463764140) (lf 135799619289108) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 11745353871) (lf 3482023) (lf 107762474844186) (lf 11745353871)) (node (lf 93696104730989123072213014) (lf 125357748936804) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 64327672045589) (lf 9371810772940340330536) (lf 64327672045589) (lf 64327672045589)) (node (lf 112434676557187076642734132) (lf 1071986461673111660) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1261038683667218440) (lf 756690508633669660) (lf 1062957271447273520) (lf 1261038683667218440)) (node (lf 35738221912093) (lf 1144039659006836836) (lf 35738221912093) (lf 35738221912093)) (node (lf 16846151899) (lf 9297969756748374245422) (lf 16846151899) (lf 16846151899)) (node (lf 141304224653501) (lf 8191345235418162102280) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10671579279) (lf 954870334661230632) (lf 10671579279) (lf 10671579279)) (node (lf 11806492703664571351088) (lf 131951596666904) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 15906676963) (lf 1035933474257371200) (lf 15906676963) (lf 15906676963)) (node (lf 3449251) (lf 891820487754694724) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10000375941) (lf 3244363) (lf 8707863079980758712334) (lf 10000375941)) (node (lf 26941189316623) (lf 1144021519816441908) (lf 26941189316623) (lf 26941189316623)) (node (lf 15906480269) (lf 9298275991627431346204) (lf 15906480269) (lf 15906480269)) (node (lf 140203773485231) (lf 135804451127388) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14161191059) (lf 3375485) (lf 9445669799132769419290) (lf 14161191059)) (node (lf 1515577) (lf 1026937272601968724) (lf 1515577) (lf 1515577)) (node (lf 14295802005) (lf 1117024660258488360) (lf 14295802005) (lf 14295802005)) (node (lf 2040055) (lf 78074452492296) (lf 2040055) (lf 2040055))) (node (node (lf 85232590831888008332066826) (lf 954870333855924252) (lf 8117450201319434911804) (lf 85232590831888008332066826)) (node (lf 139100906021021) (lf 1144050654123114616) (lf 139100906021021) (lf 139100906021021)) (node (lf 1135028616763703500) (lf 1080966177230372916) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 115457138711704186634616894) (lf 1071934786035892238) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1286297) (lf 783720902490964012) (lf 1286297) (lf 1286297)) (node (lf 1459221259480481796) (lf 8486258964412544385052) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 131407143297191) (lf 1144030867007455316) (lf 131407143297191) (lf 131407143297191)) (node (lf 3277077) (lf 1071971069919608912) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355786375) (lf 3539287) (lf 122055723565076) (lf 13355786375)) (node (lf 35737416605737) (lf 1135009370007896122) (lf 35737416605737) (lf 35737416605737)) (node (lf 14027448463) (lf 1080962877219045406) (lf 14027448463) (lf 14027448463)) (node (lf 1153054011731837136) (lf 1466416) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 117110136283283) (lf 878288798956634136) (lf 130854501072956) (lf 117110136283283)) (node (lf 12953526425) (lf 1035945575126450262) (lf 12953526425) (lf 12953526425)) (node (lf 14967038103) (lf 900822191598682156) (lf 14967038103) (lf 14967038103)) (node (lf 17114833147) (lf 84671522357256) (lf 17114833147) (lf 17114833147))) (node (node (lf 51131384569877) (lf 756691608145297438) (lf 8781641078763290329156) (lf 51131384569877)) (node (lf 9298023808193998979228) (lf 6641539518842936737816) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 105784551419033653416149022) (lf 1135006070466150452) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70927023841345) (lf 846761401736724506) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 15369347241) (lf 131954482970668) (lf 15369347241) (lf 15369347241)) (node (lf 127008023060679) (lf 783712103512260636) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315742819) (lf 139654084493438) (lf 7315742819) (lf 7315742819)) (node (lf 3490079) (lf 7305577264003856629774) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13490135177) (lf 3539297) (lf 7674737328758622568468) (lf 13490135177)) (node (lf 11363716799950966136882) (lf 131954281373760) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16174948557) (lf 9150548917749667250206) (lf 16174948557) (lf 16174948557)) (node (lf 2056403) (lf 135805524607024) (lf 2056403) (lf 2056403))) (node (node (lf 10268893331) (lf 83572212629528) (lf 122059750096976) (lf 10268893331)) (node (lf 1126003273486450842) (lf 16107724896) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 136353804878024) (lf 9298113870836938735660) (lf 136353804878024) (lf 136353804878024)) (node (lf 114852675792889672658419804) (lf 1062924286098276360) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14832345237) (lf 1116999920575774750) (lf 8191345275000580702288) (lf 14832345237)) (node (lf 12819325103) (lf 900822190256504856) (lf 12819325103) (lf 12819325103)) (node (lf 1585337444088922204) (lf 1135009369001033786) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 141304224751857) (lf 15838838892) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 6912548903) (lf 95666840535086) (lf 6912548903) (lf 6912548903)) (node (lf 13490495625) (lf 9297996768450533867548) (lf 13490495625) (lf 13490495625)) (node (lf 130307900350637) (lf 1144052852273938528) (lf 130307900350637) (lf 130307900350637)) (node (lf 3522869) (lf 122055320911886) (lf 3522869) (lf 3522869)))))) (node (node (node (node (node (lf 155655) (lf 3506487) (lf 891790796242944014) (lf 155655)) (node (lf 6912532487) (lf 131954482987054) (lf 6912532487) (lf 6912532487)) (node (lf 876611) (lf 954873082634993692) (lf 876611) (lf 876611)) (node (lf 139104396091597) (lf 1144046262183510118) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1155211) (lf 3178861) (lf 8191291198819703324692) (lf 1155211)) (node (lf 12416622741) (lf 1135014321366990912) (lf 12416622741) (lf 12416622741)) (node (lf 14698586323) (lf 1134993975838244894) (lf 14698586323) (lf 14698586323)) (node (lf 2007157) (lf 990899676335603763) (lf 2007157) (lf 2007157))) (node (node (lf 14429642899) (lf 1035935126880305176) (lf 129757136912476) (lf 14429642899)) (node (lf 35738222026781) (lf 138546787385411) (lf 35738222026781) (lf 35738222026781)) (node (lf 136353670561944) (lf 1035922479141093420) (lf 136353670561944) (lf 136353670561944)) (node (lf 114852675792886373586534460) (lf 8191237149027105013768) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 121506572181645) (lf 774711504212951080) (lf 8781713142954398154832) (lf 121506572181645)) (node (lf 17114325151) (lf 9297996766251510611992) (lf 17114325151) (lf 17114325151)) (node (lf 15504023779) (lf 1135039059975962682) (lf 15504023779) (lf 15504023779)) (node (lf 9482770506747171700928) (lf 108861046964272) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 1597587) (lf 3227973) (lf 8191246159524894654478) (lf 1597587)) (node (lf 12416524425) (lf 107214464090164) (lf 12416524425) (lf 12416524425)) (node (lf 1925259) (lf 1134992876326617116) (lf 1925259) (lf 1925259)) (node (lf 13503584176538450182222) (lf 2023564) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1171593) (lf 3539315) (lf 129752707727386) (lf 1171593)) (node (lf 2023609) (lf 16107765955) (lf 2023609) (lf 2023609)) (node (lf 12544308438262509764628) (lf 1117002670025932840) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16980549861) (lf 76974941143048) (lf 16980549861) (lf 16980549861))) (node (node (lf 1253527) (lf 783712106397941788) (lf 1062958370958917680) (lf 1253527)) (node (lf 68723570810909) (lf 1135033559263707238) (lf 68723570810909) (lf 68723570810909)) (node (lf 1810525) (lf 1135017068938100782) (lf 1810525) (lf 1810525)) (node (lf 139104127525053) (lf 9445732839631948070920) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 12819095695) (lf 1026927928699289640) (lf 12819095695) (lf 12819095695)) (node (lf 17248559289) (lf 6862900449926877265948) (lf 17248559289) (lf 17248559289)) (node (lf 16443547845) (lf 1080989267780206656) (lf 16443547845) (lf 16443547845)) (node (lf 3211529) (lf 1071964472849842244) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1613957) (lf 3244369) (lf 693635709696950292) (lf 1613957)) (node (lf 131403384938639) (lf 954865384912748602) (lf 131403384938639) (lf 131403384938639)) (node (lf 7449747535) (lf 7895981169550786134046) (lf 7449747535) (lf 7449747535)) (node (lf 9372026984762366017710) (lf 846775145766289422) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1220629) (lf 3359103) (lf 14764703792) (lf 1220629)) (node (lf 4362543145) (lf 131955624009812) (lf 4362543145) (lf 4362543145)) (node (lf 9003002017000365523092) (lf 783720899605282860) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13872528070710259515448) (lf 5682263782215928414216) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 120409073901723) (lf 1026927927893983260) (lf 8117459212916736180292) (lf 120409073901723)) (node (lf 139101174472877) (lf 6198808653873847435288) (lf 139101174472877) (lf 139101174472877)) (node (lf 1135028616360984732) (lf 9298023803242437673012) (lf 1135028616360984732) (lf 1135028616360984732)) (node (lf 140204578824415) (lf 846758103201841172) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1306097771362959395) (lf 864785695783780396) (lf 1306097771362959395) (lf 1306097771362959395)) (node (lf 8412670172896167502018) (lf 6641602571436743295004) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9076870067985174806694) (lf 138551887888480) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490073) (lf 1153042460282191964) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13356032135) (lf 3293533) (lf 990873288056373268) (lf 13356032135)) (node (lf 1466419) (lf 109964250579008) (lf 1466419) (lf 1466419)) (node (lf 14966972559) (lf 837756398552432670) (lf 14966972559) (lf 14966972559)) (node (lf 958515) (lf 16577495108) (lf 958515) (lf 958515))) (node (node (lf 117110136348821) (lf 878300893584719896) (lf 122058944790596) (lf 117110136348821)) (node (lf 9150449853405299277976) (lf 1135024763170685014) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 9076798001593970114710) (lf 7822284272944942678060) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114816731) (lf 107761266884616) (lf 17114816731) (lf 17114816731))) (node (node (lf 10537361557) (lf 837756401438113822) (lf 8117504250012521594950) (lf 10537361557)) (node (lf 8523358271) (lf 9150296712871999160344) (lf 8523358271) (lf 8523358271)) (node (lf 140202699579551) (lf 1144046258828066868) (lf 140202699579551) (lf 140202699579551)) (node (lf 70926889590849) (lf 999883789067599898) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 15369412781) (lf 1144008872681259052) (lf 15369412781) (lf 15369412781)) (node (lf 8486466157489772093634) (lf 7084360458003596869660) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16846266603) (lf 1135023662652194900) (lf 16846266603) (lf 16846266603)) (node (lf 3408175) (lf 693632411162066958) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1138821) (lf 3440955) (lf 1071934784022118414) (lf 1138821)) (node (lf 15503532199) (lf 1135014320159031342) (lf 15503532199) (lf 15503532199)) (node (lf 1679555) (lf 1117002669220626460) (lf 1679555) (lf 1679555)) (node (lf 139104127590573) (lf 76974941167624) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13758734477) (lf 3309933) (lf 8707854076080038838292) (lf 13758734477)) (node (lf 134702859460757) (lf 116561655914580) (lf 134702859460757) (lf 134702859460757)) (node (lf 14698569875) (lf 783718700582027304) (lf 14698569875) (lf 14698569875)) (node (lf 8121131061) (lf 1071964470836232243) (lf 8121131061) (lf 8121131061))) (node (node (lf 7895918115861830975622) (lf 1116999920173121560) (lf 130856782774366) (lf 7895918115861830975622)) (node (lf 68723570860085) (lf 1035953271707844708) (lf 68723570860085) (lf 68723570860085)) (node (lf 8255168603) (lf 1144008871808598060) (lf 8255168603) (lf 8255168603)) (node (lf 139105067180253) (lf 8117459179931387346952) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1302559) (lf 878300894658461736) (lf 8781713150650979549278) (lf 1302559)) (node (lf 70922862567473) (lf 109961364111384) (lf 70922862567473) (lf 70922862567473)) (node (lf 1876069) (lf 131954818678848) (lf 1876069) (lf 1876069)) (node (lf 1157563659344281792) (lf 129751768203312) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 1409359877) (lf 3162439) (lf 8117504219226196017166) (lf 1409359877)) (node (lf 164933992415277) (lf 131953476067380) (lf 164933992415277) (lf 164933992415277)) (node (lf 15906513101) (lf 9150611967044938924060) (lf 15906513101) (lf 15906513101)) (node (lf 140203907735787) (lf 108863664783430) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1712269) (lf 3408249) (lf 990876586591256602) (lf 1712269)) (node (lf 1564839) (lf 138551888470140) (lf 1564839) (lf 1564839)) (node (lf 121510330785989) (lf 9298113868637915480104) (lf 121510330785989) (lf 121510330785989)) (node (lf 16443547829) (lf 936825697434468360) (lf 16443547829) (lf 16443547829))) (node (node (lf 101715094446217) (lf 878300893853155356) (lf 1071971067906097200) (lf 101715094446217)) (node (lf 106115557187757) (lf 136355549569144) (lf 106115557187757) (lf 106115557187757)) (node (lf 68725718556701) (lf 1135002771931267118) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445872513899808129212) (lf 78074721206286) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8191210140077751713934) (lf 131954482937896) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1614019) (lf 9371657643955939688476) (lf 1614019) (lf 1614019)) (node (lf 6913024071) (lf 1144046259633373248) (lf 6913024071) (lf 6913024071)) (node (lf 3162383) (lf 999907978323411014) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4764803079) (lf 3375445) (lf 9445426601454356086804) (lf 4764803079)) (node (lf 130853629116558) (lf 107214866743354) (lf 130853629116558) (lf 130853629116558)) (node (lf 5302181903) (lf 6641611579735509680158) (lf 5302181903) (lf 5302181903)) (node (lf 9372022478413690945710) (lf 9932529684) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 46732801155093) (lf 3539327) (lf 17180917808) (lf 46732801155093)) (node (lf 8120639529) (lf 1135023667417153620) (lf 8120639529) (lf 8120639529)) (node (lf 12618104422856248672278) (lf 900818893063749676) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1153058410315284664) (lf 7305577260705321746440) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 8043618172539944263818) (lf 131954482839580) (lf 9445624786226239815748) (lf 8043618172539944263818)) (node (lf 139100905971869) (lf 6862891440528599253016) (lf 139100905971869) (lf 139100905971869)) (node (lf 69825498701911) (lf 1135017069340753972) (lf 69825498701911) (lf 69825498701911)) (node (lf 9445881521099734106302) (lf 990873291277959188) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12148088995) (lf 94567328907308) (lf 12148088995) (lf 12148088995)) (node (lf 8412670172895966150788) (lf 7822194192156302082076) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8120999977) (lf 1117018065336205412) (lf 8120999977) (lf 8120999977)) (node (lf 3277083) (lf 1071986463082397804) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1188972292462395396) (lf 3277151) (lf 8117414150532183326740) (lf 1188972292462395396)) (node (lf 417811) (lf 963877535526600768) (lf 417811) (lf 417811)) (node (lf 184724396580942) (lf 864777996316704798) (lf 184724396580942) (lf 184724396580942)) (node (lf 2007267) (lf 14764703795) (lf 2007267) (lf 2007267))) (node (node (lf 7822230218758660702340) (lf 878307490654584856) (lf 114362497499206) (lf 7822230218758660702340)) (node (lf 105016045559963) (lf 125353654517856) (lf 105016045559963) (lf 105016045559963)) (node (lf 16711868617) (lf 9298023798844391161900) (lf 16711868617) (lf 16711868617)) (node (lf 9372081034554964132026) (lf 122054918258696) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 86322065875085) (lf 954870333990141982) (lf 9445669823322025230406) (lf 86322065875085)) (node (lf 4228243487) (lf 9297933715856727310360) (lf 4228243487) (lf 4228243487)) (node (lf 1144036915530023070) (lf 9298023806540972556346) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 14167680481138641207360) (lf 1146928) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 1026919682631073954) (lf 864786795295408174) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 8486466157489704943750) (lf 1080962877084827676) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68726792478765) (lf 131955757416534) (lf 68726792478765) (lf 68726792478765)) (node (lf 3260721) (lf 8781343811501069385742) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 1138823) (lf 3375425) (lf 9445579720543152078862) (lf 1138823)) (node (lf 8486285992611741450374) (lf 864790093830291508) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1695939) (lf 963856088607408156) (lf 1695939) (lf 1695939)) (node (lf 9298240007368016167084) (lf 936847137911209992) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9961593105863866925062) (lf 3285391) (lf 9445795896623801139220) (lf 9961593105863866925062)) (node (lf 466967) (lf 13422911584) (lf 466967) (lf 466967)) (node (lf 46734814781461) (lf 864783493874843688) (lf 46734814781461) (lf 46734814781461)) (node (lf 7852564565) (lf 1112510067527876678) (lf 7852564565) (lf 7852564565))) (node (node (lf 1261021641035644936) (lf 1144021517937393688) (lf 936856480001851440) (lf 1261021641035644936)) (node (lf 35738221977645) (lf 1117018065000661092) (lf 35738221977645) (lf 35738221977645)) (node (lf 16846135515) (lf 9298276000423524368428) (lf 16846135515) (lf 16846135515)) (node (lf 141304224719069) (lf 8191291192222633558024) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10551960982613777399830) (lf 109962438205480) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11806492703664705601592) (lf 9298113859841822457880) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 64328745918533) (lf 954868680561950784) (lf 64328745918533) (lf 64328745918533)) (node (lf 3318163) (lf 990895281510514748) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000343173) (lf 3342663) (lf 8707854072781503954958) (lf 10000343173)) (node (lf 130304812884109) (lf 1135006071473012788) (lf 130304812884109) (lf 130304812884109)) (node (lf 13758931085) (lf 1117024659453181980) (lf 13758931085) (lf 13758931085)) (node (lf 140203907735727) (lf 114358605504592) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1812111379) (lf 3539321) (lf 8707745992987516633114) (lf 1812111379)) (node (lf 2023591) (lf 963886881576763476) (lf 2023591) (lf 2023591)) (node (lf 16443482325) (lf 1144006672785342504) (lf 16443482325) (lf 16443482325)) (node (lf 1040503) (lf 1071933686255829000) (lf 1040503) (lf 1040503))) (node (node (lf 1515673) (lf 109961632899100) (lf 1071978764487606320) (lf 1515673)) (node (lf 139100906021045) (lf 139654084452478) (lf 139100906021045) (lf 139100906021045)) (node (lf 12839492372788973043740) (lf 7822257255745224917044) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 70927023726687) (lf 990869992743075854) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 1302681) (lf 1135014319756378152) (lf 1302681) (lf 1302681)) (node (lf 1613893) (lf 7822176177757792567324) (lf 1613893) (lf 1613893)) (node (lf 61029808365639) (lf 116561655103572) (lf 61029808365639) (lf 61029808365639)) (node (lf 3293455) (lf 990906276626792528) (lf 3293455) (lf 3293455)))) (node (node (node (lf 9597689991) (lf 3408215) (lf 108861583835156) (lf 9597689991)) (node (lf 26941189365801) (lf 131954483085370) (lf 26941189365801) (lf 26941189365801)) (node (lf 14027448519) (lf 900818892124225566) (lf 14027448519) (lf 14027448519)) (node (lf 141303419347153) (lf 98416625844250) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 99516071190675) (lf 702645114081869848) (lf 120958896275516) (lf 99516071190675)) (node (lf 12416622745) (lf 117660831187030) (lf 12416622745) (lf 12416622745)) (node (lf 14430134471) (lf 9297969755648862617644) (lf 14430134471) (lf 14430134471)) (node (lf 8523833435) (lf 8707529810309797806088) (lf 8523833435) (lf 8523833435))) (node (node (lf 33537051025429) (lf 1135014318951071772) (lf 9445669822222513602628) (lf 33537051025429)) (node (lf 9298023808194401697948) (lf 9297861658262689251352) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 69825364451359) (lf 963869282746941492) (lf 69825364451359) (lf 69825364451359)) (node (lf 2105473) (lf 1153002877863591956) (lf 2105473) (lf 2105473))) (node (node (lf 15369412771) (lf 1035922481624170540) (lf 15369412771) (lf 15369412771)) (node (lf 12027736546106338197510) (lf 9297933718055750565916) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 197920146882600) (lf 1144040762612105318) (lf 197920146882600) (lf 197920146882600)) (node (lf 3359007) (lf 666610813397794830) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13490004103) (lf 3440993) (lf 8191237155624174780436) (lf 13490004103)) (node (lf 1466515) (lf 1026927930309902400) (lf 1466515) (lf 1466515)) (node (lf 22549364817) (lf 1144024267119116318) (lf 22549364817) (lf 22549364817)) (node (lf 2023635) (lf 15839158380) (lf 2023635) (lf 2023635))) (node (node (lf 2080579607) (lf 954870333587488792) (lf 130855172161606) (lf 2080579607)) (node (lf 855787295844221082) (lf 16106913803) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14295834777) (lf 1144024268058640428) (lf 14295834777) (lf 14295834777)) (node (lf 70926889361469) (lf 882780298319101960) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 121508719730843) (lf 1026907585788018718) (lf 8707863110767084290118) (lf 121508719730843)) (node (lf 12953575599) (lf 810731502253277208) (lf 12953575599) (lf 12953575599)) (node (lf 70925010329693) (lf 1144024268998164538) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304358969585) (lf 13959790672) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 1026919682631073924) (lf 954858787842981934) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 14027399367) (lf 900822190524940316) (lf 14027399367) (lf 14027399367)) (node (lf 1639378441399517228) (lf 139654083887200) (lf 1639378441399517228) (lf 1639378441399517228)) (node (lf 3391797) (lf 108861181181966) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1204363) (lf 3522881) (lf 8781532962685419290638) (lf 1204363)) (node (lf 3825606697) (lf 954862086377865268) (lf 3825606697) (lf 3825606697)) (node (lf 1794243) (lf 1026906483659112476) (lf 1794243) (lf 1794243)) (node (lf 9298240007367613317292) (lf 135800021942298) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 7600842271574514024582) (lf 3359091) (lf 108861986488346) (lf 7600842271574514024582)) (node (lf 1515699) (lf 126457260105830) (lf 1515699) (lf 1515699)) (node (lf 64327135043605) (lf 109962437853224) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980582645) (lf 639588122027474952) (lf 16980582645) (lf 16980582645))) (node (node (lf 1261038683667202056) (lf 878294296783290396) (lf 1071964470836232240) (lf 1261038683667202056)) (node (lf 68723839311917) (lf 1144039662764933220) (lf 68723839311917) (lf 68723839311917)) (node (lf 14967070875) (lf 9150422825756193669166) (lf 14967070875) (lf 14967070875)) (node (lf 141304224522429) (lf 8707854069482969071624) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12819095707) (lf 963862688562855976) (lf 12819095707) (lf 12819095707)) (node (lf 12953575613) (lf 1134990677303361560) (lf 12953575613) (lf 12953575613)) (node (lf 15369789637) (lf 131954281021504) (lf 15369789637) (lf 15369789637)) (node (lf 3514795) (lf 936856484028481604) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1155205) (lf 3260747) (lf 8781650056275731136526) (lf 1155205)) (node (lf 34637904994319) (lf 864793392365174842) (lf 34637904994319) (lf 34637904994319)) (node (lf 8707854109071898083468) (lf 9372062967922403770396) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 140203773452495) (lf 135804585345118) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10403111059) (lf 3391869) (lf 12616958000) (lf 10403111059)) (node (lf 4362543157) (lf 1026937276360065108) (lf 4362543157) (lf 4362543157)) (node (lf 16443416725) (lf 1135039058768003112) (lf 16443416725) (lf 16443416725)) (node (lf 2089207) (lf 7305550239107557474312) (lf 2089207) (lf 2089207))) (node (node (lf 85232590957988797898440714) (lf 963877533110681628) (lf 8781532987974186729532) (lf 85232590957988797898440714)) (node (lf 106115557138605) (lf 1144050657881211000) (lf 106115557138605) (lf 106115557138605)) (node (lf 995415378645057692) (lf 9150422829054728552500) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 141304358985967) (lf 1152999579328708622) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 12953297049) (lf 810742500255236140) (lf 12953297049) (lf 12953297049)) (node (lf 11953940565910645915652) (lf 1080956280014962716) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1108016365720846534) (lf 1144031966519083094) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3326229) (lf 1153035863212425296) (lf 3326229) (lf 3326229)))) (node (node (node (lf 10134610055) (lf 3178845) (lf 129752305074196) (lf 10134610055)) (node (lf 1369121227842879528) (lf 1135014320964337722) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14966972615) (lf 9150395795362336374814) (lf 14966972615) (lf 14966972615)) (node (lf 140753663541456) (lf 2023472) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 99516339658901) (lf 756688309610414104) (lf 140750105870396) (lf 99516339658901)) (node (lf 16711688377) (lf 131955757768790) (lf 16711688377) (lf 16711688377)) (node (lf 14430036119) (lf 837764095133827116) (lf 14430036119) (lf 14430036119)) (node (lf 16980599019) (lf 693629112627183624) (lf 16980599019) (lf 16980599019))) (node (node (lf 1279055281468424212) (lf 774706006654812190) (lf 9445723865418042146884) (lf 1279055281468424212)) (node (lf 1564735) (lf 6862900447727854010392) (lf 1564735) (lf 1564735)) (node (lf 105785658228184424664121374) (lf 1080989266974900276) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70927023808609) (lf 882790198755754010) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 12148088965) (lf 1116987274916986924) (lf 12148088965) (lf 12148088965)) (node (lf 118210990497927) (lf 8486285986010308657180) (lf 118210990497927) (lf 118210990497927)) (node (lf 8255283307) (lf 1144050658216755320) (lf 8255283307) (lf 8255283307)) (node (lf 3457315) (lf 7674512145478718750734) (lf 3457315) (lf 3457315)))) (node (node (node (lf 13490266249) (lf 3539301) (lf 8117459186528457113620) (lf 13490266249)) (node (lf 93091568025198314593337364) (lf 131954483134528) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16174948553) (lf 9298122870339612098590) (lf 16174948553) (lf 16174948553)) (node (lf 2056371) (lf 882808893070671932) (lf 2056371) (lf 2056371))) (node (node (lf 10671562903) (lf 107212585041944) (lf 129756331606096) (lf 10671562903)) (node (lf 1126004372998078618) (lf 136348770959456) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 117661972889752) (lf 963864884700430380) (lf 117661972889752) (lf 117661972889752)) (node (lf 114852675792889672658419772) (lf 1071931485487235080) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12684861581) (lf 1134993976845107230) (lf 8781641085360360095824) (lf 12684861581)) (node (lf 12819325087) (lf 7822257240352062128152) (lf 12819325087) (lf 12819325087)) (node (lf 1585337444088922192) (lf 1144016568389992506) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 141304224751809) (lf 15973056622) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 3154436131) (lf 107214061436974) (lf 3154436131) (lf 3154436131)) (node (lf 14027399305) (lf 900825489059872796) (lf 14027399305) (lf 14027399305)) (node (lf 139104127639725) (lf 1080990369707769956) (lf 139104127639725) (lf 139104127639725)) (node (lf 3359031) (lf 129751902421006) (lf 3359031) (lf 3359031)))))))
set_option maxRecDepth 524288 in
private def p38664 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24263b18909122a1b74342858d0c021ca43958ac1830614fa482c2a1053e0b0413486bb011603e45608ab9120a38443b1811d15a21f0436e87a305fe1ffc5238adf86c20a72560c0f904d21aec04584830d36033c08d87c10f861e8c3cd88550fee21448d4827f09460c04181857723f2293255ac6bb14d229c447684830d36033c07c811b0f821f0c3d1879b10aa21448d4857709452a464f986cb05be0a8c13c86bd0042003c54881f2956326c43e14a9f95a21a6c0678a04952300840078a650b0e0fcc2d481ed0c1e1814598922514f929b615182a10e9e19ec2e049f385ca0b7c150829f05321aec35e898d11e203e44f94a658b0e170a511c6310b8927ce16082690116299454b87690ec62ab45518ab10dba0bfc3a78a430c6218dc1b08303153e27cc0fe825b053a47cc1c949f7903226c646087f6932f1ba43a8490583fa07ec56089f7247e2b1247cc2c104d2086c8dd82808f3f1e8c3ff829c85331af454886cf0f3e0a6c14c82d905ca0b7c15e82a1131a265c27a84ef156a288c53688f915aa1a6c06789b10ed21d8c1818ae715be2bac13f86dd0fee1d3c3cd8637103224124cbc6bd15221b3c3cf8997152e1af436782e509fe0b7c15282a11ca61af436782df14ca1af436782a10ec6485c17288f0a42f03dc55886dd0ea2159c4b54e538116022490a80f71ca62a144bf8763035e159c5a04e538ed22992708cacd0ed229a256dca370ed2285a548c0210d4a003c4fdc6a103e526a601080170e9e1d4431b863109ba489a3cfc79f09ea265e2758a90920b265c4fd479f920a1e7c55a84ef1519265e12d8392920b0b6451184ef14351e7e00f800f05b20b9407782df131a005c34d89970d722414067879f09de020470882211ca51e7e13482bd14da1e7c4d8499b8fee1e6c3e18118932f0b7c15182a1131a02244d4899b14da26c44cb81fb13f609543198ade93370b7c277899b14c926e62d4860503d9266e277898d1352266c48280cf0d360af415186bd137219ec2e08a970ed2295436e8631166129563b48763140a1b8c5a049a9933626a24dcc2a1053e022c17f898d13362414067869b057a0a8c04489b9140a29344cb8af903f627f43198254940b09a43b18a610f3f046418187c704fe1e7c3fd49b985420a7c04582ff0d7a26343a786310c82295450281fb132d241617282df05421af44768905133f23f490a87631212245436e86310e9d266e0fe899b132e267c4d8c2a1053e022c52482ff0dd21b8c575875d15cd26a656d84ef153d267e150829f011613bc54b8a430ec60bfc3748ab093370b7c53684ef14c9265e34d8269057a0d84181829d0ffe1e8c3fa827c931b022c4d886bd135a26849218993242e1d8c34f89b90d9e1b7414f82a1057a0b9416c87510e9e0bfc46f898d0a9218dc318899104d2262c4d483610d7208144cb899f09d6159c4cd895d019e03dc08c91b9853a46e43e049978d7203e414e88070f3e216c8d4899b09ea265a921c9a1135a1af40458021002e0b7c367866d0ce61a1c350869f0d461a944d289b5133626343ad826913720dec3a8874f05fe152431b8631132226a410b86d50d72160c15d80f509ba267c920c483237b46f48d4523f842618cc2e2523d8f8a22cc40d523b8d3e1b3a91cc08b12b2260c4f38a61246f04e4188909aa46b19fc15d5233803e005c26e81a5021d48c636e8684a45f109420e81b90ad548b609a8080a457109420e81b709e615aa914c10f0575489e10b82baa44b1da457c52238f3e1f1a910cb3923f6296290fc567035d4876278921b95fe109420e8a8123b21da435f921aa41709cc905521b96721b743a6874f070e15aa90cc2730d7e1ba43425217936a264c3b489a0a42b23f4488876911d9484e0988080a4232ce459e875d1501483e1b4920d8daa0bae13582eaa4171ba48d252098042003c0f85207810e0084007823903e60cfc1a68a810ed22ce2902c089010e04d4059520391922152128c6dd0e9d093e12782af04a148060e482168f7b225c3de51ff8a3205328fec19f0336054413982f90cea0aea399c7330cda1cba8fdc2730dc60bf28fcc27305ed47de3548730a3eb0d8c1cd829d23e746e440b4c9d8d8208442c585c09937327464b875f193547c66d58e090eba382a8f7c17d098614fa8f6c6ad0b5147ae1708228a3d3136c1f448859056174c3cbc7971109479e8e791d123cb222c8f1c8ab104d478616d822923bf0abc1d444d38d76134a8cec041233947764598802a3b70ec41f551d9967a2bfc3b18a80a3af083c2e251d58426161c2e049d793ae17344c351d38442097a8e8c3ab0b2600c41de51cf8b2617d28e6c89710c9472e2f18428a39304a407451c78a361a128e2c241012d470e28f8428a383013c03740978106025a8dfc4cf237b19ac42b88a191822282417c8b9105d46ee14e87f5237323243ff51b780a6025a8dac8b90f5d049609282baa36722e43e551b18f9a22ec3d851af852e0a6c1cb51ad8a521a4c380487990f621e28d5c36104d60c1417551a98906133a8d3c6c1041e0aea8d2c38105fd468e1c086e905f54686234809ea33f07440f1802aa33b10dc1e5519b86ca0e6a8ccc2130b8d381670285cb1979465e10785c08207139c0818506a32b083c1ee85c2a3270afc134831704f946460e681db00552de615f82c916f1) (ReplayFast.packedGroup 6 0x181457c494d884a10543b2875f053248544a681550a860084007921d0dba1cac0f68021001e183c0f9521d810e2cd490f89e6a42b09c416982928533485414c494d810e487429d894d1242487e3048238a43b021c010800f13c62cc411c92178c0a07ca90ac75f0ed62a244e38a7d0dba1824395520786860d34708c9c70ed6273a56fc5cd15e52b6e2e68a789553109420a8543131a28bc1a0827a945f26843b289b4937328943b28a36933f26c4457498d85322c143b38a7085331d943b58a8484f717342e7827b0eca2bbc57c89b915e509ee5988b1913722c9a0fec98d053207f4519827b133e06f457f890d145e033c564853b155128be57f8a2f15532ce43b481c1150128be48682c104d214ec56485010d3638444bd80f702321f0c3cd87f70501267e13d898d053207f451982c1084a10544a88aa90a7e150c4cf890d01922b6c56f87f70f361f0c08c80f9145d2b6e51980c9011647ec52c830d20a5267e13d8415084a14fc14c899e9553007c00784b901e126e62c38021001e26e213dc29904f62b6c2788aa8a3e71a9c30085a9234b19ec3944adb84f604d414c8aff083a008c00b81c31502476490d8769165a2ce431886dd07de267c27e8a2b0e521a9c903920894571054011800f0c02194c1e7840084f70a644c681fd15b6254413d850103822bfc54091d924361da4596863116722c8c36e86a90e5218042e58b1484f70a644c681fd15b625444868aff1466022c043801f001e38444bd91a503822a043b4836516721b7413d818d0e5a12fc077427b858209a4180835113be09741c988190f361fdc13d80cf14562b228d2c1c123b138460da8e1095b7243451982c102aa032456d8adf0fee1e6c3e1811901f203dc571897b037638468ec89f3870e27ca56fc301058209a413d4adb92a228cc0458adb064e0c349104adb92a228cc043801f001e243407480c91e8d07f614c808b010e2b7c4a88e1103fa2b6c0c641fd9c220a6456f895103fa09c421284150042003c0c1853d0d560a4c16991d9165a1b744fd872a9ce70e4c40b881b0f461e743ff87c5053a086c08e4e1185322b7c4a8817d05322b7c4a8817b03823842729c6ab0e59384657f8a8123b21da459c86ab0dba1cb2575c7a1103d2b7e0fe801f001e055456f812d01d52b7e0aa81fd084a105429f829903fa2b2456f852b15fd2b7e14c8aa903fa2b241388021002e2b7c48682d709e2049c57581b9243a476459686bf070e18c431b922695d72b8c57f8425083a021c4bd856b0aa23f0256fc0cb20b52b6e1a0834f15022b4659c8ac58ed22bfa560c5870b512ad691e811c953f22cc3e24a6986ea0bda0fec29903fa28be5718a2b89d22aa24f9c08b0112042c90f41fd85322cb457f8425083a13240fe86bf0ad22cf42a78e7283fb0a6457f86b104e22634010800f03fa0b4c4f98b3d0eb62ce41a1829309721ccc4fdc6010c1207c24f9c6bb0d6202241bd899f121a03e44fd874f0dd229644f9824f141127ce13582cd05a609c40fd8369053a1ffc40087a30f361f0440689f30526285e063811893f70dec57f8425082a18dc50489fb06860cfc1a08b3913be25442a182570a5a431a4fdc2d3075127ce1b483010686483459c41fd89922bfc1388a8123b2486c3b48b3903fa24344cfc4f7155107f631b8a0906c618c459181fd0dba132416386bb0116044407c8505133e04743e087a30ffe469414e826b14b1267e044808700d60db623f80b285330db4482829909ea286a14cc90506da0a6435e898d144a267c35086cf05be285c56d8763145e28ec30086dd0e522454395499f920a28942648023003e109424886bd084e0084514899f0d9e0a7c15082df142e2b6c3b18a2f14761b74342874f0c6216324cfc6bd0cda1a7c56d8a370eb628bc51d837b0e9e18c42e58a2a92131af43508a6505461b3a482c6bd0d4a0b64367436d804209e400786bd06da27ec36748f9819e0462476c8c10f850db64c682c104f20a6435d86bd003e003c14f82a105be1b2c17289f309ea03bc482890914d229c4476869b019e03e44cf8a3f06da2a2447c86dd0ea215248d48a9190aa1e8c502c7c1023123e65348a71084a105429e8a850a52416a1b6c6bb06da23e24cfc08b05fe1b8c3748a850eb62a22484c4c90046007c212849105420a7c35d890901f2267c55c869b019e2a4433d8a05149a1b8c90c8b050eba2c2a502c69b0d762812548c08b05fe2934502c36111f1227e3d1889f0cd5267e07c82a305420a7c16086bb0992022c3b1899f15220bfc5028ac515a218c45364a0581f21aec34d80cf023228143e087510f46152442a91a8952303e435d867b153e170c24180cf07a204642688a55a4061f024cfc7630046007c21284910582267c33d8a9f0d36033c548921914a92a7e70886dd15a12a463b482c104d21a6c0678119140a1f0436e87a3164e29743ff81fd15bd267e20e80230ec6007c21284910582109c045802105fe1a142c6899f0ad61d4454f499f8ed209e44cf8a5d1c220d8434d80cf11f1267e2128415133e1cb40d9853e933f2454394860f03660d4a48ac425082a2b02484c023003e10942488427082a008490a88fd133e2422482c2990992008c00f842513e613d424882e50d960b7c14f898d05821af4213841d082a008400b8a9107de2ad4482921511fa)) (q (ReplayFast.packedGroup 6 0x26a61c28648853307f414c885505b62cb45988b3490ab2be4596876b14f90a660fe829913522154515c2af054208a24c3c087243d21564c386dd0532109420a8021001e28ac29f872d0e661a9c42a4a2b930e1b7435f874f0ea207f414c89a9037a141c28084db145649124d4c13500fe141a4c3c29903fa00840078993135206fc28391e107fe261c33049a99326022c8fd8425082a14fc59e92070e65264e4d491d88533008400786a9053214ec39687330cea1b7490b899323b92cd657c875f1669485e90b81fca3bb0084007922e85331aa404591fb03fa0084007829923ba1b743959225245f261c59652258d7e485a8eec1fd23ba476490ec6bd242f0b8c36751dd83fa0b6c59e90b58d7a1b3a59ec2db084a10740458aff14b228cc4a88b3d061a0ea41bc897b0ade29c62a98139216928ee09680e885331aa414c872d0e661b74903429983fa1aa414c82db011647ec8ee86dd0e1e2b7c51d9217149a0c34538521785b6021c3af83a904720de491c51dd8d520a6439591dd240d28ee512875f1475481e010800f1327264c3af89871669264e010800f132547760fe8e1185b62cc61bd83a8853326a436e872b0042003c14c899395f2261e30088558c1207d214cc021001e1dac14c8a7d045609ee30081f484cf261c42a41fd84f607f413389a90dba264c4d08af90d7e17342e78af3249a2bba4c9c1fd0ed6099c13d89a914fa1b744c94a2f832e0a748ee87da9353491c92b42678386099a16ec15d1ec909ee13381fd131a28bc912925305ba1afc1bd8b31024e06e44d48e11057609c413d4e1183fa48949298267131a0dec0dc92510d7e109420e8021002e085c92587530e9e15ac33d84db0b7d2cc61bd86bf05ba049c585922f0ea21d4c33f924b05752c2e20a8023001e13b427883c895cf25043b2895493531afc212841d0cda19cc3a889a90ad51ff61c0894c8f431e843fe427f84d209fa56dc6bf0dba1d32554c8af13cf230442849dba486046a4ebc27106860b4c355829293731e8c40582ea935b1b045324987919222b24afcb310ece29f24a6c08b0e5f09cc37482fe86db021c11c8021001e485a133c1fd010e0084007894d1552099c4d088fd139e0b3c1b68ad50e5e2634912837b24a227f40fd895f04720ea430282d303e5257e5828689131a1ad4180833f068a0cbc4dc8941149a09a40648369237609fa397c9cf06da008400786dd15f218243978729240e38421b6d2531616491c1b68af884cf2aa44a681fd0eca1d7c92a895f04ce493c4f383472439257e4da8987135a0db61a386090e65099e92a837b03fa1d9455486b501160b3c4af89e3244a24449288a0d03f626fc1b68267023a1f043d187ff053a0da452e8273065e0bda133c08b04ce09a413589b914ba0cfc17b436d8112021c035836d155926fe07c80f715ce27cc4bf495fa4aa2aa44a68021001e1b744af89db068e1ccc396860f0d5607ca4afd25506f61afc36e874f155225340fe86c50c62257c28086a90e5a0d1c4eb495fa4aa0dec35f86dd0e9e18c4554894d03fa02240438017001e27cc4df895f0d5213a439480810ca602ca4dfc37b0d7e09c416989a892bf007c00780ef12be1ccc30489d692bf022c56d8331068e273449089c312be26fc92ec0d10a5604e4825525583fa1dac3af8aa9129a1b144c689c714fa2a2430486dd0e5e1ca41a886a90a0227cc0e24aa983fa2aa4923925524af2a243b58b0aa4ab07f4554898d129a1b1492b89a115f2173c92a8a9715de14041e091f2a4b7206c92cc8b31161495e0fe898d0dba1dac53e899393261afc2e685cf14f229d4926c6310b0e1704157874e955307f4554924d24a5495635f85cd0b9e2a5c5798aef0c62161c1ee85be95ab03e407b8ad513e625ca929d24f16161d64582524f8eca1d7c5a0524da44a28bc927876524a24934506525181124882927c089249a48844fe524d810e095c7b7524b8042005c3188637042d489657c876516612aa60fe894d155208ac010800f068607b256fc9410ebe2562554c22b15521d943af92250042003c56f837b07520b4c0f64adf845600840078b4115be1cca912c427082a2cd459887330dba186484dc6a70e592aa60e0923d149a022c4a0831115520b4c538c3a906f225cc09c909a929b07f44a68415084a14f429f8a7115b60704043924b244a273a925c021001e0a64739c6ab1c231a9c0f94adb86920d447084a7183fa1b144a68501082a109429f8a710382491a538c08b082a109429e891523f614fc35a8adb134223f45858a4d059e27cc135897301ee0dac9258a7104ba0c14739524b882a10940e0853ea4930474921d22311692b6e3b58adb0dba07045444adb845600840078adb038229f456fc60103e12b6e39586ab155308ac010800f03d925360fe84b9096a12dc4a6818315521c4c92181c5248e2b7c3b5899314fa2a2435f83870e9e18c456d4adf83fa491c4d08b0b0d7e0e1c57c874f0c622b7a923c75f0ec229c2922c47f0cc1490e010800f06860d1c0f652218c6e093a4a6c021001e25341159221242a07b291ec08b14d309cc53452278dba1caa910c08b131a47ec910875f0ed62a244c98a7d0dba1cac30085cf14e9488604389a114e2293412e83051f052536043894d139e48844c69225a43e2be2910c0870042003c90a823903e6) (q (ReplayFast.packedGroup 6 0x4e472b90b1246615ac15d84eb03f21fdc59c479d811625cc3ce8a4c93071b3c1d290cf082a10940e085430376022c04389ed130625cc52681391eb5260e045875b0a5a260c5308139215d27b620e8425037615bc0458b0512fe29745a081390aa642c2367c3a5219e0e7c1d18415084a07042a181bb0386022c007841d003e09cc3fe82ff065a15bc92986750cda03a44f686cf160a25544888a370aee032483446cfa19e26d429686cf15fd27b60438f8a93d3022448a47a991561ea24efcae712a126fe12582130c8926f645d888884f71d5c13d49b592821d6c4ac49a18eee14124c8c50509fe1ddc4c5c6a324390bb6135813905d9259e13582ec918f2324463496193ee0e5247ac98d150123c628881930279238e3d888259176209246fc4b90a7d207e25c80ea901703e48fa47c5906622ac3d9425584aa07f43e290ce8ff321ac45c88428f8b09540fe925111e21ff44b38425082a021c46f89ed131609ac18486d5058e09741cb89bd1036205c40f88b3119220843fc87c5101621f417688e3124e150c4fe852d1f8d238e3fe925113da09ac47a88e303662582471c1910326021c04481bd11c627f408e857f00d6257623680b291eb022480b834b13d21a5413e48df84b6264418486d511ea25744d08139123a06f446f82c9072e26e440b49a1811642a247ac425082a06cc2a1891d134214b488548f1936a096c5064875903e2084462425584aa021c044847f00fe02ca12ac9bf04aa1afc17186cf0d46003c482801f10ea48140778a8d11e2286c067906290eb095435f82e30d9e1a8c35089bf082a003c3368687120a1ff421280870042007c23680b10a7a08a40fa82af0ea21d3c2a4922b0ca603bc11c830113be2ae452388f5143e15fc13582c910e927ce45987f893bf2a5c55688f1143614a40679092937f26fc23f89f3152d26fe12a86bf05c61b3c3518687120a1ff40448087240a02cc035807f13be290c18489be93bf23c44ef89f38ed22ab24efc2c915aa04743e3887b0ff62ae451288b1819e09fa12ac7fd1162296459c83090daa2b1412a48e99192202a12ac08904aa28243fe8a5912ce433c1758259101a277c4608819072e0afc0ec8a3291631ff4044825512ce29c4474847f11622ab24dfc303060a28dc0ec89e291630b2c35a86890d8e22c4459881b072e0c2418d831f142607644e1496786c20d8c4f648e994e20b2c3fe808701124814059806b00fe29e445888b5116621ec40d87c712ce23a4488836106120e5a4b3c7fd023a03e48d789bf01ee0c2452489f312cd29e635a86c70d122ab2538c38b131929961c1824a947f022c517c33723f5288e10785c2872720641c9491586ee481a3f3c0c90533266c13f427b83fa09ec14c8a7d10a90a6613d81fd05b60a6435390b5165a2cd416d8427083a022401180170d7e1b741bd875104a2481c324820f14ca47a41fc822885330a641a3800f068600840fa479b8d7a48ea13dc2990042003c3f3834706861e6c13d86588f370a643f38343068e0084007827b05321f9c1a4833103fa0b6c3cd8427083a19841cf80b1045207e415b820b041e193c36e87510a9211fc48a487584fa26c443a4915838606ec521893711e225ac3fbc26b06d604e435a82d101ee28ba3f3c79b03fa29f414c89930fee0abc1c389150fce1afc212841d0c62288c56d894d89b615aa48ac34f038a47ac486c13503891fde0fe8a7d13261b7435f879b0532109c212841d0112021c01180210e9e1d4431889150ad606943f3827105aa1aac1a787f7057629c43948653044a02ca3f3ca7d13261ff436e890d06a607743f3491583fa29f44c986dd0d7e1d3c318879b053227cc48681c509da2c2c48a91f30fcd24360c192170fcd1fde36e86bf04e21aac34281e10b191f9e3f3876b14ea172453c47e795de172457947a389521a123cdc1fd14fa02248ee899304aa282436e8a8105320c0404587f7069e0d3419b895113be28fc12c879b12f61e7609c90988f372a0412c836313261afc4f9838724362b8c3a886210c621aec2a48b23040a090c3f287e70fd21e8c3cd879d102e203442c839323560a5c33484ce8fef07f453e91dd150202244c9825514120d8c36e8299060228cc13482bf0fee2b244f9838724362b8c4a686310d760d4c591820503ba2c5434c827d0fea1e8c3ff829d01f206dc48647f795020afc1b1830106a20cf44ef8a3f04b20e4c40b88190f461e6c40587f72356198c8c952178d4e18043944ac992f628cc4c986bf15fe07f4212841d082a022c4a891d9038a0b8409a822905560abc17f8751147e15ac276853f24ba2b228eec1fd14fa0a6419883490686477452c52078416092a8eeca7d1466254404591d9038624340649045027206ec4bd51d9803e003c51d4a71884a10545384b3d8a0a13f409884c694e312a429f4255870a18dc105825485330a6448281fd053209c416a86ab0526109420a8a710dba2cf43964a3f94b228fc3b58a4c94e30a640fe827105aa1aac0ec8293011647ec212841d13260ea409682b105660de42b78a7101ce05f48ec8adf8cfa1cb2538c41d084a15bc045923923ba29c456f875f139e48dc4b951dd94b21d7c5264a718116277c57f897b12a20c4453851d98a0e140427383f923c12cf625c8af982fa14fa14cc1fd053229f635e82e32475) (ReplayFast.packedGroup 6 0x3c4611684052292479c78840a5a2ee02948855177a43e486c9175029a052114c8bb502d88a640b48bcc6552449409e813845308a240aa813d02708aa45e2917cf3308a63eba915c4c1095e474a912c3fb0901487e885842d0ba61bc428985430302486c2e9910b21ea10b437885130a8606cc28986f51f6a11045308fb308aa3cca3ddc8ab0f7521de92c88768f971f2c45c882290b322cc42c521b8152442a17cc27305f1442e87785d32216484687a86fb21e1442e22284492216174c378843b030247fc0519026a3ff144c2a151ef8852474e2f585e90d09442e2e9910b23a547760d48a60a3a73ec437d8faca217174c88590ef088a43ca885cfab08923ccc223910b0dea3ec2885c4410352144c885516d89d61e22885cfb514c23eca854c00d0036424e11c81f0a03f0ebc01d83fd0795405e0f9828705753fae476916d08a245a2476c447088a45e2428c8ed10a1174e7ba80af0ba643ba7ccc74b0add3e0e48d81bb12692f4e11c8bd29caf1a7c3984bcd886647ba5a0c6e305f12c8e1da8684961715dc29a4af3898603aa571c2db07512a361168fb08ba7174c2248ff690c312d429f45d38ba611140d490f2903f22ec430432b801a006c19545d38892111c546844508821014201881f15e640ac8149027205a404456287430bee4094444888b111a22ec45588970fda220441388650ade107c20884230a3e3fac0ad8537092611047998ae323a608ec32785ab23a2088480c85d300822bfe2c783ce95e7028c7ba4ae7844201ba568c5130add2b162898a60951b434c11690f4903f101454685f7103e2b145684ae381563afa568c449088a409c223902b111222ec422875708822b448128ad58af611da568c43b0302144c2b7853f0a861d1c564c6a90e552b16051881e955b0884132481f8892207c7994a85811602ec8ff481f8112101454685f7111a225c409888911761fb4222844708823ecc7ca8faf071e099413082190476027c00c800d0036018402f832b02aa207c7d6815b150a3d8240fc1551c6238bc28991ff0ade3d843a5815705763d2c09b881e951b112481480a31f610cae1958279047207b2544c0bb150b147c0a64a798fe2212a538c6c30d7e15ca519c411081a287e36186bf0ad1282615586830b81221644283bc878b287c2198437078a112479b8a33143e2824031840f081a29e2519ca1f086610dc1e284451f81287e1e28a09088a11248738411081a136c2b581a9203610ec79843c594120f1422284490a4e15ec5388a33143d29c6207840d086e29c40318fcd14f30fcc8f44a71886e3cfa504c3c5088628242bd914f086e3ed2504c44314e2451c21d8f9c878b0f145048443088e112453c90f6950306f42834a79881a10443a1856f03523fda538c433088643c23e7c8970f9d28261e284db078a111c2248411081e10342b585690e86282421b8f3d07e6018c1f44a09888e11245044a618e8615ba38cc03b01011c3638687190d0928de02e83f523b5284e125864e93fb1b3428243c593fa110c2228447089211b45098437078a43cc0318f388cff12f407543c5878a43ca1f5c12d097a02ec02280ea878b10cc21b840f081a0fcc1f483eb0d86135c26f8a37078a13ac25e84bb1f9616e42de8a490d0a1cfc52687890f1a18cc33f8f3894bb223c433467f882a029c8d0819d036619fa526c3a1074e0aea524c40f082a290e13b8275005519fe20784150cfe1c34062802b1f1a3f047e48f511d663e64110822d02ba2ed40e68bcc946f10dc7e5840f081a0fcc1f484df09ae1b0c1f58437082a16e42de8a3704ee09d4023802a946f10545218a49146e3ce2524c507026e04d415d83a10f1a18cc0598a4783464682521c73f0e8a1a1415d86c9026e141a51bc413082a103436682bb0e8a09248d0864b082610443be86cd0d920aec342837f0ddd286e3c786370f11284e22290e693fb111421a90e713fa10d42218449082610442068a13143619443a1856f0c96027426d901893fb10e421a8443088a1124208840d143e28cc80d89fd228d28ce2218449082210342bd902113fa453a50fd1650af645623f8c8710fe1286e221844709b64532509c435088e1124208840d0ad615a43a18a098352407a4fec4db13ef06a42b541a38346069c15d488f90e2223a4f6c437012115c602383cc8adb15c420c856c93bf106c211856a932f18d43178428931b1afc1c089968ea31afc3a8498380760ff41e6495f85c608a24acc27101be0b5c149493181160bde13982f6923b484448e8a850eb22a2248ec7610ece2d0247ac95f16591ebe3d788b90f49210647a898d15a11ffe15282a1035d1f1e420840a8f3b209442242f786fe0bda367c425082a021c0e085430d9e1e743e38f8b02b63e0a3e3c08b010e3d6a3cec6cf247a06ec0e181c10112255446b8919126203dc135836b0f3a433c1d083a712b21de44a886b50d120b4436388ad116a232443d87ff0f8e0a7408e81f900d6092c49381fb045224724acc9191282109420e856f12b2154c864479d92aa1d5c4ef89b505be2cc2367c415084a07042a181c3001e007c1d283a3219e1b3c4a0895515ce235c4a890b50d461a94075893b125a14a406790668d9f1b3c1d290cf073e0e8c20a84250382150c0dd81c3011610744c186bf0f3a431c29585770a5a2b34488897f14ba)))) (q (q (ReplayFast.packedGroup 6 0x59c7f55271901a20621ecc64f0ada16ac26483d8a4df072401544b389661a12523c167148d49b62cf85a70d09499e28f88b2a3fb126c1df51e98086499a09fc50d016e04fa8eec5b107ad46a644c88349fd702ec0a64f998866011426183ce8257012c04a4121824204ac15d4b4188c20fa2562c04b012d29b643a870094c3118c031809e948f02ec07548018a2a145c2cf8684838f071c40048f18dd20e0417c48ed848246da469c193114e001c04a48d1804a03a2464c5db048218aa413c273104d230604591fc910b0eac44248bf8112291a409c6751025040e36181029177110c23948b9845a3dc2444c469111122ce2328a60915711a48ee48a988ca3e62453c08511e1229635f8a6c9147117c8f443bb87560eea1dfc3ab077d0ee61d583b8877b0eac1de44cf8d76133a44ec6bb23511b1e35a86c689a31aec268473d8d6e1cf239cc6b70e711cee35b873a87b30eb41ec413f810a04fa1e9c3ad07a50f5e1d683d6912f17246ec413d810a04f204cc083013109f6134827c850309a41404095810602521eac3ad07a921ee1398b4090733fac22188ec90431194562479390421e4a3e4c8210f91205645988388fc322cc3f04799902a1e623dfc8150f7d1ee640a87b8900b22ec402400b9176002a42dc87b10b5214e43d88528fab21ec3ea41c7913a071a438c8c1117d2036460880c8fcb23243f247d791921f5a34ec8710d39224e43888d29107225c468479591561e52435c8ab110520ce4558832900722e4401479191721e4241fc8b9112520f645c886a8d3b22a434e466b914e19aa41dc8a50cd520e6451866a881720fc2054807907a102a402c83b0815200e41c840a853b201c14e4801900a0a723f0c80305391f7e400829c838f1f7c0e347938fc2071a005c79300151e663cc800a8f2b1e5400547918f22002a8dbc44f010646da91fc03b0795260e1d7898293db021c4f64a238d82288a128c6bf04a115c61d78570a3af1b0491f4e118ef638428eac6c123a9468636091d6829f022c0a7414b8116052a0a8c08b02a1054e045815287df0ec41f743e787620f9a8ccc0892341027e044809e8e9b1afc3a64b7985962de217fc27305fd0bf613982fc8eab1afc3aa474f8d7e1d3a0a6c08b029912461d984908123021c04843c9875e0f223a9c6bf0ea5031613b80c4852709c414945c38d82170a8cbc6c12331171e36085c68b7f1b042df51938d32464a8cac6c1232d170636085c08b8b1b042e243ed87620fb21f4c3b107d116361da858c878f0ebc1e343cf875e0f3a1e6c3af07990f2e1d783ca94131b0c8ca44e78d86139a260c3af098119e633c8a08a4d71df453e41fd8eae07f28cec3af233949a6249853e90df225c4375267857604ac14380e8a4cb20943d352638a322182260c047086613042d383cea4c3118421452378a2e48da430c43310c1253622f894ca4bf103420c853e913321c444c5257886649561d784b5079d494e39b862aa49f119c28989f6a49b00ec21983af096a0ff41e4524b808607c202dc05900b60aea923c6f1247b163c2fc523b853a200c45987e9048548e623285130ad547961de91e50be91eb640a87ac91430ebc21984b5008e0f220fbc29d0cd6228440041ef83ee004c0f752378a2a1a127f5cfeb089611348c14809853a20844044e578f16395c3c647cd91761f32919c02501dd48be1d7842b079148961108070a43f0ecc214521b875e011c1e55141a27a1bcc8a051a384e6468a816ca7315161d7c5414073865602bc039486590ca225c4144a898a2614fa039c0731512113c7964cc59f82056c7b34cc38dce1d4257fc6fb0bed2a26054832a9123330c65a875f1989223611c8d1291131d14124864a904f2d042a142fb84e60dfc17d48138cf617ac2e1864e880709cc17d432b80e6110c86a8073089e110c7fc80a300e6112c221832b035243f2195c0732436022422584430656100c7dc81551f6e056c0ae8f6315123d32201c4031f723eec2208513158a29c47cc8fbf245e110420286f50bee224440987f3902a1fca409ce3502aa48bc044826104ca08ec10c809f0032003400d806100be053415d8f630472055c0f682871e99100e1c784411f72487c7db8fbf02b6477428f8f62865701cc2218fbb00e6100c4098443245e022422084050656110c81648138886112c7dc8443243611045628fbb088648bc0448441080a209c195c5f71112223445d88970fda204c130826504760864195809e904f110c37a8fbe8807029c03984431d5e01cc221844b1f7201cc90d8443245e48941c7838b246643fc03984430882101420185f71112222c44688bb1156225c3d38881104e21947db853709263efc3a191dd083e104428e8aff0e621a9c11091d123823e7c01683ce95ff1e24362822123a247042eb8f9f005a2bfa919c44324661bec7dd523388863eda917c22d21fd489622584431f720e3c221921f88822b147df521b889a110c7de5211890a1a128bcc221238145de3668788a21700f40b780bb01e140b637d90faa053006c0f85027803607b23eec87b0fb901ce03990d29e2300742144ebf8a66174e40f8844814b222445d884480e7174c052921080e301cc0008070814b442c2e9921f22ee029481486f5204e10b422080ad1d7e40b4216917922f53afe11684051e22114c75f91e72031) (ReplayFast.packedGroup 6 0x114c4695401908a11ca9ffc59307794ff6328938a8f971f2c09e53fb8096014c7565265a4ca47029fcc10700554fde2dc83eea7eb108c20c93f38d821afc327466b8f4219aa9f8c54f11394fbe4638872a7db00e405951f584b607ec8fa53eb889202626bac327061a35d29f4c44908e54ece3ce8472a15700cc1dd506588e600cc9d94d81a156360405b9064a7cf108c20886510c2930c62e68c30a7cb108c20c93e38d821afc32253e1809601ba9efc06523b54f76025938ca54b010c0744e0380624a926c0d11b27b640126afce031b020c3c6af53dba5d6229e8d888a6a683010c07680eb04e24d029ecc05b01014f5e6528dcd0b9e37629eac4e707ba141a9e9c45b0caa12029e8c5db088e200a9e7c18f099215829e6c18f0ad54f2e1d281c4a79313ac1f453c7892615029e2c4490255151e02983d68a8315042088546a7871cdc2af43d580a60f529e0c51f034215aa9dfc13f01aa0c3c29b528d8a1a4a329dec8650a6d4eee4328532a50b4a140a653b9908611c29dbc28501d14ed602783d4a7671e741dd53b187f2020427983e8a75f0a04558811a8c3f24140f646178c2e104c30f53ad8c664eae10985c0a7531f2443e53a781f20b0c08c87c10f86480c4d884cf0cca09fa9d2c51f029d4e8e07b811ca7431b7c3708428a61301141f99308a73f0dc439d539d801a006c0fa539b8876060429f53998da61cea9cbc69305920c6c45852438d1a046492186c6a72b1d746eac367072d373e31887529b970d941cb4ca7932e1d3a4acc34f12b1328e07b88f885f7050417d4ca19b96329c65185c91941372e6e785cf0b9a372a6e7cdd50b96373a9c9c7d70f814e46222846f0ff2156a9c7c36524b71d9c16586c724b60e5a8f3d1d123ce478c202884708e54e362248473109a025a9c5c5e30c354e2636e8750a70f10bc2404b0b8a162c2a9a2c083032614449a28094a70b144c9c1c46508514e062238472900f0eb4403537f909a46da9bec04f26f747749bcd35511754dde1c38754a6eb15ec23753738bb21bc430d53718a7e151c28486f11006221c2fb49df8836277c2b483870e9d4c969928feaa6df108c30c536d8a3214fa9b5c4230a7d4da601e81870121131625484b725cd12ce26284b2a6cf05bc7f55365a6ba11c2093c137024e0aea947c465251d4a2694487a48817102c8e68530a6c7059c0d08feaa5cb187c30c86df25c912be2578684a6c34a24421484d8f7221329afc8031085201e8ee85db100d4d763d6884ca6b71d0c2b6534fa69e0f5a9acc71b0a794d5e43d8152a6ab20cc423535388ce15aa9a8c50d10094a8e0d492a2a69f172c8e0534da36a1faa8f7c3b123dd47961d5859323c94d2e00c8080a693079c07653478bc6192a9a2c7b90f8d4cbe020932ea687089c1129191268302e415d44038dc6100a99fc7ad00dd4cf694e83bca67700640775339901222da99bc053089e0252403c833100d4cd641291d0a667137c1f453318a26061c46f532fa216079c4f6531b897a4c6a8f7c46123dd4cb61208098a65701741d883f91145471622a91c4a65309048db87b310664772993c2b504990e0637483810e9d4c961bf8150a57700cc95d53238a4614842cdc59b0b421a12990c7a5105e477298fc62911321eda98ec4b526370fcc1e445f58bb617d298cc451100521a6248868485af0b5c14947bf8f7e21a298bc24704920aea98ac46708514c4e21481510dd60be2988c5130a794c3e0eb802aa61b1fd413e530b80be018415d483b90a620ea42bc483099e128c4f38856a61310d425e83c8a60f49b491f5305803607ca981d1d323854bbe1d892eea42700dc909530182460aea97fc06705754bf601b84b9026203aa97dc37f05f14be626a8490a5ef178c8e1c08b23854bd62a2815106fe21ea979c04b00d94bc621e8235007e0242977c5e324c14bb612092eb88a6064c04c52e9811602ec07481cf00554b9e2f392e58bca1a12971c61b08521bc42848536a5c307b40f885a305254b7e1eb823b0b56192296ec0bd0d094b6e91b86850bce10a296cc3af086a10a296bc4d7092119fe022867ea5a710d496952c388a64b0a96ac02503e14b4e2d2921aa497492c14940f387ae1f148db40ed81e6004407652c78872168c2ce92c6a5a31c3c34252cf833a027a966c5210d09487e390870f246e487c34252cb833a49ca964c04303e2009407552c7a46e150c29f870f0f454b161be887aa587064c04a5257808e169492b52c18e2a1a1295fc71b0c294af621a83f50b4a48fa95dc49b07754ae616a8292a56f011c2d283cea56b1b743aa52b38366027a958c3810dd21d52957c5870b814ab63b8872ca3bb11348ee52ab881a106c30c52a9897a0f3a953c6f10a6d49d622a92748f330eac0278799105a0eea952c22100de49941dd52a388ce15ba950c5e70bca4a7e25584bb0d0904960998124a53b20bc411529b89be043a94cc4350b42187435483cea52f00ec25e927ca52b1aa439652938c3a14ec1e7527fa4fe4a32948c48901894a3e3a18568a51b02dc0ac813ca5171bb417d4109820a04240155289a36a0252943c7b501294a160cf8827904e054292ac04108764952941c6ad098d4a0637985f8a4ff1f2c8fe51c388ca470a93ec3fd079106460c8813ca4f7017401552798de617da93bc4db07cd49d602591c4a4e7)) (q (ReplayFast.packedGroup 6 0x18f432184288e771b4c43a93948e731a6413f42eb82b23f0a14bc551094d039635880e505ad095604582971632095418091fb14a20bac4e983050e7629d2278c2d128290bae14b8b1904aa0c044c38b1084ab1cec53a84f114a20d8439c881711d20bac39d8a7509e2294439c881711d2206c92c836104aa0a5c58c87570ee22c5416594b90d8d0bae58e86d905d51ff625c82928e77095414b8b190f022c4239cc361052e2c6412a8757072e0b2c58a877d162113c614b8b190042003ca528a3f03e90a5e12a829709e229d43bd8b1089e30a5c3fe8a5106c20c24278925b162913c614b82550eee2c4214bc4f114ea1ce4500829706020c24a4b473989e229d439c8297063e202c4e9429784aa13c4378878915de29d458e86d30eae1cec14b82c9120213e42798abd15b246b49f8920311791cee39d84f114ea4e5458e473b84aa13c4378878915de2c7453a8367102e1cec4638abd295613ac2a78ad890170c6c0ec8a288e772c742788a7506ce1b4c12a8757102e20644638871295646b42a98301061225dc4988a508e7313c453a8b1d0d6e09543ab89a504b607ec16387390cce1a243498b15157a13ac27c8ad91016240239cc4f114ea2694163825b163a0d9c12a87570e7225141cd8aef102e231ca558553036625da39cc4f114ea096c1638b1d06ce1b4c12a875706420e5440c88710e0214b457744f18e7213c45004739963a1b4c12a8757011602244f48377134a26fc3c18b15049e092c34482cf0c420ad436388ad118e1cec39c83730a92528a4dfc377084e107404489bf049d13c658e8b110da61bc412a8783162a1a2427846cf821606ba278c2550f062c5457787570d9e53149cf88cd24b22164363829705a2240454d84f709e22af49f88ad8a98b021c04482411e590956a5d827b16320954a628b1c84ab52ec13d87fd14a2095458c8425082a022c0e081bb128a25dc57785430272428e29690a284ab52ec13d8a7504aa2c42a62c75b15dd525ea4b8a50956b03dc1648ab51b95530e27c80e8a98303e408c54bf91d24832a5ec8e90fe952ee0438f80a973198c17554b78d2a09faa5ac2cb0d120c2436a839710eb21d437f54b38d1e09f259ac183166952c63479446a95f27cc13f54978116525aa56c3850ea552ae3ae94a98da61cf2a53c37d0c955296045833b23f5528e0d78976a9431b1c3808871115d18ae22a862aa4b71a2492d549f8e1a1e2259ac71f0a852bce007801f15e52cb659a8b2c93df27bc0e08926a93b46e408e549b85b20a4a96fc44f25bd5266119861c960b0d342a24ab98d62039c90a493b92762c142978ab8a92f0df48fc4acd8e4e186a49dc93b0a5614b4566493b927614a44aa4b3185be1de45985495897213faa49c6a12439524645d83d51085523e1c786f70ed9523601c8283044e07b29bfd37f1175062e0c59482a2db1c7c8b694068e4b1c94342548b80c600aaa44c4df0b7a0aea9a6d27504824d32a01d1b52805506e229941aa69b4d3412f5483807e520aa43c68523a60ed49c254858842193aa41c231012152063858684a6bb013c9ae88baa8cf018c425946711321024313527788be49da315c62b012d50fe26d943ea8ff014c8ee45d38ba614d2a3ec42100554d7e9af846ea5134a24036547b86f6119c3a94d918ec63642814c00d205118ae3db88990c5551e600d8c9d23b551de02e91daa8eb161c2df54738892012c239935da6ba01ba990c04f26424702a38c0bf03360532a37c28b03d951b60bd83a506b951ae11281c903d951a62d1859d0d09174636289050baa174410c858f03dd519e231884b1086226441e855f0ab6063c264809f07de08ec2d5862ca8cb06a426d809f07de15b411d85ab0e6a18b2a31c575088a11d21e2c473078a11daa30c3a50cbd4dbe208936ea8bf00ec1e6545d839247a2a2dc46900c616e48ed534f806221144218847104a20bc3d4934f07795166223847487ab113c1ea521b8856486aa2bd3b327fd4b7e02991b5105e4b7c04b527d84f20ba4378835a806b00d421b927ca79b00c41dd43d5905e46d402983d5012a13249e65455885a1202a29c04f07ad21961dd88650a6151468dd939687e310ac1f883c891470ec41f988a2a89f0ec4451544d8e3a185aa25c51326b310e49ac48f9858623e2253c0fb1139047e2948693094d045e08f8297022d51263698738a88f0b1436352ff80ca4bfaa22c43707914db60ba936ca8870ad4114544188ae1164273543f8a26117c2b4543d80820f3aa1dc04b08924d969b2806ca87304c42835437820613f2a1ac025002603ba919c043246607d2a19c08d047150c624184a2a85f2124238526187624982a16c06308c60fa2a15c00d2609267e4cf8280a85310cc1e752fb82a24bec0a65427808603bca12c02503e5508e2649421889e0f52a0fc44908e1507626d8500a837064c09554198e421c5c8895417831203b2a0ac68d0d8d1f8635a82d101ee1f82a09d26d2823011c1e74ccd863a0c8c1888d329997332c1868bc706062f2a186cccb060e0c346664cdb80964a240374ccb9792332c18c8cdaa81f060c1ac4ce3a81e33bc66b830319c5503ea078cdb061e3332a07c3090636332a080c55110ad03f608080fd005550363ce8470a81700c403654098892025aa03c183280b1c7c2a05403908611ca469d1b3236a) (q (ReplayFast.packedGroup 6 0x55d62048530aae702ec8f455718926291aab7c6bd0d7e1e32a44c4610f1e1e2c366874525fe0fa4a4491daaadb4bfca27556b89ea1e3aab4d2cd02a5559e43d88f10f15559609688d0aac74ddc0e247a3896e1e8aa7dc28b29f53a5e58c8e96a62310b498854058416257a0c4c189280955860b694f8aabf0e940b581c483ef0d840fb555d89721502198c375066221eaaadc17d0a811be609684b90df12f2e12d8bcaa64308849905559876a072c01545e184e203ba287c5e10a1e200a616c5cf18594fbe39e93ef0af9505e0989416aaaf04c425c8506a6db04b49b6555583462982a40c2d305755066a0c9480a31f11148c7527f8a1a49fa142c28501d9554e28988a8800f028c003555188ce06a404f4007800e3dda932c03123a208849324a5d94ba17e2aa6c28701d9001e0518006a78f1b0c35f856ca66b08b437d85f89c5f1bc49e34a7180c629c2440c9d703e5001e0038f6e8df305f40754073849222fa003d54d00e63df47178405266a1e9c422888108ee3de42bd803123a2164c11091e7105620a42eb806f00e208b444787bd05a2001c02685f30df214b429486c7115e22d44d8922304fa035408c554f825a493e0bd936c9c5f5534a9d8f7c96471bec0ad853494e3136c0d4856d07de190404f4073aa9a3df4538805f00c2018ca9d8447088611140398faf1f6638c471781830352144c45482bb024e553a538d53b088e110c2228a711f962c8c7d94a71888a110c2208f7b0352493c2898a71013e136c26e88a9048e01cc71781270576060caa7c3a3038955360538ea4aa9702942fc554986ee0ea2aa3c6bd0a0954060c2828b2a02551601292a4aa87176c2268804a37f126424a91beaa830a2c0c2803f01da03c4088802500e20864a80553f86f61d4aa98c4ad2a61505e25c9416aa7b54ec77154878e161c5ca43553b8062515aa9cd43503d91bae37582fcaa6f14f42758784aa6b16f41f75533888a515aa98c0bd25f154be0e5858c910b0fbc2d58884a69f110c9a7552d89aa4a3aa8dc0852a3554ae03184db07dd20ee241883b286154a62ed85f6aa4f1d1c37753af81ee4ebaa92c58f0771548e0789521804a07d2a8fc44328ad542e24181f6a69f013c9a788ba825f04bca85551d869607caa8dc50d27a14c9e1589326aa3302fc015551784e209d40f9551583ba3732866c5db2199544e2398845104a4ffe01993feaa231d0c3c64a7988e629e412f550f84e209d433986830b5207caa86c227044a0aea647c25d04b2323aa85c287254954262d88dd2aa0f388444f55058ace1e22a7ec039044e53f2a76c02503d9505e1459416a21709245304b1988c653b257fc22d15fd2c16885816f087614649b48b0516311fb63f685f8aa0712e458c550184624ca2a7fc0bf02a553f614381ec8fdb09944de87eca9f702ec0b892a4a9f314640a754f7a9ea1c5c91b54f58a86150425b9236a61f07ac98752d580224b52a79c27104ea07d2a78c6bf0d8606a42b954ef8822108c30d54ed8d821b0c03183eea9d706740a753bb89364eec95d54e9888e11148c54f278aea15ec79354e78af24412a72c5670a01538e36083eea5b710e496d54e188721854211853ca9731034a5c54df84e209cc1ad410584ee09cc0a840ff820a03fc95254dd8af211c20bbc1770a32150a966c5232599536e1dd879d8f3a11daa6cc41129af108c30e54d589ae1a12a69c015005207b2a68c28303dd533e206841b0c3953361ba887aa9971b0c08582baa9931c749c454c788721c9c0c191fea4a711449294e078b621cdc70354c5877a1e74a3154b5851607ba39dc75d0e7547d616391f4a75f0b0c9d7534588a64d123ccc0310f3149fe019927e84cf1a3c133464395b6190a666c76729690c36666830ca76301749d8524385a2490a651c2c319454e3e344938ea65f4cbca1e493b82aa24ea3c9c26d0f2547f601991fca9670b14a59546b807251aaa55c3672955151e2278546a7ef11849fb52f98a364be2998c43b26614c6e022931aa4cf0684933413f82b204fa9b4c43b26d1062e21d818a95730d0455c544580825112a1ec437287925663558958a973106c30d54a5a94a11ca566c4391599492e92581eea94b1e741de54a38a3205b42a152698a3249a2a4bc3bd0f3a4e022aec50b0ab94ba602e83f907624ba2a37c7950f654f0e2bb93c2a88f1abc2d4542f89264ede9d983baa5d300dc094816725d202029b6c28b01d926a64d48644a6cf161c8ca536382424eda99fc3f924254ca6021946ea63b048495249ed808227b2542c173150948fe1fa923ea633013ca0552f58886514a962c16b05de067c0a552b78342147c0b5814ca553014c994528b816e09049ed526f81ae00aa591c4db249d2c761d98b2292ef08844bb91d0963310ec0c380bb0a324bd49b34b15846a1872588d2df0f492bbe03188a295b301149544abd8a3e4d8a54dc51902da218253ac533088a4734a174a51886a4ada51fc03b07ea0f22514c4332639280621d936c828f051c94549e9a57604624e9c041096a51124dfc4db09fd26962298094930f00f40484977a67e20b24a2c50b26310cee19d92c484cf03e4a23826709a5193622f84650b7d191e326841b0c8d24c621e8090920302ec0a548758762019c937480b89ba15aa1e1c3c30b5210e426346438ea626341bd83588c7b) (ReplayFast.packedGroup 6 0x32e42e48cba9bff173c2e68dfeacf7115c2144987830a261ab3cc19319b559de0258977806225daad3d337109a569ab3ac1a503565432aecc15513d94f469e895d8ace712e458255bb920a141a9f4d35527d1561e28f9586a8b356eca2c5365809e4d92b38c3d52cdf108c96f563788b21202b19c2492331261e21e8237130d1c1e10596328e071c0c33187068ffb0b643fe52b584e20b5415d520d870a4ad2699c36b24190e763b88ada87330e7414a83989a071ddcb1e43239036206454f8871022e46b4063830105250c46188830b064a0c8c5fe431186222f941948d4086230c4c1888bf299ff0c941898d32989b11742404c47988e33fc62485591a1d311e6818c470a9e3132681c5510aa6340ab1ac305063e0c5c6a051f1ac6e47c4b1a8daeacdb0604978566b80c65542acfc4332b3d59a601d83f500ba0202b1bc7352c6d58be3b0962eaccf0b246e54a7188be29c2666c36119994cbe0b7932e91931154464561b8b3a586a665c2df19954c9605d932485031a6c14055538356554aaaec17d2ab953c623394f0a8cb117ca3243d988ca0f62989c08b2625519e2289466accb1b9421448a187f62282b31c4932cc3012c70153db816e05649ed565f849e3492022c045025a12f4523565d8a264e6ab2dc03d148d5966224804b26c211c2b2bc55121b15956029874308ca03ce3258645047616ac07946298bb6114431456538e8a1e2ab28c7cd2519546e21e951aac37072c2dc961aac9f1124a9d564d87e64b4a9b2c44326c9592e11a8618ac9326a412556478c8a26a4661441b88361852b22c657270d58ae022962aa65b1154996564387f6274ab20c63323a958fe224945700024e326f5c6f30df6437a6f4cde91b321d746f551a9a8fe46a42d885db089a18a2a8ed51d03e158f631b83850e9d58ee2ed9344ac6f47c4b1a9636ac730e0c12956358ec258d2b1bc7591b5958d63b38e0cac670e0ca6556318eb63682b17c7590ebe368ab16c2db2a9158ae1fd962aa363064c94691b1266d58ae25e922e8c7718ec1098588ac53163ca1e562788ca193c32487430cc158962c3929eac47001c0595621a36a4712acfc4c32b3d54de2ed8afea90f144c947874309aa521ca9b56199146003451441ad835a15ba915d22b2c31587e38e93fc8b1708442c585c299971e0c85a42818586033c1404bf5885e11fc30d430d99960c345fa8be5060a2f9a5fac31706162fd2b0ec043051607d27aecf971e8e05647ae561b8bca16329e4c4f5279158661d7843327094c1601c93050101585e12e8394ac2b169402381f0ac2700e40f882d52a1a016ca8c561188721c6c9fe560f9b8631d42a98ddc820f123408380c4934b012c4d25379a6f24bd2b06c41308220dec1ba86eeac17018c23191daac0305f40969600827b1f3409e560985560a7c11495f6ac0f05fc9784f11811211a47889198ac0b09c413b8a3aac0700dc8e45601897203b2af6c51f04e609dcaf655ff84ea09c402181f2abfb57c473b95fb85560a7c11495f72ba557e61109472abef09d4138803f046a07b2af5c2332bd557d69c0884d24e9522e044827504ee0ec4a4555f38bc610e49c2549d85865272af8c0ab2ba557be2e18648abcb0aac14f82752bc957b60d08152abd709cc138872703060d6aaf4c23306a9579e2e1864eabcb09c411481ecabc700bc110935cabc30c6c1848d3cabbf102429b55dd810e0ebc0208a42abb712f4a2255d990865162aebc0411451575621c92eeaba70aac154829f055a389aae8c7430f1549ee13a8277076249eaae7cc05061e2fd2ae6c2371261572e0238a288b1316242e055c98d5e1a12ae3c38714c15716223953aaa37169456c51a1aa36210a41ad1a128ea32740f846278c4e20d2ae1c5a5086a2b62468c8d1265117d62fa888f10964e0294ed29d2b7d4d4e28f81ad26a5570642388baa9c31c6c21c84c5a9c2131430a55bf809e4772403c04f089a201aadec3af0076290a2b0c7f90ac156ee05285f490d721ac4234e279c4e388c15d55b989363d0aadbc447088a3f2a56fc67115bd56d6361850082ef10e40bb55b38e361e2a313c8990c4d1c960a9814d02d60be20bbc72702ed1c4e3898724a46b3004613875d185119d633a9234ab6305ec1458352896312c405e80eaaa470a2ca9155af9bb2374c2e68ca495f310e457c55238086548a925cc9d249556b699e947eab57478c42393e8ab53144c4a65523877a0eec2c784932a45062625c818891bf10b428c88deab4f110c23855a5804a0532ac7c05d07f2020490e85069e4f115cac74f239e4e3c742bc8f22918323040a64013804a004ca1a81bd01e1567e2898af8a86350c407c959eab471bdc58555a18846151281fc447207d567e4288118ab3b02ec0b380e8ab370a2c994802523911e763ce83bcab331c9c21c861ca67f017499f559786f6192a2f0c2770bc13fae0b88feaab2b0bfc1aa559384e209d40f65591831e4cda988c4932621515622b9454a02f0544061868480bf010ca8b801b00be405aa2ac3f728a9563e1fb8480a90309c4a40558d918e1cf2ac5c19d02a555ce0b39572ab130fdc8ed5587834225321c9c9b1072556162298802ab071bcca945581920a07ca16bc6af05ad0fb602e83ecaaff1bc4abec42d0a8555ee2ed85f2a513012c94455798d7e191aabbc50b0a61))))) (q (q (q (ReplayFast.packedGroup 6 0x363c6ed83091ae55c0e1fe8f30ae03162c2e183b50055237e0b988dea63f49d41208455263d3466860824121d52f1e1878bc699db33b468c544189ce51042b756ff89fe262c28255478d86551ab7ec57b2d724a02a36c5e3087211a49f18b1d246e472a5e6c71d051608cca3648019f322f342608800adf7145c9d08544adf306a40e256f79be637d43b38d9eadeb0fe42dc94769bfb18c43c44009a36a176c40180092389189e2d886272b7d37ee36186c107cd369643084b50a2a145ca094d1b9bf637f43b38da49a2f034413f42e185c20b8c2824cef8bf618342144ced9a2e33bc3ac8cec9a2f1d843ae8d169a33346c67887671a314b462f09237087212c49688544830b0614a4156f38a4251a2b78c03129495bbe119961caddb1c2438a8b1cadd71c443918b1cadd31aac14953bf816e143424d92bb104620a48d987bd239a4efa564d3a11591259e21d80908a9b21144218805236a153404a47dd86d6259c0cb87dd10215b9e1b1925a8c5b1cdc929862d081216ac2ad84c907d90f1e21583c6adcb144c59a5373903e20149b98534a6c300049b04a758aea142c53a484da66e213445d5617858e585ab71c6d505d95b8622c847d0851488604e9220adbf229ca0d413da836064c28880b7027a1ec2b6ec685018655a2b6dc4590a3610a2b6cc48b28d130fe15082af045240a2614c3fb25a530966148c3f0ec63092614c7610ed630a29a6c22126995b5e67a81dd19493afe03385bd23b511be75f846eadab012c9f087af23895b4e3e295beada3013c588806ead9f02f4952540da81a4742ac2c0832b092ef6294875b17795286168868929415b361658dcaad970b7c85a56c986f6330a536c52d14da4e52b63c695063609f2b62c281156223e2b61c51d0ad15b06331866909455afe1a78e52ad7703e408e549b85921f0c40c91af02294fe6352949a94ab050417b410d821a4fe208dc0f90235100e07c8483019e134452a811a867b0cf420156298912036c0a180c4ac071a4c13f87fb0f42214c46284a30cd21c02af8d67f15b6186aaeec44726e9562e2499628aa1f11242238f3c8f8f176c22a87c69caf124c4c14e518e86395a713c27304ee562a341c2ab053e08a4a87427585560aa414f82ad2d7a389c728822b05560a7c13a80ab045109d6341867304ea09c40f681ef008e16a2568c46703522b42ae9c3f32c15224664d88910eba1d9c3b48dfa9a5b1d643ad8d2c9cef00e4a8b4e6184e209dcb014e51ad7a39dcae995f11cba0a7c155822904ea09c401f96bb03da543c2c7808d0462384caee8049044209c472896bf1cc13946138827700e201bc088802f01d23942b5fc7a70f5626f43f885f904ca0c6c1908bb2ad7b17b4afe56bb807e545ab5cc0a508e95ade2b3838702161d4433e84e69bcb0dbc07b879e995f5acc657852f1bc95ad62b18cc2ad6737d4b58c7591bed5a561d983af081e150c263547d98465a5461b46af83d6075c3578271261e51f4b5596af8dde2c72b56c37b0ea1305660a8c230a5230e2b53c6e7238d4a267af8fa102b23d22658ccb10ab232da3ecc0fb0aa2065c3ed87d910b22034267866905d936de01c96a6980f36dc6034ded88924a226ddc1591eb536de6db852f0a56371a6dbcdbb0a5a36da657cdf90a5637b2656c4492a252f0e22f84009773001c88e420d841a2ee4b568d0c977314bc2968cf8976f2f0c5dc852d0a522eda5e1ccaf196a14ac5e14bb9995a2ee2b56c52b19f951f6213947cad57109420f802aad53146428a80c4ad4f0894b4954d7820e031424484fca99f3f1c0ac8f56a7df1054213861c985f103c210861c879f10d41e74c2ba99e5a74a6b856e9783053c0834209882a103c1044bbd8da6154c1b993ee85db0dac17649398aa60dcca54487790ee15f249bc937127200aa5ddcbbb178230ba5ddcc2b177617245de4c2b8b9a173c6155485882e52125eacbfb187a0c4c5ea56a58eca1d6c61f4c0f8b863282605cc0f181537366128c1f0b9e2ee244bc8971b995a8e21e8614ad43072c342569fa17e056c7ad4cad995a14bc65a569d881a10442b7569b998a4362b4cd0df21b215e486a4c418ebe3102b4bcc25184e1d64614553580ce1184a9a56958eca30e2b49c1c903e13d76207841f0a7d0b7616e8f5cab43104cad044a78ab2129ab48c6bd0d7e1e12b47d68f2282436ab47c6f70dea456a603cc07182214a4604568d875e16a2b45c8750b8130c661b8c31177d49be2b68baf21b13d061d786010b51381635f837b290138061d885c2912f225c6e94c339c022cba16ec2dd1e82056c7a742dd82ae0b72607cbb50b9e303a5e0cc330b962f02700c5cf135d32e665c8e051c013076297852d1575305e1ba82f8975f2ebc60e8c170ab230a260ec5530aa230725d7cbab1752153c5d74bcf9f4a08b47c9420d97a22f5c2948bce81c7038c9374209841a0822b1cc20b013a58e21cac36307295a2645d935528415a1e2f58428ad0b144c0c08860a7d3014c9f491dcad07113ca1096550992108c94740f380a6113c07956818892208c8f191b5105e211c99b94210aa211c2938c68b0d8d0826104802a872b09648d59271072959fe372874ca87312f4a1c53878ca64e1a8e5c08908d2472ab3ec71b0a814dae209936aacf735741818da29bff1a0433d852499770ec4b3d4cb99bfe) (ReplayFast.packedGroup 6 0x25242e4895085db0dec3bd970d00f20c041978345068e05940dd8857038654fc3a786e50816235c176440b86f61dec3a786e52a7e5c3403c8301065e0d141a381650376215c205892d05d9102e3bd837b2e1a01e41a28301065e0d1c0b281bb10ae54fc3a7866d0dca1b6c3e985c708151f4e49382ec8db70dec3bd970d00f20c041978345068e05940dd885724a222c22e3c6950d1e332c61e440b85860dec3bd874f0da201e41808165032a4c32176d6e10cbd06561b489b882c30dec3bd970d00f20d140b281bb04d6070c0b0894116a62eac5f5887701ee0b0c5ee819500d602c408e87c10e723084318865e832b01e41a28161128221dc5ee8347184e0dec3bd970d17d61a540e18b5306020cbc0b281bb10ae09ac0ca953f0e9e1b94b70865d0c1608dc2148467016506561618bab0c6230840b1c7392619058603c81bb06f61dec0e18347068a0c04b868163018e03b40b08b6518b6321c16188d482c30dec3bd81c32e1a01e41a2816301da124c0638165068e0c041b581390b8e2e7c6ae8b07160603dc3ea87d30fb6203c0b08195032e0bb4229850b0db6102a3eac2c3153e04622e3c165027201e40b180c706025b8c40887d502bd159616194b682c7059403c834706020dec3bd970d0fe623740b185c71aa6379c16180c90d2a5b8ca5e827e82c7059446e813906f61decb86807906020cbc1a283470376215c0a781c3173e1b54b7188110faa15940478163125625ba2b2c8fd0ef60dec4cb8ca72a7e1b942a484290fba159407d8b9892df023c3058f688b8f059446e813900f20cbc1a281bb029e41143bd837b2e1a01e41808345068e05940dd832f029e23742e380f70272215c0648d5d144a1b54b7187dd102215243ea96ad2a7e058c33e866d0dca18d44cb84c725b2023c7b4892b8de63db22e3d57d0b8e150a46ec7f306f61decb86807906020d1c0dd81c316ca316c6438c790586032446ad4b70ff6488c08c80f918f613a4639487786f61decb86807906020cbc1a2834702ca06ec42b88768fe708ac1bd877b2e1a01e4180832f068a0d1c0b281bb10ae053c0e187350716124c2a087f312e62d9462d8c8701960b0ca5b87f511d2483c6298877ac7a1b9445847f384d604e43f98b77173e0344297904a8fe7032c8259047209e39342978d5d0eda0b0c34d88d504fe1fcc3fa82652e1e098242bc14f06f61dec0e1838b004e005420780e90a86215c3a7866d2d2a21dc47f897512862c2455d80cb02723074825487790ee23721b6c13906d921de2078543002a009c074814f133621dc4b748dd91b23e0c4978957127a0b0c65180cf156252da42bc40f0a86005401380e9029e09ac318863710ae23744cd894b11b23e0c497892b0d7208141b580f7058646e4651499b8a56416c4a3c0d10196239a46ec857002a009c07489471302246c46e896f0daa5a5478886a312f9251e00a802701d221dc4a5893d2d2a1a8c35689530b92251a43bc40f0a86005401380e90272411443b90a3122521de0648a3914421b54b4a8f110d4628d242bc26b11fe2bd44ba8a2712862c244ff80f70d7208141b582c301921c068dd94b68b8f182c3304165837601e41a38345065e0c041bd877b2e1a1c0443b81651a7e296c6348bfb1b12296413482c301ee0324a5b87f50ff6488c08a806b10ae19ec37386e51162347c39c8d830c62373c2e396e1042a1974aa88237016522c63bd86372a7e5b8432e860b262a093a42bd63d0e9e347c3188d830e731ae46f2416590ee0dec3bd8079068e0d1419783012e1a266c343866d0d461a843a8854902ca03dc39c8be51a8234ec69b852d0196215c69c84ef1a691ce607b8079068a0cbc3bd830129661ce20b2c6a30d0e31546338ba718d63194161852d019222c43fd87d502c9266e3bd96ca8e730b0c5fb8d710192266c39c48778ef601e4197837b03861c045c28b832e1a2dcc5af8345169e0d1c5c386950a5a2df427784f517022dfc07d855101a2215a380c37b0ef6070c03c8347068a0cbcb8687010ea2152443b94b316f921de18094b317ee21dc07b8c6290ef0b443f38d411a761a243b2852d10ee1b1a6f2c2051bc95c3e0fd8de48e0301e4197837b0ef65c3438082c505a22dca380c07906020cbc1a2834706f61decb8687011a762fe4633970f170552ce11992448e030c043808be517fa1d94a5888af136252ca380c6d12e2e2dcc5c3868f0eca14b438088c324b252c2b8bcf1118d63504b87c0f70fcf1a3c3f34f118eca14b4a50436d81ee1f7203cc37b0ef63844b86836d075201e437386e50dba19b40e081c3054a2cc4b87971708fa3c42b8bd71708f6197ab8bc429004e005407496950a0e11fc32f570f8dba1b94373866d0cfa18d4b87874708524984013801509ce03a4b4a8500ae27173c58745c78c62373c2e383b108be10a4b708f118c16197203cc37b0ef65c3470881c106da070c0dd874f2e1e18bc318875107520a8c1528b310d7e09d4b89860500f22c744cb952f2d4d01e63a888f12c7a1d3cb8786090c0a194c317863104ea1acc8ff93a50d7e4bc478885630a0a50ac8cc80b300f207cc01291e92e2b0b745dd4f1188ca15ac78884e9260a02cab89c77b2e2308e40578660ae1f023c3058238ae1b0b4c19f83a8ae171b0410982baae131914109864aae0f10d42d28618ae0b)) (q (ReplayFast.packedGroup 6 0xa766ef8d95053a3722176cdcb036e31da14ec29d0d1e1dac16594b1115e26c413e429d8ed60c0418b831906360c0c67b8c131bc235dc37194b1115e26c46ee8609037a2e541408dbd04ab14ec8fb4197863e065c6f0420781f25b120ccc6e31aed065e182831d1aee304c0a0c14106fe0cf20cac33914a905960f385cf1ba1033607d85510ed65b34165881b24b22164066415f8d42332a09dc3fd0e3104e60e081bb175d033626786650d8d023e1bd877b2e1a01e41808345038606ec04796c90ac6152406680c7027204ec5d48b45274e2e9209dc079068a1dec04796c90ac60dec373874f0c6204e431781c32e1a033407680c72c7a15240b2826b068e0c041b5813b16ae2d345a58b5516a21fdc10280fb0e0104ee09d86d502be2f640ca82d1059a2fc45d984f51321065607b81951409057e36a85650fea06549d38bda82772fcc9d38c1a82730dec3bd81c32e1a01e41a280cd01da031c04796c90a920d1c2b181bb02ca0c040af813b06d604e407b8255032e19a436a87db153e216426781190586356209dc77b2d9215242b1837b2e1a04ec63093a718fd04ee1bd877b2d921b9c3a786312c7a1524b8686d50276081c2e3829d18bd04ee36a96c90a92158c13582c3027615941b487f50332320463d86b9040a03e43cf4199ad9215242b193a71e220a7463e415f86f61dec0e1970d00f20d1406680ed018e023c373963d2d9215242b181bb02ca0d1c18082ed02be2d6c5b4836908160664a5b440b858a0b045b3898b16b1057e06680c70ef6023cb6485490ac605940e18079068e0c041b5813902be1f4447487d72dc6065c07d8b9a846f02ac76e411581563bb2066c37b00f2023c3bd96c90ac61b9c0dd963d0a920d141a3841123fe147c0b281c306025c3423d823700d602ac066811505da102c5b28b690a5a3d94a67876516ce3d3c0688b6309ea2d82205c1391eca102c5cc852d1735102e09c836b01f6095436a87d9173d0bb65ba8b5d01f60bb208ac115040e102c06584d302723d947b6857b1ec5134e6308c590daa3c4462f84f518ad102e2058139189e31841b48117297e1f02205cf65209e15ec824420798b6357409c80f708150456064811502760da406493a718fe15940ccd4bf0fe904ee9d38c50822b0b0c064836b027203dc0cb9393022903361bd877b011e1b9c3a786312c7a5b242a485630376059413581c300f20d1c1a283012e1a18bc31a8bd916962e8c5f18929124a2f7c5ed82c301ee0dac36a87dd274e4e8c09d80cd0f821f5c901879f0332134c100820728de46da31ac37b0ef6023c373874f0c6206ec0b281c300f20d1c1a283012e1a18d45d68bed186a2d5416186d5032a1fca31ac16506d201e41a2877b011e5b242b1837b0dce1d3c318862f037609ac0e1834706025c3410286350fa62d5c5a880fb0fee1f7c4068d328fef0dec3bd81c300f20d14b868b4d011e5b242b182c10fee2d1a3e9c7390fa60b345d987f7a9665bfa3f9c7c127451ce607b82c30e7118d65d48b45174a03e4a4e423788f60dec03c83a3011e1decb6486e70e9e18c40dd963d0c6a108c05982372c4d18be35c86bb183111f697f83ee88f71dec04796c90ac6070c23f850509fe0a7635196ca82c31aec14e885b09a5023e047925110ed023e3bd807906f65c34180832f068a0d1c0b281bb10ae023c0b181610746070c3f98635016611f423d87e72afa007c317896512fe236c064852d20b51f9eb328ca6803f007c00780e88c6b1dec1bd86bf04ea1b6c31a947a811f08dc057808f0cb918be0b1816502721fcc0b0837b0ef65c3403c8301065e0d141a381bb10ae053c1d181c31eca14ac29688b10fce18bc368825501ee03ec5cb84eb173518be35f82750ea21d3c31786350db615ac05984eb12765b823f3c77b037601e41a2832f029e05840b1816502723d94458852d06d60dec0e1834706025c343f38ba11ad203dc16180c904aa065c33194af0fb51f9e0b08163037601e41a2832f029e05941d1837b0ef6070c1a383012e1a1f9c09c8f650a5a14ac5cb836b0fb22e6c2748b928fcf04e47b288b10a5a0dac16880f70fee1f643f38d5910223472458c5771ed9204635f827503f2081415d8d6109ba373a3f9c16302c20dec3bd970d00f20c041978345068e05940dd8857029e070c05880ab28c2198431886350c16150c4cb87f3116204e47b2852d11aa2c9c5068205102123562bb8575217922c64bd897f11b61b54788481182723d942968b390fee24423f9c37b2d9619b43518751127615ac277896b0fab04e47b245c796ba3c4463042ed96ba0bb45bd440b8daa1f72176c6d504ab04e43ee416386f61decb86807906020cbc1a2834702ca06ec42b83a303860e2c17686310c6e18bc12a866d0ea2171c0b188d70815058e13a86bf0c6e18d436d8687011e18bc318826b05861f5405996e113de24640b189488fab18bc31b863104d601ac05896270c16265c4f7891912921f4e07b87398e721f0408e46dba616027a2e3c62f0c6e18c4496840badc2265c305962684ab0dec3bd970d00f20c041978345068e05940dd885705da18dc31882550816265c23e8660881706ec0b2826b06f61dec0e18079068e0d14180970d0716235c49689ef1232252416185c702c5023e043808f132d0956318877b0c0a182c4cb96cb04aa) (q (ReplayFast.packedGroup 6 0x3b5484a880da53a0ef234ed0732c6e41da24ec66304a2010c01c803f002a003c00685a50bf618343538601093a131c243848508521a744068f9f2c6e3e8a406c58f23fa208c417880d102211947dc48118b1e47f4411882f102250b42338f17230656fc8b448119022513c7dc48118b1e11ac2b6818f24fe06847b1480d989a3c9cb1b845b0fef3ebc7e5947f1e711a7600785fb002a183402186a70b4a198c24e84c7090e10a4249825103d6078c01f860f0c021bc42c7850b0fee313479387db08b656bc6e186c509f2065c160880d23fa1fcc415869d01922e42406cf311f4e3e749548f848fef142c24986f11b8615dc7df871d21aa05747cf87f3a77a47f224ec25103d6078c30786a70c02370c6dc849d0a561fcc160cd4d19ea32946ee8d8f058209743b1831706ce258413e47f3832e141c0df8c0c8c9b1b0400a800f0b3a17ec306864d08524e843efc51b28d11f5e28e94688cc7180433181e30fae56bc360870f0b3a5af43d18a81258d1f762bc8dc28fb7120422b845b28e91f6626b94688faf198c387871b04a200fc008859d0c021af43cd829f258e51a43d192f90366583c7bd47d38d7a56ba331c663007e3dba3e8c1bd0a011d566888d150ebe342238cc42908ba11e4059445d88ba118c2004663802200e4afd87d10eaa0acc38c86628fa31c3c2ce86a70d7a13d4a3492370f3f13bc24847558e4e00e4afd871b0cc60ea4153871983824b1a331c7270c1e180401f80390e3609440f1871921be198c3aa825d0f2b36ac6cf875f1b5d1d566888ceb0ed63422331c66319351c667c08ea5071e1c061108c988c7b0e3c675425184a20e7601c95fa84a30e7436e86bf03d6010c01c81e3007e0054007800d0b3a16942fd860d0c1e1a9c30094690c7a094426984190a421c0466189a9055e0e1cb19871913591cc601c803f0b4a3ea475583491f091cae01c803f1f8e3ac41a48f8a8e3300e401f83f701651c0638e871b0eea06348d18667861a3dc2269c42924c2116c20042518dba1afc021803f0022094456d93770eaa4ac438e871b2ad2134c0c6863f85ba30c231ec6bf2d4e5b6c5e18428873b17b4afe860d0c7a1b7435f81e30b3a17ec3538601073a51a231ec6dd0b3a17ec30686a70bda18f43a587432bfa199a31ec5fb0c1a078c2ce86a70c0218f4ad782518ee21e6c15082508c7b1afc00a800f0cf21934b538428873b1b7431e839d15b61d5426995ae8c7b010c01f8015001e18d431e871d0e361dc4ad7863f08521484334c18d05ba303231ec6dd0cce0abc15085c30f3656ba31ac00f001a11841f4848b25dd0d2638885fb0c1e18040f18221191a07ac2ce860d0d4e18d431e8349193209643318c91070a199a31ec015001e18f464c96cb197a19a4660837b0ccf199c9c446698ebe32ca333c015001e1afc3a796a7270518f6646838b04b20d4c648837d0cc61d3c31e93890a364862331ccc10ec632ca31ac06b2bf518be36186e12db1171e64e92af03e5134e15787450b811296a22919d0926163c52e8536840726f440f857b0de655d493c41ff840607fc3ca447b82d23efa205c6dd0d3e1dc4395439b8a9e231c90194a905364fc21cccdbb1f150e5629d929486ff033c2b24369846227b219ec6e30e610cee35085a88673283c3b38a0a85db53f4012812e853b1a2492d86c70536492202cc08b00b254620d6c51f08ce06b213fc0c9063209fc3fd89b1244620648d78118853303dc1b2879e8237120c08d8851094906c634487650d8d066616180c90d2a0c9c14c41978efe5b2a080c6a51aa21a8c6de869f1bc219b40808b95053a0c0418783271aee304c17d8c7703325b12080c6c90d4a35443518dbd0d3e37842798dc91b7e06c463b829710ba2bac0808d95057e0d9418d8197072d04063518dbd0d4a35440d88c770d3e37846e4852909e636fc3438199020203440df8c12836306c40dc8d9483631a8c6de82ed0d3e37843528d510d0e0afc18d8d170362304a176c4f31b7e120c34f8de11b9214a434387fb0f42214c46284a10d921a846e886a51aa21a7c6f081b91b2a0c6c0cb85930e050a763528d510d4237446f08693172a033c161827f0ff61e8442988c51b9214a408f96c10b261c120ccc0f701f62e542798dbe832f0b943cd8dc90ed237820b2c19719ee0a746a88ddf03b205946554197832e377c14e8d51033222dc5758d951b921dac16582ed063e0c746f089591825065e6ef829d1aa2066445b8aeb1b2a37243b582cb067232ac19d833d19ee09740cb919b18ed0cf619c8cab1bbe0a740b28d5086770ce46558dc91b2a377c14e8d51033222dc575876b05960e5c1cc836306c209746948d7719ee0ccc19d878921bd0ce66e48d95172a377c14e8d51033222dc57588b5244609c43b582cb05aa076467b8339072e599c1b18c771a521c1c282433985960c0418f81971bc231dc35580f7142e0a4a0cccd951b921dac16594151b7a0ce45ca86c70d1637440cc81e11955066616586c70d1637443448de10cce198c35882710d6a17346ee8dd70d8259042c38d2906c6096c8fa81e7073603e467b88171b7e23a424291ab03321a1219ccd95059637243b594151b7a039419c8cab02ca33dc2e78dd106020b2c36386630d1217346ee8de11bae0cdcb208d77072a34a219ccd9505961dac0f092711ba1) (ReplayFast.packedGroup 6 0x2aba468cafd16661d9459748c58dba2cdc3b08b2e916311fc533487794462652432c865060a0c244f2486593920c4c543485b90b627241858a1890b70c1418189c090af1b0415982b70d7e284a428c851075e0ec47c080ab0802215c4288661154d215e11a92f1139605a40bf81c121be299c182831f062e29145578a2f1439214e24d906490a3214405883b1015e433c42b885b10a63f4a42dceb926423ed242cc2212da9215e01880af1d71214e0588421082e0ec405480af1e7e3ed475c803124ca08847e886532da120660ab881890a30ebc8764827825a53ea40cc033277d204635385a8901b16c44a547f7a64a209a3f9c46701121474b434731845a43120f2c1d303ca00aa395c0f905a2276c36347199ec63d340ac8fb68ccf573c181831b17f9198e04585192ba919369d481168c5f060c21c870f0a8517ee1a492fa8a63010c145823302f62342269d4930c3d11e609684b902fa4b4222ec03129890e7699d9212869309dc061946885830a8c149946a84a3066ca7f402d89a6070401684d30efe1c74331804303c600fc30082510d8238f470e8e2b02ba30c2128c02d09a61dfc30085fb0cc60b041ce800f002a183422e847908521c74128804303c600fc2ce881905ba0d2222ec2c1007200fc00a800f0b4a17ec306871909a600e416085a508020e740168709001a106431783ef0d8251a4243845c89a70b04300860f0cc60e7401687090e3a09440f58043007e00443c6956f09ea13bca348491103206348fd8666893f126cb30445d8efe112e0e1850086932044618402d8896198c021803f002a003c2d285fb0c1a163c1ce802d08b2127c21493c71c7a3874716851f031e49fc70f402d8c021694298844b04a200fc0168fa30692116c22b94751f4e381c7ce43498d4e198c00a800f0c1a4e84398872c805b1a9c331845d0dc21cb4395845d083214c4021803f002a00b400785fb0c1a183c30086f10b1e0ef44118829105e47341a48b0b25c6126c7a8445d8a62112c160866304a200e401f8015005a003c2d285fb0c1a1804378858f0852134c65d845d28ea1fdc32687f28fef3f047e28e071f591fce1de8823105220bc8e68b0b0fed193699e8349889609440218039007e17ec306860106923a8479387f3101a3d2a1a4c531007200fc01686f1093605743268eb321b20d247c6464d8a1615dc4324531807e3e0224fc015001e17ec306849e889700fc2d2844b1f52169401f8f9f0c9a1bc4300860f0c1a169401f804303d6198c29848198dc25bca298cf491f463e84222850b0af2518c6ad8af715f6211440f937301a214c2225c64d0cc6010c01f802d0de2163c1de91e3108e112c40c8fb91f6e3d3428585770936219240ccad51f82205e22294dc88973f347df8f5708963f1a326c5a500720b04b5e8401001a117c26d864d07dd20461fb87f30b7d2036adf8f548fe7116c34ed709135a191231ac0fb2d89127eb6d8459274251a224ec49b0a161fca225c49b0a1615d443242c1858200e42d285ed2bfa127431a844b007e00b42c7849f1d560ef48f1884728c63aca24fc5ed058257f424e849f0c6a112c0f58043007e00b42d2860d0c1e180434e8fa31e923e742858575088a518c1d69365152a352c42280c926e51f6e2ba8dc28fa71b043e9449f801e17ec306860124c24f9424f469d8bda57f4016858f077a478c4239463117618d401f8e3f093e3eba31ac2510bf618043268816893b0b04225803f005a00342d286010b1e127431a8fa7077a478c42394631f96513c45d8fb28c6b4df4a4b8dc30aea3e8ca278f9c893b0b0401c803f005a16942c78eb7292e3aaa225c2c10cc600e40f1803f005a00342d286010b1e112c24e944f0c6a3c14a4b8f208c6b53a46528221294a446224ec58f28ea12748b99497228d12766e985b11f89112e2f682c12bfa198c1288039007e00b42ce85a50bf618042c7849d0b561b04326849f0b865c2423490e5077a208c417844b25ea3eb224ec645088252947d0444b9d823c3cb408f1c8583198c1288039005a16942fd86010b1e1274160844b0c8a191c220846908b608ec81791511e2a0ef44718ac488970b0424e8663007200b42d2860d0c02163c2d586c10fb63a6c8a88f150c9a0ef48be8823105e127c8b3844b28a5127e00785fb0c1a18d493086e128d10b0624e866304a207ac021803903c600b42d2860d0c1e18041608f2721f50b06353858f28ea56bc0cb82c122a23c148ae9147189a58dcadf85b12036456441b8dd71b861ee42a989a485831a741608f1522fe20348b342c1989a1204b1b844105823b0478795ad1e410b066e182c1093e0efc6dc8823098e12148da882f102245c4812885113492046adf93b52072462c2a889a48d3b41d48428ed309023c9c22d83bd20fe4a74848449d808616943068601093a1a7483984811e4e1f6c22d90712a1241ea34ec49d0d3a198c12881eb008600e40f1802d0b4a183430786a70c02163c4088c4d09023c9c3ed845b2b5e065c1de8dc30582208c24c91b5105e36e4263848510a220647678ebb28fe3b6240cc9a5103121462a885531b7d20667ee95bf1fc9204602190588d3b09440218039005a00342d285fb0c1a18042c7869d102239547689087077a513c326882320fa20bcadf9089102f1194322481189023c9cb1b845b2102)))) (q (q (ReplayFast.packedGroup 6 0xd3c1a881f50d4e47cc4628728941b2c1c5068850960f2c1c585cb33042e49145574b078e26085c399834f06a200a400a869f03ea24d61da968c8e27058c10b8851126a1c4c583895312861da43b1895712b61a7c36e8728960f058c49a8b0710a11c4e0b1893510a21c4c4a98b078ed6250a389c163126a2c0c10b8851076a0ecc35e89430ec6256c13a871308152c0e20f840f0a852b563af8b2e958b107c35196949563214400a802701d203c427c88d0952b00a400a8e7295030ddcacb4a25881e00545124a5d81ee5b124eac95712a61d944a149899312173c4ea499b876a0ec44cd4163842e0ebc1d8816315025c4454a8ab101562972558c1631502085c11c4a95876a0ec40b18a8112ca170c10b9711164202c48f0897b124a2c4c35096ca9503058c10b83af152a491433080af1502272a54ac163042e103c1d78015038227740488a81979e3e1252cc8dd140d0d1e58985f116650cfe6198b1282c7085c428841f081e0ebc00a8027076207040dd81c3029a296419f834701d2150c0b19289015e02ac3308a5d88022a9a0b1c41f129e250c4ab81630eb6256a52cc3af081e00540488f72934b269452c8b0d0eb22c2252cc75f0eca2d0a1b6c9751286293c1b688fe945f03dc0cc4a258382024250bc6a9098d284e1da83b10c66465a471c8e316861d8c58448b19162283659d876b161124ae210840f0466186a46ecd191fe9235e3b28a7291631d9c46b43398376027a10bc2171162237419c86090c0224ac4c549ef9542288c4cc498b876a00a400a83b1164a288c0f8492b91620ce4300860904ea085c210840f076a00a400a8023082e24ac2e7898b0d7e1b7490f96eb1ca607d24cdc6310b7d262e13a885112761d843af887715ea0ed41d886c10b865bac4b2c2a323bd24ee1da83b11656288c4dd4877876a0ec443b8a7a9257180413a8851076a0ec458786c10b7e170c31896eb05460abc58f83a90ec229da19cc8dd1162085c42883b5076224ac49d85bf0c620ce44b285cf16361d6458f4965934a214219cc3b1076a085c45888dd125624ec2df86330c0a170c3298631043221441d7898b12ca0ce44cd8cec92cb0ebc1d88401055e0a8c15a841f081e0ecc20b83a9026a06ec0e0856f0a86139c28086ad0a62131a49dc93b10a124ae46e88b1042e2144495893b964a2ca43b28af492570ed41d885bf076a0ec45118631136626dc3ac89ba91bb0ed401480150762241446e8a23121207ca488ca8715161d6c53948e38ed21d7458648dd916200a400a88dd0c12180453e81f091bb085c4288b2911ba2cac3ad8af491bb085c59488b10842103c46e8a7b02be023c30e48dd90a21da457a48b190a224ac10b83b507622c842e182ab05460abc48c88b114fe0ea4b7588d0842f085c46e896511c6085c49588dd12ca24942f68b1314fe24ecafe89109277108420781dd0c3524ae210841727c624ea488c421075e105c1d896eb122258b434e8b371256281a492c925165d259648c82df14fd237610b885112ca241446e94d312f62c4c30789b9966626be3b48afc92f7172c4d74965842e22c2471c5c9165d22c64588b2e91bb0b8c48c48b190a21dac57e45998d7e1b7458e4217842e23742cc8c2f14fa254443fc47f13211e8654185c914ed166610b88510c12238c46e8217116216644c889508b332594304821710a2166458d876915e1166646e921d0d0e259445881d90c1217b42c1859910fe1e844c88aaf143a0afcb6349658b56237411988b10cbe25ec0ec8217150629dc2c1896492f758b4708948492cb17b42108417243a1a1c351859910fe1e844b28b312c5a193a4b2ca1914ce29ac14084fb11dd22c611988dd10a2194c4bd8965071e22c453380b123c122c61ff91e11161238e2e48af10eca2c6a46ec2170052005446e85cb0b9a560458b48dd805200544d385c92b0226ca46ac029002a07c210bc60511aa187c300885111ba085c32f411b819e046a46ec47f0c5e26dc4d98765134518be2e68aaa842f168c30285ab11aa187c47e860104ea21441d78029076600744719485042e1afca34862f11ba0ce44cdc257218118be3a4874707660ed490c86bf0ca6534c13a841f081e0ebc00a801d05a638140e183a904a2070445f85310c5e024405993d91372266a4f0c529128526e6b818f491f463d7c8d88fa091c7235430294d30c3e1804428863711c60b4caa4832d1371238e46e85cd1676238c59f49b9875e008c00e80271cce1aba46ac6010c0a2144a4989610ca6168c0f089b913220ed41d9921911aa276e70889d983820d6a4dcc8511322262a4d2cb3b167e1d6c580499b875e0ec48704991875e0ec403f840093172aac5578759156525fe1d783b11d0a16c47494339867227c24bdc3af0762447c2d8911492e725cc4f048dd91ba26da4b9cb3b063e2a0a4b7c3af076225ae7ce85b11f4d25961d783b1227616c489f4961875e0ec487085b121d5187e01480150c3d254654e85c91555252653e89ae92770ec41da85bf075e3a1474985b1164124b6a4981ec925718948754929965e2c84492c5cd135d2466210840f0f3642d435086148ce70a7c33990b49223108420783b50046105c90f86dd213523f64f089d90b9a2622471c75d150523764ca87671365236e5948b3b0b9a26da46bc769160123565338aab0ece) (q (ReplayFast.packedGroup 6 0x6645628027065e1f5418082810052005400e87f50bda203c468892f126624f434a86d50a521c1449b88c309f627cc1bf88d891a314b4468808f1565234627d821720b5203e140808f16191fd630f82df076a00a400a83b103e6288c3308659016208a4105808f29091f5620f840f0e5f060c2a1436d838206641b6890506b50db60df892c81a306641b6819905be0ea420f840f068a5c342a18ab1158a0b7c0b196cb12321a844a780d1162630742c9908e86db24144964313883e103c00a802701de14f40c641b98372248c18a89c483730ca41898932833321440cc87650ffa29cc42881990eca107c013856502aa2694468837b011e06ec0e189d112ea053447f83290372293c13586d506d65b8c1b6880f0a921f84a9f8dcf0c6e2bd410289fe8acb07044a141bf86ea0b4c19683a883330a043fe8a83167e0dec0cc82d32e1a0ea4512834112a6009c20f832d02a2296c20781bb1602150c4be852d0fa9066651a87fd15060664193872e83331ff45418a35033206fc487856501921cbe0e08952837f1ff40e18a8283730dec39741998ffa2a0c1408b3f06f6107c01387f511d2066448781b9037e25f40a689532dc61cbc52d419985022cfc1d8819901ee03e44be96b715c906663fe8a83146a07040cc89528503214439a82811349235e210841f05660dd4b57489d936e19ae2e78b1a850321441408b330eb62bf2140c2810cd613ec27a891309de2c244828acf15d228e42a780f9019e0b0c548889c8cd72abc140c61f10a21d6c57886d310a21d6c35b81630d2219ac27d84f511fe13bc4828abb15ae0a04513466b90a21d6c54c4281890609a42c8866b05011ff6428838b11ae1cd43fe48d79616235c471861f1665238e42889b911ae2d0c4cd8b290d72241451c8269057e2abc27a8acf11c6487427784fb0cda2ba44898d0301f2283c47c8363040a46e2471cb1b0b9626da46bc8510ed22c2c46b88e3137258f4336921d1221235e58588d710a21da41da83b111c627fcb5b836315ae1aec4a38905243a288c51386a315ea09a415f8abb040a2a6427d88ff01f251424a3c8511372244447148d7961621443b488e3137227fc4ba88d712232444578861f918a187a488c9a31336172c57a48d786c621443b483b50762241490e8a23144e1a8c57a8269057e2aec35c8205153213ec47f939701ee46ea30fd4930c3d2316302833a8a5f0ed41d889ee842f251c51080c911ed034656380d11461058e42881630a5e085c3fec8e31221085e462852f0ffa058c10b885100520054389926b067607ca389ca0d14fd17c67a48f9302ae3d7a297c7fd120a1ff42f88155002a009c2978545a98603c2297c16311ae151450c8a870ffa17c40aa821710a20ed41d783b316065a3c1ab92190d4629ac297871291af1ff434f86738ce616622a2c7fd0be2055410b841f081e0ebc00a8027118a235c27c854501e225242f88155002a231401387fd11ae13e40788a39159e03445a248d791ae17c40aa88c5002a009c0748b03042e0ebc4a4d0e910a21bcc2f88321075e41d45a3914091af17c40aa88c5002a009c0748913147203245a248c5920a1ff2458d48327f11ff642888d71162235c2f887fd118a21423fec8d716962c9c3fe894904e21aac2cc4b279616235e0b188511506235c0b18a83169609d42cc86a714ee173c2e488768ffb17c40aa8015004e1ff45934b4b82c62144583cb072059235e46b8a868ffb058c42882710d5616643fe82710d5616645834b2781e212e42f88155002a009c07886a902c6085c42887290dba2c1c3fec7fd14e5252642883b5075e0ecc3b089490d52131c58386bf0dba09d43d149498be2085c5938733168a25245a3c5f102aa107c0138b4702a24adc4c64b47875e43940ac909c968b0ebc82a4b278be205547ae494995a6034451e48c582aa107c20783af002a009c5838b010d7e1b7413a8b1d0d521aac29f80f1159628d4295871381a241d22f8c217075e21444a485f1076a16a43538b448be317c4014801503ea23143898217083e2c9c29d8351273608e2593c949168d2c2e4588850935f0ed41d794468be321444a482170e2617c45a588b09293085c01480151292560419dc3b5075e0cea4a4c851164e17c410c8949135e2c2a593c8c5083e103c9358b26925b00a400a892d03e92d2e428834f0d56489c5834b4790a22d1645885f096732bf43b58b2e960f2c1c586876116012c1e3b58763167d283659b876315f91ff63af8a8a8be31c4c0148a0d002a1ff4a8e816314ee231410b841f081e0ebc87485f103ea0d445838a83164f4874351853c8be30d3c1a58a870be227223fec163141a29dc10b83af164e2a1c87485f113921ff45418b0703b2173c4ca4b0794ee0ed40148015076207cc5118b068ffb2c9c50688c5083e103c01480150a7a1a8c3fe921d03e52c9e506816314e629fc0b18a77005200545938a8314fa5602593c16310a21d7c545899b160f172453d4a0d918a085c1da83af1022085c1d7841f081e0ed48f6853c918b1c4c0b18217075e00a400a88c5141a2a1c399834f06a207d48f98a7e941b2834428816311ae2a0a506c3af042e0ed419d8851042e0ebc87486f32d1e2414014801503ea08c47d048c5918a214410b83af21d21bcc87248c58e26085c42883af005200545838a0d0e66) (ReplayFast.packedGroup 6 0x235e50c898f04b627aa467c8cf125e0c1c50a48cf86320c0c499410b87660ec428081c50216539427348cb8d7e1b74066899104ea2a5458e48778c121982339c69f0ee219ca1b2c36506c6258a39cc8ef143227c453d896904d21ce240dc9130636239a407c41f082e1d042b446af8d7a10842078029002a008c00e80270c364b840f68777066a1aba13cc80f150e09e450c480f901e28e418b89e4901f0c7c4e0473d8552235a345c9af29a518be4ce8a6b04b627e215cc3b507660ab415c870c8aa71a9c5a6452f95aa2cda27ccb170f1a2142253c4a7161a25244c244a7894e25d42a78970894f154c2ac8ad687270ed41d98b4a84f309e419289c086e7288c590434b874a1e3a0cac41f03290c7612c8393232506c635f89c90dd2079c4e241958d5a5a520a0c34b28650396353859881c309d407240cd954e09d41b980cd01c203963bb8b0b0ff903861b98aa7019a299c54c8aab0ed60b2c4288773155e03840a081b1116e2bac0ca896d1b960c0418d80e5143906561b98aa7019a06dc070414195562abc53382cb15321dac5478529282a22d443c8a9907660ec42be8549286d03862838a6715322aac3b588510ee62abc1da83b301c20c6c1848a1d148a1ac490c40e195322aac533876b10a21dcc557938f2dce25b491089f4819b09d45338a99076a0ebc559876306ce21440ca8aab0f120b2c07080cd11e6141c35483971036551c92c96ed13be1a2c2d48a9c819b2a645598141151e13b454980cd036e25b20a0c2cb0ec6505445b8aeb1ba9038654c8ab3032a2aac165876304ea107c1d98417076213e40708a8f282a22b4901831d12b228741818a45028215bc4b68103094e2a4a18ec301083e103c0148015003a009c49b853f06320c741838a1d139629143558609067903861808029002a007401380e101ca24dc18c8a1c89f30ed401480150766007401385070d52551c34286e3148a0c0c1838a1d0a7624da0cac76310a200a400a801d004e1df455784f906020c7c190831b0612272c49b8a1d148a4fe40738a8f177a06544b644f98ec621443be8aaf0a5e233c57588cb10e21b4c8d68a8f272a0b2427c88f28a5f52ac47c85490a9e25b44f98a9286e70dcc29781c304ea1664354869f0a0d14be1b98a9915662a9c3c088510ebe065c5554373955e1a541b9877915561a243ab852f038623cc4ef88ad11d2107c0148015003a009c0dd81c112da24dc0a6880f23462912297caaf074a1a521b9caaf0d2a0dcc4cc862f0a5e2a82317c62f155e1a5443b8ab315322a4c2a78aaf0da61a543ab8aab0f0a0b3c50981b113ea22b41b8958c8c5f2abc55986d30d2a1d5c54c862f154221dc5558785059e284c0d889f5115a0dc4463873d11f215244f9896c90ef1e0c572462f955e1a54297c62f0f062a9a1b9caaf15661b4c34a87571532086416d8aa704ea1e0c2978aab0d120dcc43b88ad118e26e447c89f50e0e25b243bc9df038623ca1b9caab0d2a1d5c549854f06e6233492c94b112a2078450e43738da61a543ab89b906e651244fa896d0c4258e21b9c3730ab252a23d0ca830f4229dc2e78876969b0ed47a04b4b84e22d1e3558684968b0c5c4e24b398d7a56d2597c6dd0d3e4ab2593cacb1586172455f4a218a9e2b82346d4b10d8e1a34510453b81ce14ea58bcb3914fd2c56537854f15152c3e00a8027127a03ac16e4a3b875e00541d980271476131a56acad515f92c2e34f859881c30384354853a96070c2c86c453b875e0ecc29d84c695e30ed41d98929067e1b0457286a724612b961da83b1147a16fa312cb370c4a2c82562c2b705565bb24d8ca352d8a243a4d3cb170b9a2c3a4a3c995136e26cc4f782cb0b921b1c4d388af135e26c44c7894704f9283e5078a1316512ac62a485530a9e26044f98ae8952326cc2e489a695131084207861503ce186a531c007201d1a3e0038f84858b1a3c1624947928e26da51ec421002a008c00e8417004e0ec4b8497010c8927261da83b304e257224e0c9c906362702513c6bd0d7e1e1a512cb2f164217245894a0d876a380248cd0c504823fe2332d1b91231133e07c87c10f92480c45b84cf0cca277a4cfc2a528850b16162899f296127fe34a875716022b2c51a8529057e0c6cb0149f387660ec408584e693df0ed41d786870d121a442d48b1693bf0b4436349d185a20b2454148738d2a1d5c5398a6b0a520e6c439857c937318949cf49a5934a29bc5728ccd14952696b5d88ef11d6333448749a38ffa0ecc1d8810b2a0a139a3fec7fd0d2a2a1a140c69505022d0a1a3c34713b925262a88aec928f263c18d89949273108c4ef48d786f6235a1cdc75b073524b621e8b1492470ff4a1c491985a25302488c31f19fd23e63ad893891c71184b7a48d188ae5622407c3152dc51fd622d93868fab10b454441978d3e065a382c4611d7d1a5637880d08a8b09c4b09450faade52221e1c06328c90dfe227965486db1044a7b405f80c2017a1a2c4510a1d0cbe1d69542840f1ab41e14199876a0ec451140d1833224143fe819901a2081c27d8a66840f2864477832f14d6299c277820714dd0cbe27a8a6681a30664140841f0766105c1d880d105620aa41bd837906ea235c1cf8b0d14c626142b786a509ce28f4576830f2cad03460cc82df0752005401380d106da0d14b868545068a))) (q (ReplayFast.packedGroup 6 0x195cab54195875e0ed48f685ed0d5a124c2c780e501a21ff43ab8029002a0ecc1d880cd09ee264420084f509d201ac3c4878f04ea1afc4cd92190ca2181458e81ed0da21d0441c819501ce131c29381b905a206c452088eb14b60c7ca5042d181ca03443fe875710ca1c0c4618a9f05a11a5607280d10ffa1d5c34489df0d8e0b2c47742d1934a27444878ccd11dd06e607288da832b039406883590772478c423847321aa06e44328a5e81a307041d783b10e261a540ca8783019a11fc20080d109d213dc3bd80e5083e103c2a182d0899f1a2439542d1883e105c2b4806b0eae009c0dd83a50156129c0a6969b127e254c46c82d1099e5aea0cac1c101a2033427b80e5076a0ebc00a80270ee606540748a8923d91dce066858309ea0342389c0d101ca1c4c59d873d89ea0332389c0e501a2033437c847f132226dc389866b08fe264420f840f076a0ebc01480150766105c1d891ed0c0a1ab4200873d098e13a4a7e932903da039c1d4895701221dec0dd92730ad2129cb4d471381a2107c072840f0a862ae406686f908fe26444db83b5075e12dc2e78b1b0b521814a6946f981ca2cca36cc93d042e2364067892e8ce71404a7289f28a571a2c2c142b984161922140c281159e255c2958b08850330744f0893c81a3039420f840f002a009c0e181c10a7a03ac06883a50d2a2b3c48989571612032c295905a81a3070420f80270376053400a81c301d60394207853d05020344066861f05ba2754428877b129d03460e0841f004e06ec0a691a3002a070c075877927f2034415c461f875e0ec405789588573107c013814d081e14f4567895714be2c244c0925d14710a0606683af07620ae4140856580fa1002140c2b901ca107c207853d075e005401383b1038203ac200825585020e2c20f802701560e940e081bb029a0b74587856504aa3e0a2f0c6bd0842107c00a802704e21a9458e86ef065a4fe40e080ea8573039420f840f0a7a0a0420f8015004e02bc0e183a5038206ec075814d05ba2c3c48d894304ab256c5de895681cb0ae412a80cd08fe03942058583876a0ec45128a23067d102e1da83af10210ae60cb867305722144389825507ff11fc06642b985721af40728255076a0ecc3be870d081e105c24083af002a0ffc34142b98a761a7c0728255081e105c20582b90efa120449a84f509de13ec59b8ae50d6e2bf452b8b13158e242c5708b2104d61b6434b858301f2153c920452f883e105c2b490d915fa288459b42b981ca2144205871324d6187c15c8029002a07ca15cc0e50e66005401386f927f1039615c86730a5e214415c86bf04aa033423f8b1706f609d407296eb15c60cfa297c2b90d7e095420784170ee61dc456296ed09020ffc00a8027003a008c1d89701053e08a449442b984aa103c00a84170572195c3848481158a14bc473829f07fe13d427d895f0bc223a4a8b452f84aa0ae432b8ac5081e105c2408ae511965bb414f852e91972b94207841709020a9c297c92909f301fc11442b984aa214415c80cd08fe14ba15cc85104aa033423f896284ab00a400a88cb12d209544288b070e2649ac30f958084ab25a412a956f057217b4afe96ec8573232c4b4825509f20334499807f0d3e0ae40148015126a07cc0a081f092a306cc2538fcb1e723e349548fae8a7709cc37188e684ab0ae40668029002a26442a9951d019a0ebc1d884010572232c20f841704aa06cc2b74255819a254400388cb002a0ecc011801d004e0ec412a853b09ce0ac415a97010cb6092ca42496d934e173c2e58b248a770ae446581b3094d095606689510efa4364066807d0aa625a415c80150766008c00e80270762095428084e7056a5c0400388cb0842105c29d823b0c9e196a29dc0cd13220ae4014801503e202347dc8fc92c7e3ce212ac6a90a760954371943310b525a60e082b892c7065c38942b9875e0ec406682b912b302ac20042b9819a0ae47ae84f5057221dc06688cb083e103c13a895910a22cd406688cb12b2214403f8f5d0d5200a400a802725fa258c15388e92dd207ca4acc959160d258e210840f076a008c20b921f163a1c2c42892450a5d25663ab852f04ea4914210840f076a008c20b921f0e4e252615382b3075121de49980cc8573232c06682b910a221dc0e184fb160d21de06683af0762100406688cb057225244ac81c510a200a400a807f032e14bc5a6887703e12566428841f075e105c01383b103762c1c13a90b511ce13bc20082a505421b8c2b480a702a206ba4a4c8cb0572214420f84170d3e2c1c0dd856f1196214434f852f160e1aa41d983b10a02139c15282b107521c8c33042b9819a264454a89490f0203344a8893300fa07140038275083e0ed41d98417004e256415c870d0566287c0d78151066e28ec59c4959929203344a88b4d132200a400a909292a32644014801513f52526465841f082e25444a485ed0e121c744ac84f9037615bc13a96ed0d86129cb4d894e92b357f44734951883e009c0828151029a1b8c0dd88e709f125264a780cd2c4601fc03e88cb15ca03341d783b5002a0ecc01389290d7a1a7c27a85a901d62c4c16e85932bfa1c3249bc5cf163d24ce1d783b1080123ce82390bf02b6419a474c6a7076a0ebc01480150b521c7430792e091cf1af434f8b1c90b7216c5208b451429) (q (ReplayFast.packedGroup 6 0x1d5c20f840f0762112c1c5877b15ea2cac0e0894b0a8614b48a391511d0e110c239884b10861fc4417826107ae1b1c0fd837100aa4ce2225c1f908160bec066887f135611fc53d825b1406112c31b865a889703443c4816288170bec0fc8b25019a21fc4d585532e250ffe066887f00520054115832903e10dce21084170c8a03441d780e521d50bee17d852b03f20ed41d8837285f70ecc1d882fb15ca03440b183b50b7e1d0c00a8027003a008cb8082b509ce0aac1d781990b062bc48f6844b0f1d0bee512826b83ba24a20fcc1f901a20ebc20590e883f30bec0fc85ab019a09ac43f860511f909ae17d83ff04d515f60668015004e13c607884f701d1128e210840f0d521ab430a4217842e1b62205c40b05f603342a980d102c617b41d783b523da009c4d78015076211fc200807d01de128c43f8757128e173459d8a83146a2b2c48780cf13fd128e0688163083e103c06683af076211fc29e840100fa1dec12a440b85f607e44ee83ff83ba24921cdc9b704b62a1a1cbc9bb04b62a2a1b2c0d1075e3e9a0fcc1f905f716ac0668a2512da21fc54841f983f20bec207822b01a2058c06693fd0c3e25ba17dc2fb0432154c4924329819a21fc345432381a2058c38e83af1cfe3a04b7642fb8456033406881630eae0ebc1d881f904d609d423f887f0aa6194420089b7136625fc03e868911c2277c45788710bda03440b18757076651a436886ff063e0ca44ca81c1123d09ae06881630842103c1da83af0766105c492861b0d4e1c740f0826b27c628f4b7687752432216c73f426b81a2058c56280cd12fe5bb414f84f883f308ac2d580cd01a2058c210841708161a2c43f807f0f1e0b6c114820b0c9225820dcc6c91639042e4d98a0b04b62a0a072c625140d038606881630e7e28f2068c10b01a201fc06640d1819a042c07080e501a21ff43c7893309ea13bc19183b50f160ecc364921908da13ec3ab8365158e14a448582fb0592257c2c081f915c206e452b887d0d7603e4135880886cb038437c432381c22bf2189c5752b4d0bee07080d114fd06e61da83b306ce0d8459b921914ad06c69aa83d68217039406887fd01c2289c08583b507621e3c3c586c901ea170c2df82ab0e7e2c7207acb1312f62c82070c0f50e7a06e406880f501c21af413a810b01ca1ff43ab86c9163a1b4417d831303622b4c55f899d159e29ac49e8691058e0e5a0d8c0d103620bec18980270222005407580e50ffa03d414082750d7a03343648b1d0da2107c070841709de15a4207853d0eae0d94349832314de2bb449f82c9072f0c8453643659686255c55880cb21190c8e18982fb04ea03d435e80e501a21ff41ff80cd075e0ec43648b1d0da2100403584ef036203843ab832315162c54439432385925aec3e087c3073621c44ad832123590c4e07280d10ffa03d417d8281075e0ec41ff80cd080201ac27781b10eae29cc55d8b0915ae250c34984830642032c25189e729350bee06680f509de034420f80e1082e15a40d984a70c3e3dea0dcc87f019906c607280d10ffa03d4070810b0eae033427d84ef09ea244c47f8917120623ec47b86930a520e6c36988bd0b261bf207ac10b075e0ec4066847f1322100403e81b901a2042c3d080cd08fe264406880e50ffa1e244cd80f5019a042c0d884e9164d06c606889d1019a0ebc1d8840100d601f40d880e50ffa1e2417d810b06450bee07280d10ffa1d5c34a829d116a0c04184832124465aec9d18a4b127e25c437482fa8363042c07281b081eb03341d783b1080201f406880e50ffa1e2424986730a0201ac08587570626274407a88b509e20c8e4b689b281eb21e491180e501a21ff43ab83b30762047408b80f501ee126c27389750a9215f2189c0cd075e0ec4200807d021606e648789030b9e23820d8c9b70cd62cea0cac47326c24eda085c0e501a21ff41d783b30762065406681b1037209d423f810b080201f459c87890e861d04a34865a837306c407280d10f1e1ff2085c0cd075e0ec423f840100fa01ac4c880e501a21ff40d881950052005408585ed0b461944302831328ea07b447e86d101ca03443fe8757076a0ecc1d887890a0219cc90c84e703720a9499383230d121a5445788710dfe219418f8a408647039406887fd0eae2c045658a831366243c4b9832306ca585a085c10b019a0ebc1d8847f080201f403580e501a21ff40d881950eae0ecc32d89af03661e242808a1b1336139c39c836501ea2de41cb868d13622b2a1cbc0e501a21ff43ab88b5116e488c575811d10360e5a189c27507662ce4a34410b819a0ebc1d8847f080201f40d8819501ca03443fe810b0f1106c606680e501a21ff40ca841f081e14f42c78015082e009c1d886c9126a13ec27783130362038432885691072195c075828125e23edc7a780332949195e07280d1036203843fe86c90762033449a83131322231427783af08021b343578179083e105c2b480e501a21ff432883b1014e25420d8c0cd09f6039406887fd0d9224d40ca841f081e14f421083b50766009c3c5892b0362186a189c0cd09f6039406887fd0d9224d40ca841f081e14f421083b50766009c23f8bf50f1624ac0d8c23503ce48640d882d1862606cc0a941b1804e0054077841f02a20b744a74195875e0ed48f680e501a21ff420b81952c8a) (ReplayFast.packedGroup 6 0x58c20f840f076a0ebc1d983b109ea1b24277853d14d629cc3c58a6f090614a490c86bb0942451c7448e871482213c58e86d5113e03842d785bf14f501f602a80cd01a2058c20f840f075e105c3c1877714e62a1c27a84ef0a7a29ac58a85690a524562011c05509f6033200ec055019a007416382c9004621fc27d890a8047015406684fb11c100761c58055019a03440b183af003a1dc43be802315ca28f403e80c91d2101f600e838b00fa03440b180550a761df43b886bd019a0ed41d996ed0e1a13bc07281d90a5e50cc46740e580aa03440b187710efa2b941c5802301e9032607a80e500fe501203ec05501a2058c3b8877d15ca008c0668029002a07c403f940506e5008e02a869f0a761af40688163126a1c24191860f0726216a00ec0550d7a033406881630842107c20783b5075e0ec400e82710d4a2c7401187770dde13d429e807d21d219442df8027804e0a2c19a948305e60a041b29289101a451a013c41f00aa033427784f509f6108413886bd0d4a2c743778015004e4fe4075841f082e15a406883af14aa129c873407d80aa033427d84f510fe005401385ed0676235419993f9028203aa011c01d04e2015435e86a5163a1b441c580cd01a2058c1da83b309de1e2c40780e12432033402a84f509de008c35d83b5076216fc20f840f0a7a03441d7807d22ba4534747916309961334064857522aa02bc7d340c995ea293c2da85af03ed01f6066805509ea13bc01186bb076a0ec42df841f081e14f427d80d1075e2c842d885ad0b663a0c8a4914700fa293c47f8abb06c203e4a85407d81a20ebc1d88575228a02bc4b74023876a0ec42df841f081e14f406883af15d22adc56b8add0a52451c2d8915c803b00740648055019a13bc570401d8716015406680d102c60ebc1d8802300d6100423f84f509f61b2403e805501a2058c1d783b1019a01ac364840108fe24ac49a801d015203d406683af0762100402a847f003a03442108417280a192452c407d876a0ecc06881630f164864210840f00fa186c13c8935068e436a03ec0cf004e107c04682d0804701540668029002a008c43f807d29a5033e013801501de107c207853d01a20ebc08540c9819a21fca6980cd00aa21fc014801500fb23140f9402380aa033427a84fb01a2242c518811b158d007602a86bd01a2058c1da80150046007401383b115ca5c042df82ab0e7e06e202ac07d00aa032406881630f1e266c3c4407d80aa03240fc80cd01a2058c3ab83af07622c945948a7b0d120b2c3c7847f08021b1c035807d116a241c91193a32d7625e44d18adc80ab032402a81f90646033c53d811d04e209cc516830314a504760fc80cf15ea015406881630e2a107c1d784172dda16643618a1f16562b742a78e8a819f01540688163158a2832064c05501a2058c1d880c90f022b140678199135a0cfa067c0d102c603243c081f91641032602a80d102c6108420780c90ef6186c30a826b0192103c02a80d102c61dec54486bf083e0ed41d780150046007401383b10b7e5c0439f82ab163a128c29e81c1050215f483a81c3042d032606683af076204742b2805501a2058c1da83b1019216fc3288ae48193047c06781f9120e28b406481c11295047e1d8805503f203440b18757076a2a2432885bf164a2ca4595890715ea1a244ef88ad118e23e40dd8978819f01540fc80d102c61d5c1da83b1019e2a2432885bf04aa2c94594890715862bd434489df1552047a067c0cf04ab047402a81f9019a03440b18757076a0ebc1d8840100d613a43c286510b7e2c945948907099e2b72067c015004e03bc08e80cf10ed047606680d102c611fc3c240cf883e103c29e825480ab033420f840f076a0ebc00a802707620bec23f80550802266c03e8329023a154c0f391ed01de14f412a80ce8217085c1409074819f0ebc17d80cd00aa04741da91ed0652079c2a981f908fe21fc06883b10802058c2df826100fa18844cd8a130eae042c46b862f29620b1445680cf118e244c14a88e4823b0ecc17d827500aa1b040688163076a04743868329019a0ebc1d8847f080202ac11c411d83f20bec066847f10fe0ebc1d8840104c2047414d839b141d0a6e08581f905f6033423f887f01a20ebc1d880550802058c1da85bf04c218844cd8a130eae27bc14d88cd24b21b1c16587a0853703440b18757052a28444f8836727310a5606881630eae0e5c369939e821707e417d80cd08fe21fc1d783b100aa10041308a130215047606683af07620bec23f8055080201f403580d102c60ed42df86211336284c43f8757023a26cc59d890f167e282c16686d3273e233454f93a3037625f208ec2fb019a21fc44e80cd075e0ec417d847f080201f4068816310fe1d5c344811d0d8e277c16788e0823b0bec02a8a13019a0ec40fc847f075e10041da85bf00fa01ac310899b023a24dc49d411d916a488c45688c701a2058c3ab86d327324e7c14a829b023a2392194c2fb00aa0054013801d019a008c1d8970103f221fc1b883291312262a1b8c0cd10fe005411583292d25098606883af0762445488b844304c211ca02ac0d1075e0bec066847f03f20ec402a9115222e110c9bc84731dee0986421882f0a8e40140508f8480ab07e4592840b16521a2417d83ff019a21fc4d582cf0d6a03441d7847f02c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4bc40aa817f014602ac064828110a63b1a140c44310a6143475d8ecd05320a041678ed51db20a6c76d42618122416a0c2c0b700620614b408193279a032c6f6418580a60d1a048c0912ce6024413081851cba430472f880084c302441f5826126d208ac8f343eb84c206141f590b30122028c0c283eb201a110c99891350d1b500ca0d426181560982312c193109909867718185812259cc31281850122028c1308ff48c4b189402781850122110c45d938d108646d44179337276a063c26482610126427446e941b2472439a130c12d04c1189631280ab0d17028c75e4625888611cc421882f284213248da9337031e014c9c68241030a024405586251dba19969618eee8c4b567c91c8f0a869b58041a6955c843b00c4027844311764d749db94a51086211c10e8697105e1ea49da9431281506169a780ab0122061c21d81850c4a146405d87f68c4b02441f583b708da173476e859980a60a0477988bb108646d44179337258650840c78eef099248e21f5c091030e4bc2064cecb217e206476f4091814603240488ffa8193024406480a31fe10326312809107d6028c21b92972a3610dc0c28ad90b1e22ec42387a9108620bc42587970fe2031c221817913da032411590db1c92392c762822126f24ed4132825f00e2175c2da8363071a03e433243eb81463fd2064c8bb108a26f442587970fe227b411585f90df63af411085d704ca5b9c12f40a181423fd2048c1790122431c312809121ca27b41158053018e22ec426938d2d12212c42380fb1ce239bc11e87f10f5202ac3458eec812302ac2f0862502f2024421b8ad906d227b42c7822b019222ec426937f108a212c1b789bd0fe21e5c2fc86fb217e3b9411085d724b60992064c1790c4a178404889ed0456014c9bd80c70886032489c8473088611b41d68845108646d441791b70a8e08ec2d583eb226a2af4b13859921650fae02992c307d6429a064c8bb2d124dfc4258843108e1aec11e87f1236a1ea47788e75266e088407d86888123430445d88470f52210c42587f100a603242da85ab26fe08ecb4486bb109a03ec0c7817926f611b48758ee7044201c40888091081a104c96f864f0cc21dec0e240919cc605e401e80c7012208ac339468b84421a260388673819a0992312c0ab0c4919aea9d8eec8c4b1784312934f08da195e0038ebc8c5f55349a046258bc24d3c23683b707a210042218473108a5a2441284c91de2164c1dc8493025a13fa137c46504dd187e14d85830e5917860bc92f08b9b3af40038ee68b7f1becaba8afe8b0711942c145b38a3a0e4a2d8c2571a4116b611994b48b33176426745838a3a17ac1c945819eb62a147a2457d8bc64afa2b2c4e709fd154e38d969129c1153e02c82ba8a8b163c72b43af8bb20eba29dc0071ffd0f4e35c86bb07a50ed605d9325076914be23293e5143d14b6008934a8a57119420584fb88ca4f8c8e38392899f02149a843d987fa1d0c459969d0a3a146c98341e5831e08ec1ec4015802a079202cc01500b1133600a87f28997005467744a7802a5bea251c0150fcd128600a8ac882130054084410d802a043207ec01501f9038e00a80e288ff00548e5444b802a4bda214c0150a89108600a95f2883f00549874417802a4b6a207c0151485102e00a93a087ff00549c243b5802a4c4a1d9c01526850ec600a9302875f00548e1439b802a265a1cbc015233d0e4e00a842886e700548c8402b802a00aa1b8d583014a57721b6c3fd25a507de00a861d274207da1b3c0372b350d96060946886c34ef41dc4347914e4b0a19fd1a127010a062248280867753d41b6870b066b1e8c29f433384824e32194c6f50af25ae42fc4323845a1bec252431384760b4217dc8d310850b462d596268537178c14d42cf8dee15ec2e9941e85971bec163c5932a9611ca14dc65106fd0a660c98312852b08b437d83fd09490a06a0188ec84f31bb417e4243809e144c410928f031e132404a87c52769088e3609578827b055c09e4023a7ba21341b793790b6a013c9bd88bb108e1ea442587970d72008c12182230fd201c43f085d684e7478cae0426f8e861a72135c4270826521a130d3690986061c9a48f9884ab0e3c1324217845a1bec2fc858f15b10856338852484231c2496041f98a0e046c28241f783e207bc0e586b10d0906e6320920c8363059c480419984da09bc3c84163841e26b20a0c6b12429047e045852323dd0476245848d25de5a2a08dc6ad2421042e249945e81eb446c003900a81cb176c98f40e1920249cc2918c1681a3005410882150055033e00a8cc32cca1d42066c2c905322812064c443036222ea03ec6a10976517a02ad3d7135a56ba014c42b07f64f4a013cdfd0f1d008e426968926fe03ec1b7923a803b341c68285cb191500561d8801500520ebc207841f084203440b180cd00aa1af400e8687004609d443f877d0eee2c7437784f50a7a032419d88c50ca220d401381ec80470074343807d0bda24d40118b12819300740648b1b0d2e2b3a064c01d0d261a4455f407d803a1a1c02a86bd019a03440b195fd163a008c58989350e1213d45998693158d008e00e8055019a1a5c27a8ac6803b01540688163003a008c3bf877d14fd008e02a80cd01a2058c011807d0ef213d42f081c1019d01f600e8a8700fa015435e80cd01a2) (ReplayFast.packedGroup 6 0x178c8da9337031e014c328829b25be3dec20c92c324e63d62348c00b088611cc42288250b6b4aec7b944cf8016133c7be417582ea3e920fbc00b08da07dc2f6859b0b6a1a2c0038f728b6b166c0fb811980163dbc22188bb108620bc9da88470f52212c3f893790016578c11085b500e2044407c81191e86091625e924e82330ebc310800b1172097c1328363059204643e087e5048915164de810b0a8a4cd20fbc00b1efa57f42cd81f70d111a2e9a78f308d13002c9a78f728c4b1c441ae45b3a69e3d222d7d34f1f0907de2cd800b086a169456c81f71e5e578c79541f7886a169456c800b1e860ebc52884bb25a612ac21a85a515b213d4023800b005e16bc005937926ba16ac10c81f68b5f578c71441f785f611fc23480890bc607dc34282330a460634b8a459b8532002c2ccc0a71e591616145817b254a03b401284932a4a5bba267d2d307fa3a92252c50d16450ebe0058f7f27d20ebc0058f2c875f029c9be8298868f0044a1243138bce16ca17dc5e52a5d0b4606897008533002c7524297886a407a139c4650ae6108c327424380163dba11fc651289908762cd8ad8840b08640fe420388ca59c20f2c125245105d60038f3a821726f440f86fb15fe0574aef409180a646d4417809703ca4cda042c57b08ea2114b7e82030b1e042a027c22d21a1002e042804f02ea4bc414c846d0016081411b80910886028c13995132009081605580a3010a10ec02781750532002c28c8443040a14fc24990651fe90816042852701223f6c10e8eba80170214027817525e2002a011c23f21d9002e05580910016417c14c8243223a4d3c77e400b810a013c04980910886081414b95130016008c77b400b80a6021402781750a32110c2398845108620948da8095031e053405a800b27fe3b9a11fd5ab2155002e221805308e6210c8da8095105e508407d8547108e1ea4422938d047a08fc1d6800a85330214027820582ea498a005c6b9010600bc97981990016044c050c585038d021605580a101560214102809108860a5ca8990c12bc63b9a14bc44320aa54ec76442058156081214ac0c302a508161028085810a02440b492f120be432c121d5e31de108160558369086e024404280a302d227b4115820500463af445d8843105e21144de947f1dca057437d81850bee3bcc1d78eee8047578c9bc802f26ba172c7f88e5b0045081645d88470f52210c41791b510961fc442289bd08863f540298095012e5a242a382050d7603ec8298ec90df617e48288e4f0b961a220c2c50b0aea174ca3140c982ba1bec28584a4809f013c84c80c9009e090c0c280a31c8a060472e843b1b4909862f487a284870324027818504861894130968526fa44da130c04f030a189472e80c9010e4324b2e851308ca287c9154243809e02ac771418584c2090c0278185218200bca8f4261848602ac02781850886544c77b4243819202ac0c285ed009e0244221829500a64dec4269689031e064c2648261031641b41219068852b013c048827381463f5a121c1810876021cb2e8465048612848ff4185abfa013c0648181030a495426092f10b3e39f491b8860830b03240c080ab009e024497880a31dfa41ac88e900d030a44d4b2e849304e642aa11bcbb92019013e11b80a30122578c7ea82372bc6110c2398843105e4ed4264804f236a03240488333266e063c14c923920c108de06480ab1dba028c055823684c33b6491c8ed4846f166475e40c98156032210dc5831ca1032604280a184c2431caf18eec810b032417d80a1046e42648608369217e02ac0ac80b70a1a021422183ad1dc6013c0178695251a432c45d86fb26ba4de44228843043616bc40f800b105e14dc29a8793276a217414b42378142426422183ad046e0d1ca0042378d22028617d80a12bc608da050c6a105f6032405081590a1a0da416882950626029c1fe83231fe50c4e0538ffe852b0eb422188bb108a133c2ec81590a1a210c41791b508da4aa48d891b70a8e08ec2d583130d16589c14a90dc8d170a5486c4313a222589c88642d1abc60c4c34540a1abc60b4405046a185f6578c11b88bb108a0becaf180c908860eb41a386a08143028477346a181563b9a1b4c17f06d10d1e286881f099e17641a346958f9e212445d469181924302168c3ad088622ec42284cf0bb2210c417846d255246c49bf854721d608ec16890e686270eb422188bb108a133c2ec95e3108620bc23692a923624dfc2a38ef306263bba1f5d65110890f5e0bf95cc85f7024482882fb0122028c7ea4347a5e229442d2815509264a9c49642fb917602449549045108620bc2a385ab236a46dc11d8053108a00fc0648091010e110c23683ad099e176482a9061053210dcb1392f1046a1694496817f2532187a167c2fb28c50a6682292c320b904562f1858308ca18741c9834f0e46146cb5081f48193045406484432a26098208ac0c90886544c08a80912089045606484432a7603242f6809108da001c08a80ab1d750a0637d822d058d0456064829900a60eb419f85ed0122110c23688bb271a2114421823b099e20bc2ec83d70b564174b13906081934d3c08a934f0122110c064828110a64132140c50d050200cc95d849b016e056440c88231052436c8d987bd239a05fc118813f01aa49f429b42818122417a064c0910886)) (q (ReplayFast.packedGroup 6 0xc2c6b7487390ca5bdc438cfcd1f523f1c22e8eb8864b21c41928d5d062e368a192c325063e350a438ccd31a1a0c6c674486590ca15e42ba8fc690cb44142bd8fcc90c30e2cb1a8ce290bb532c97f8b408f5f012c22993e10f5e025a42dc4e907dd2146391861c909f1bb417c484d806257e240bc15d14ea124c40b4849805e57e207dc0fb28c520ee47894a705f120a60d5874b0ad9208601e81791261203e4078c96903705a44f6481787e65112409d2cd25dd204681988d32309203e65a875d196d20360bd93629013018c9674801809602540c795a88ffb159c1f747f789ae137c108455b8992156a3f9c3dd0c8232c2142c17b05091fa60ae95a28ba714340ad85d28fcf056c46947e5832615d4b2c47e1a49a3eb23efc3f916811f2e1fc94768f8b13b45a047c3aa6a0aea108c4611bf61c143288a4d0422143a3dec4490af2234c9dc47a1935a191a3c9c15b059d173e1a485ce81f7211440f80fa88df142c0ae846e8f0714443e5478180b6030401545cf887205b42e745d38dee174c9ba477f846653423bdc6130ee7102c729476d8c2e4dbc9ab473d8872146423f4739890a131a395cfe720123f5c40c90be8b9f146494245b58b6a4bc40c085ce8e2700fc04395f72c1201d4207470b825a1b62381c15b1ec51bfe04380b28dfb10e423f8517048619442ce85a328d91be6aae9601025a12e438d95ba843b10e425c955d2c0204b457c8b390e1e1c6c1388515120a141c10e84008db308cc2c080252c391b560ce81c48da706ac45444fb8b0613ea368c17f21a91b1e2bb8fbe8d1723c49a3461f886a178c94c86190c3a194434545cf801643ec36385cf0b6a546c2f18235008e4a642d2892d25e2021c21a836902d2187c0059059214246c487e46c78b6a002c87d92f1007e002c1eb817902d2435435cd0e32142206482c46b7814e3fe235acced04ba36c4b188db28d631aa494a8987098d16be2d7929514a11abe13d81fd03ba4e2a353c0bd01761492350d6490c911a562618cc28b9f1a542e780af0d41085620582150e591a860058ff88d2b173c796469381164c8c1c94689ad5601843444321992a32a41908bb489fb121c24584fc8d23072c021808900be55640f980e301b20374317468f83e6162c65c45cf8146173a345c40b0e591a264d6809b0c9119fe0158673891e03122e7c0a90b6b002c7bb45b388fe13343ef44c3855e26b44d444a78936380a11fcfbb047e3efa219c17d025a011c21984c309622bcc59c925f094e504a2d7c5e304665c1a122c12d0489166e234964708fd16162f387a28b030a2c0bd92a48a8b0ff425e867f0a8a260c0f0852c8afb0bc4377455589560f222a3c1310489151625e813101d9133e0bd96ef051604a4aa244c1984a300224cc12929f5110e236853a87a332642e78daa875f08ccacc42998e8e204a0fbc6b70d764e420bbc233047d05d62ca849907710466a898f2a810b4a7c3a396c280170ebc005808502ea07dc08c8f8d08ca144ca484119801607dc0bb808502323e140ba800b00a6110c45d8843236a4cdc961818f2a26160212bd2c31eb507de04283af02ea05dc1e888bb108646d499b818f105e508426492390126002c23680b3026a3dec45d8843105e50848da933710961e5c422882500a64e34041800b08860eb42aa88050bbe177435d84c90a4e544c2c983b90926140436285d704ae0b1c37886932aba386c41d417780163df40bb934f07a105de14c88bb1086021421c817500a6002c8da81f7266e4b0c0c78f590a3205b4ab081770a86533448643d1801604647b941758232002c23681750bda0f443478f2e87a3166c22188bb108620bc9da84c9108e1ea408c808500d6002c23683d108020884af180710b660444a4a41758232166c0ba800b0b5d05d62cd846d001604640ba8085075e1a2c260808908424d3c7d144c18b360214236800b023205d421c95fd075e1a2c23f85170a2a11b403583d108021524005934f044238b4a3482431f5215e440b8c9f108e267c3d484e700e20444b7f4243887219442be411988da002c08c8093048601ac05944af87aa1e948bc429b8982011ca14952f095d07de1d7800b236a20bc99b9421031e132491c8f7a8233090c08c81f684870214005924d1d4907deafe8085001607dc92b8e431f1e2004af18f5283ef495c0fb40f38e8e03ca0fbcf3b014e3ad207dc5752aed021607d8689010903ee00581f7010a3dbc029800b08860a6c9c688bb26f208f44258843108e1ae43f891b5105e1ea499b93b501f6388412195e3044204b41228071117219ca14dc00b1efa002c21a85a515b2090eaf18f42810b002c7bc800b1ede002c0428243088611cc42289bd104a16d47528f731e8604d42c9933507723dc4249924e810b002c7b7800b1ef2090c0fb80850016110c2398845137a3a947a18135097a09144c18f7104e7163c99a40858bda014c1d7800b088611b49c68473047621144258843112646d441793372842151c0c784c90b563a9409a83fd0a8a3dc413986611f02191c2bd86f3010a1cd412c876c84e74d6caaf8f7b23623d62121c2430016133c0fb8f7900163df42218473108620bc2a385ab284213248da9337031e46dc11d884b1126211441283af00161a447528f731e8604d42c28f7105363e042bd948f0e6a15641398f7a8537) (q (ReplayFast.packedGroup 6 0x18cc318838904f247ec17e856f0cda4874ac784932c5223ac4a7c7551277250c7c04755922e1d52475c373132622bc88143798086004c094959d0bc6007c06b92a5004a07d4305926104f2182411580ed092604bc10c8121014e017432880c708c217b403f9477168218cc31884eb09820e2c1bc88ea91ef2044b4b48eb80d64cac47588ff2d361114472857908ea212c3f882652d3e3e2a475c7eb10222eac5f58b53183e1a649d74811ad4a310461e47eba19e09943f58811115f3f3453a8fc6898323dc1c481ab098104be99f80128243004c2f180df04ea04bc99f950d017204a402e88ae80270484515942b01ae010c47581f31276004a49ac51d2a4d048609088eb01ae118405981bd00c64acc319893508c202cc03192b3280a18dc319865123c218244a5d52b1f02251e48b89438d8e24fe2bc857b1f81048647580430bc6037c06b827503e650ac0e481211276509a49ec4610c625ad41f7493b88c202cc95986330b911ff623086310ff924d62e4923291d7010c49a8a2b11d524d649a85e30086037c06b865104ea23a40f991e1016624de13a8a61048e04840e24935926a069c059493581fe178c02180df01ae194413a892b23f224c40fa81f30c1618248f088d5243a04b4499c4bf01d9235613a80ff1256194423085ed11ee02cc04481a9019e130648b84c111fe15e4b4d44c191aa1302498c02528b924ae021808b017621d4ab949179a3658bc6fc875d1b41242e36194e28eab0c9486f44c189824352162c3f910b9037e2308b1910ad035e06f85e300ba035c021890b01be017448b807f168224c424284eb01ae036c2f1846112560e0c9f182a9018e586c99584bf0d0a1d24325837d15460dcc162960f1a9a2c0c6b942c599aa34443aa82c49263037c48b807f08c224ac15088fd02520aa402e8b412c3611842f1932b0fee141c90e8a7d0cda20ecb82892e9023204485e492fa1aa43643ee90de9217036448541e580ba11849f186a107ba0792495c04308c2178c9f180df00ba245c112822700fe2d0426f82bb154649ea48bd33f01bd23be477967b1af923be477831b061e35aa477cd3b0612350a42dcd631c120c3c6c24211a1aa436453a8f9681bf11842f188ef01bd048e17a883a81bf084406b84610bc64f8c48b8123050e036406f92ff10b524a630a8617082a005242dc4610bc64f8c059829f921e4aca091c21108c2178c021812d124a0a7c4af8123284d0a7e021821101ae059c8fc812d122e0a7c06d885a924b0a8c0e482b903e50196032929a90b7124c23085e327c602cc0e0808900c64acc01585c90c8224940e686192d3a216a492c06305ce243e94d931690b7185c3788f7710b6243c18b8d45061635b2487ccd519c20c0c675485ba1b203ec7cb45c980c6216cb05429f8086035c0b38211025a03bca138019017202f42f1846105720b6cb0d80b32566140414f864527aa28244df429fa3f211842f193e32c360a7c320952b2712243c86a90c50b92440a487c8e1121e357a108c2ab0421247eb84824b0c950c5e18b83051a79246e47090d4922f06cc06b4913a7aa14022e4cd5f071e1722487c5c9120f57846b283031b0d17266d585c91b51238647090d8853f1e3c39f92c084230a7c11495fe8247257ca1593c881af11842f193e32c360844138829102460e0c48380bd01ae1a143a4864b06ee0712483c2110bc6241c02e804312174cfc0e781d90056105430c49078246178c481c46111df0e0c88580b28247084423085e327c623bc091933e91ff1c0c86a4123850e09c497f8043039e54340ec81230c32105405c8109253523be108828704e202cc473c4610bc64f8c43f80b905764c5c2de864890ff02240218875034621fa15cc99f057208a2108c0432c36239c154821091cf11842f193e3025e23bc4cf88e721aa010cb0d85ed2c0a04b4ace801f254a03b43818019004a02f49e491f903ea236c46a86130d52102c34248ef808623aa097c043025e089411388cf057609dc8e448cf80ba233a097c0432a2e07cc01281c901d204bc98048e78086586c2f695fd11ce08464778129254a009405e81f300fe084247ec3a12a920dec9a342118252084407648fba3e223de86f88a711a908462f1846107060a8415893e3042212fc342890d0e92552432548ef85420abc021822911d755940f94383870e0e0c32548e9804a072498e48e78bda57f423085e327c6010c096959d254a03b48fc8019004a02e405e81f32a1a236c46cc8d90389239645390de91b311849e488d891b74f8c57183a7149a0ae68d382b891b317b4afe84610bc64f8cb0d80b3037602740d4934711b21e3c46b969b11c2236c453c8a71f8d23863c790df11b715e4b7b48d98d5248c246bc78f28fa437c46ac66717e22f9c5f98ccd17c9233e05c84df024603fc08748cb9f6e05747a647038e063eda463c18d21aa07040d99569064a559c363cfb70d8e3ee2462d2cd0299230e05e84ad01dd22f6256946891771834016909b081600840f648b586222f5c5e38bc8915f06cc94d48ad9bee37cc3b08d9e914f056c7b6489d977e30b461b489397f22f441828c008983436486f8579098121f6021952110f921fe021887505764bfc26f8121021d21f602192a5273a03c427684f107d121e67ab815d1f8d15ce26d857290ef218467189111a8e) (ReplayFast.packedGroup 6 0x41c01541bf802605249fc81230ca211842f182c5037605041699215037e0ea4aa48671274a0ac41bd82f79226193a162c14904ea118400a805d12160b1416a807f044a06b60d681c48293048c328801500ba004c0a482dd05ee06ec162807f1c2229a45a0810708f61d9c1b98c2b116a5a646044767936a255217bc01302920b7400a81230ca209d4230805d12160a7c113807f044a51dc31881c505ee217406b81ab21be5a6491a4149802a048c328827508c201744858013053e089c03f822528ee18cc31881ad02922b8c1ba93a508f6250c39245bd8b7a35d469a83151a9d1c966a58c731812371c5178b8e88f7437c43c85bc835b067c42e4149807202fca6c95a503e902fe045827508c20174485860b06e64bbc0a480bf07125432091c01500ba00e400985e30c2a185c20a8411149206b40538123031a06cc3458767031a02fc0a181c108c20174485834700fe54345a088a908f613ac46d87252d31236e6f18d5b190629745ce4725920e36646388b8d14ba351223dc72508f6376a392d70521bd1a2e230887502a623c441d864b05ea092a091c617002a017401c8767002a029c30b803900ba178c30a8a49082210540098123121e0b1600a829f8072017414f412388c2017448580390bc651c416283472a1a0e0c091814e858b11840a6815110ea299434541e588c20e0c88541ad802a00e402e85e30c2a292420884611216004c0f2818d038206cc3c7878b27f21d14478873f0e4a09440d641e58c2e005401c805d0bc618545248411082a004c16283a1074e1d9c0dd80a700ba118446d81e5121f0dcc03f81071681079602e803901020d1c43a81e491b751c40a688db068d0b1600982c527f21e3a408cc03177e096c5f042c5802a5744053803900ba178c30a8a490822118448588110f1607143a281af0ffe0ad4162485b91e2529c8fc481188c2017448594710f161d14478950d068e05423b3c1d9053f0fe404041adaa1a0d1a00ac0b3002a1944031801308c206b49fc85c9053e4acc31986371295172616981bb2a92298214fc01327f202cc00a8651038a06a40d3819d05ba3e042e48751053e19b495c45c9902248d214fc6311775076e339847e835b02cc00a865104ea2c6403180132c3611840d6818d03824acc31986372c160fbca9585c909de135c3598685023e182c4a741ad8166005432882751632004cb0d8461018606ec8f08a6103de18ccaa4860b0b920b7c23f86b3259a5c52061c089038a06a40d3809d033a0b7417b80d7217e437cb4c923517ba300406782590c162f4200ac0b31632018c04480132c3611842f186150c2e10440d6827127f200540ec829f03b6063495980bf0286030c98b82890d0a1bbc3208cb883b74fe40ed947d05ba0674a7581bf03890a7e9fc878f0f0a07040a081bb11e22f0428041dba1be21e444e41ad8c2e178c30a84110166018c04480132c3611840ed829f031a07040d992b31c4e1d9c1b994050286030c0d691f10c8254ac23d8953128623ba23dd6f72d321d9442d41ad831a055458c846121be23bc4878641035a1bbc342847b0d6622be24988ae921f54ac432847a8ecf118403192b32c66178c30a84110026063471384350bda0d1c0a9872511e219f43368645035a131c3b390b5057a24946f488eb0d36243c4ab8e0d0ec636b24abcb9f14ba321a4a9d6991be9243e4878951ad32367c39d8df6924b063486790df08f623ac4878cbf1bea0884791490f863636bc6cf8c71177a3662475cd6518ba35546b38bbd1ab523065c48c6d14ba362a43fcd4f1aa2315c6a58bbd1a911d9e173929b2e150a7e0ed85e30c2a10440598013053e06ec8f08a61068e55240a682df05ba227214fc0b3038a06a40ce82dd05ee0a7c333d69918450a7e3338bee83b7178c30a84110166018c00984611112076c0c681c103664acc3c79567280a0d1c0a941db8bc602cc444861700c60224230829f06e6267c0ed8277124a236c4af878e853f02cc58c80630bda0a7c0dd83a714c20d1cafe890e8b7b30445fb830f17d10a7e2f180b3163211842f6878f038a027432485bd2bfa0a4636681a281af199c5f28bf306122f9a009c12d002501ce05981b72215004e06b801300e6181c23086511ca6102c13d8f8080e7035c3288013050e0a44021807301b2039cac780ea825f3434685876719d103ae0d9827508c202cc0318b19053d01ce06b801300e604bc143827508c201744858db729b2178c30e82910ca2010cb0d887f038a0ea4b0680ea912734bc6968d3090ff0a1c13a846100ba242c38182910086586c2f1856105ee1bbc075c685017a12b40754703817623022b0c4610c621f2a097c073025e004a1bccd7f18ce15646bc412f83b24cfa039c0b31632018c0448013050e09d4021812f01ba21d4039887e825f035c009812f29b24b2c2f18b190ca22414143829104ea010cb0d80eb0a024b2405c80bd099228ac8f093170d0a47e40e2966b0dde063c39a83792d3221943818bd522061dac3b28c0486f3158444988ff06f25a6a2b0d0d521b20de623b84450ac104be58c8063011219444828287052209d4b0d84610bc6182c00a847f017202f406e93170d0a1404b3586e727aa193a090cd0d19a60c3c66f401386f2055409781210562010c00981292b3a017406b865108c201fc0e081b328ee)))) (q (q (ReplayFast.packedGroup 6 0x4c059808908c2586c2f193e302925af42d18015031a4b34265839103ca018c95981b3027205542f690d5037e23c441d95672d3a19f41ca8211040e42d44758953057a1a6c4a841bf8b464b342f1956904a20d240089317126a0b8c47041498166018c04480150026052406c841e8293178c23080b3002a059c42d81390086579404481bd002606fc43b8148837f010c23085e327c6168cb0d860d099614ac20586a7117a03ba0a4d0d50bc61184059801502ce216c09c80432bca07940de93e300260524a1a80ef03da02f415c82e328d224d447041498026178c230801502ce216c09c80432bca05549f18493117a24d41084139802a070400a961b0026168c23085e327c617b4afe86110722216c0c6860f03d2079c0ea81dd016606cc0de808900c611fc2d9802b0d4e036c373878b027223bc0a481bf071e37a46d78c71177a36b20dfc14922063c8c48387008293431449f90ce82735a6446d4011802253b2074ca2b05b60ae200ac3150026168c059808900c603a4b5e81bf002a4fe414982d7083e0a9408380c50912140200ac0e900260c5405996bd037e0b742f1846110b602249f185a32c3600540e181390c1a132c29581970816052410a413988c2178c9f185a329de22d409c90df2d9651f209cc1bb14c2091c03184611156293486c84df07de190409c401581d2004c18a80b32d7a06fc16e85e308c2216c0f2808927c6586c2f6830d181a29c400a860d0996102c10a946909ae54d409381490522071200ac0b314e2199c059801511ae071436684ef2a6a068a0dfc08908c2178c9f185a32c364b340ce94eb099651c40a688f1037e0044012868727f24854279468783da0b8c16d84f3a3e21e1c7c040e98bc602cc0f28063062a11849f180432c0a239c09682a5050e567407480ed1262216c05e81ed05b60c3446c90d4862b178c230961b0026168c9f186110bda1694afe839110b6183c0f481e703aa0774059808900c6079423f85b30056123c29286e70c96027418a8107018a4a0c15284f3216a0ea447d44f385ba16943c5813924de13cc8ac8f07223608845db44f39ece3f0440c8f50862b02cc2f184610026184423f81d5011207a4031802b091e586c2d193e30bda57f41c885b30a4a1b9c325809d0c8a5c240f2885b0c1e079c0ee88e7025a18bc9e482e7074e0e542de83dd09e651f447f969b127e0de418a8df489e7239409c8fcc872b437cb4c89532d6237ca1c8c08b10250c3e46590d4853f257ca9a84ef0e090a5630486070ee607ba0dfc83b0dd20bd4b848674836b35b46a2830f1b5906b63c78785036a23c40a994ff04ee29320a2c70510b9004e0098135017f09d40598073036e2c645308247024d005623080b3036e018c530878b0f1e190427983ee8027004c23085e3002a1bc405f8155031a022c0d681450c0e112c930840b0a120e545288f81128606fc87d90e3277641620dfc477108a207c29a8f78828b004c05f818d011606cc00a85e3037e00e402e80a7053e0514113936f2dd207d4012868a83b735ec6cf83031ab506fe23085e327c606b400980bf0366063400a80b31012018c0f2824710f606fc4cf92b5028a1db40089520828b022c2f18613028a0dca0dfd6bd08c2178c9f1808b2c3606fc355877b25aa55a20dfd6bd08c2178c9f1961b03de0d1c309956902a6112c33886a90d3e591c28084df27a906b600980bf031a022c0d981c1002a586c328956f0e2a1c240d6803900ba06fc03f927b072106feb0d84610bc639dc966868510760a520d6c1c10ca255bc0d9818d2c36178c05981e52ace5af4b6e40bf802a004c23080bf035a1944304860724d606fc01c822700fe5ba40fa802108164a5428341bf8c0e194423080b323c2022423f81c50352067410a41ad817e11840df81db044e01fc0d688fd075106b601c8013044e089423085e327c6303416e808b24f606b20edc015017e06fc53e801308c2178c2f680b31456267c8f0806310f61a1c16e81db2bfa0ae416a830d21be300c61b876114e24e2461d4687a3c21b520dfc0bf037e01fc01c805d1682586c551927b0fed06fe00a87090e2a11842f193e3017e004cb0d85ed016628ac4cf806310f606fc16e81db26de57f4455868505720b5416d830d04220b8c34341db8112184c0ed8372837f06fc0ce8277029502fe00a8461017e1944304860703de394c904840a817f0a7c05f41bf8bc64f8c38a8709259a20ec80b40bf88c2178c9f180150026586c05981e510f602fc16e81bf0c2607bc9fc889c8d0f135c249850087231fdc5a041bf8166005423085e3037e2cbc0cb864b013a07120dfc08908c2102c2f192612c364f8c0f2887b017e05245388214829317b438a95fd0d0a048e24584870a0102fe0ce94eb029614843708277168e0d1a00ac01308c217b400a805d1216048c3288149031a07040d9829f00fe51dc5a086330c6202fc61581bf129e487427586870ece3e041c8894306490e4685f96990722350c6378d9714ba2e2a1c8c259072234bc39d8d3090f3363412c8d228ecf11ec18d969916d6334c6248a5d19f10c6e192831b188a339c5de8cf088f7335c5b78cfd14ba312a18dc31b19b2310c5de8cd0837f022c01c81cf085200ac0a18388828b05149304149802a004c0a481bf053e017401c81d9039e01fc9f78b41058b) (ReplayFast.packedGroup 6 0x11849f197090c8a0aec97f80ff07ba049c0dd810e81ff118400f40e3802608cc00886170b461044b0d835501c603fcab5878b0f1e1e7c90c40ff886a038c009823306aa185c2d1858f08c2178c9f1843d131a5c2432581ad23e242d4b5e823306aa0df4093898d06ba185c2c78301057a0b9c27a81ad127606cc07840e3802608cc1ae816b06aa038c905878a81c71c14009823306ba05ac1aa843d002a185c23085e327c610d44c6864b06fa03fc0714105a3e206b207fd2830cfa0bfa071c23306aa0df44c6835d2d7a185c2c781270366038a078c8eb1bd21a6c13e87fb2446320c6518b9c81c721fc0d688c11b861da46ed401fa5fe4ccc15d4015802605ec009841508220054145823301c60d6c1ae8375003e180c2d6961d05fe267c16d81c90ce9007e00f80e380260a2c11984610c1a21f200fc4610bc6004c145823329be0d7407480e2802b0a2c0218461017605c47f5932510ea13c408280ff1bf647a2009c0130156004c21e808725de178c2f682152bfa037c00f851b0029007e10a821f0c0219442f18013046a10f404392ef25e205a413c85a302f2037c2f695fd037a06cc05181c10272007c9fc9493216a13bc43b82a3054242fc86f969921b2092c661880f188e09742d8401fa5de09e42d28123250651a428086e707be137c00f80f08273085410f86010ca2004c11a843d010e4bbc978816904f205e405181c10b461c140a493f9216a21dc15090bf2d32092c09c41498e0a085410f86010ca2178c0098235087a021c97792f102d209e40de8179014607042d18461025e0a4c15282a1003e092c66181490c9d04be43b90bf21be5a6409787550c6e21e210fc5e3002608d421e808725de4bc410a817901be17b4afe81bd08c2186c20594690916121c10f93f90a01087e2f18013046a10f404392ef25e205a413c80a308c200fc2f68179042a1694afe85a301be186c2059469091e21d435084870916586c27d81bd036607042da8501165e257c32581ed00360fa413b821f05231ae487d421f8476055410f829503b60b5c2ba8eed20b63fec017829085af4294882905d1032439a14acd81052a1cac16b8575215e3bec176c4450d190b5e1bc830b060a350a10fcc47052a32346808cd516da33ec110821f08050a566c090b12262206483442778476435485f90d9188e09dc2ba906f1e06404c89e8033052308843d7427799061fcc12e8d9e84a30c5c6c742478c6e571c6614215802610f404392ef007e08d497884610bc624b430c840b0ca20a5494a8e53053e07d40e491eb02d2507410a415f99ca333c1818cdc827321e4679412187f20fa205fc05d07f2141c5a084852505007e20f867325dd00562c194688027005409a801f002a017401c80130b461694b0d83f91682135c94196bd0fee563a039c12508c20174485803901022d040e8810d2a19007e00a801300e6007c00a80390026168cb0d81390ca218143018601038202fc09481bb14d24cac1fc815f062222d409088ff127e229a0afd6990e4904e600f8461002a017448585e31502070c0e088cf254a4cfc13b950c803f007c00a801300e7078499f401f802a00e400985a32c36178c039801f0ca2180c30080bf02be04e443b88f104f249844c98f8082bf524c99f41398ac21d549959698803f01cc00f80150026118409481670272057c30688bb2136524c20588551f01057e23080150072004c2d185e310b621dc02e932b2b1e4f2448d4139802a04a4230805d1216004c2f681390e12057cafe946882bf00e44614139802a04a4039846100ba242c01c801327161e2c3c78a490e7e51a405e93c901dd01ce00a80730025007e00a80130b4604e432886050c06180417690b5119e118402e890b04ea0bb4a3582bb2c360e4432885ed0252007c2b092ef07f209e4a3b8633098104e600980150bda01cca3582ed2bfa233c230805d1216178c15d83830252071205fc46100ba242c045927b072101ce0ee933e802b004c2d1961b0bc6005413a860300e6037c1c8818d05ba02fc90a865102be586c2d1860304ea0e443008605016606ec031847f0b6658cc49e91f9116a437cb4c9696817f01cc00980150c06168c05f829303ae07ac15280b301870224031867f08fd02fe0398013002a18043288461016602fc0614073802a194403980130c0a07048f0813881c7004407141398166070c2e48011254901ce009801500e6180430186050ca209d423080b302ce018c58c92b308fe16cc13c86330c6e582c1f784ef09be4c5c14380f190ee5a643aa40e3808603c427892a50e0a47ac0f6801b0f8901ce00980150c06194413a84610bc602cc0448063163211fc2d98073004a02f405c86a70dce04e4143890501c6037498b82f68273004c00a82750c0602cc23f80732c36168c58c839104f218043028651002228aca4988d5126d01ce0598b1900c60224021841f2d564a9403988e8802b00540e08138837f139408741ad90e23efa0a4c3e50a09050e478891e8273005423085e327c6004c2d185a50b1e586c059808900c64acc12381492d7a063496684cb02724fe420f81ad02860d2449a88731f7e1b1cb7b4139802602cc04484612c36178c9f181492d7a168c00a818d259a132c1c881e5036604e40df832504a2050c47895672d3a2194463425190c2338c4888dac837f)) (q (ReplayFast.packedGroup 6 0xc04482879b06aa0fe40f2837d28ee0d7c2d58247027205dc11991030ba221ac0eb4139827243f42bb90fa848f37046a58d8d1a460afc18e8cf2847f005410ac03903c701741fc922c835b322464387591909005e0098461002a06b400b8461073e09d40f1822503cb017448583f9003d078e1cf80390466564c1fc80bf88c201744858705024a020200bc0130466005cb0f80150b4611840d690b500ba242c01c92bd0466586c1fc81352b1e02fc5a0828b02f63984312811a835b00e411393b10267089c14183a302660b9a08ed6b31be5005e00a8013002e00e402e8a490c1a1044230890b0bc60fe4382801f1682135ca3487490af9005e00b801480e7367c684825d1965005e15082a300720174524841508c2242c1fc8072802b005400982332c36178c08e81ad0c32187413a87230e22005c06f8684802f1184270851b0ad649842b480170ff906b60099607023a00542f196bd03ca078c06f81df0da606b20f1c4610bc64f8c0f141e5854e078e2d980b283bf146c3eb414985b61dfa08ec43d002a104408e8149016506b623092ff09b615ac3fe856882934a8c31b966a823b004c08e843d2d7a005451984110466586c23086170e461c4434284e10ad606a4059411d80265af400a8a330822118408e874b0e8e51a427095350ad6069415d83a300260054b5e811d0e9628cc3a3946909c254d423084110ad6069415d8283278218341199594823b180c20884610bc65c24b4e864b25462992061c4610e0a37ec00f40158026581c061801304660054b0f84610bc65af408e861d0e220d0cb56814903dd047600996bd018608cc00a961f2c3611842f185a32d9606b4388802d0c020d0cb5693e3150203a40f697090c8a1a1448f8021023a11fc24381270a0106b600996bd002a030c119938b01662c64230839f074606ec5308633262e137c23e414985b607aa061c0150292004c119961f08c2178c06186190c3a09d43918711029a077c2928677091654d409191eb0efe07bc814834f07de4bc431995550165030e0099607002608cc00a81490186587c2d2858f0359077e2f1926108fe1bfa0a4c0130466586c2f1808b25de037c29085232d7a4b34a3488508187004c11980152c3e11842f180c30c3218743918711029a05249778525091654d409191eb03de40a41a783ef25e218cc05981b714c105260078021132607c451593888187004c11980152c3e11842f180c30e2200b430095e527c61abca3492ef091e122c243887503be018c0f2841f2992192c11995e507ae049c04e893b0291077e01683d70165030e009823303be005400982332c3e4e2c0b892ef0b4606fc1238209043e078c0e8899f0185082648290b506aa0a8437682fe83bf0a2c0bd835c837f581c0594171801e00842698840829337bc5ce8c831ab618d46f14015802608cc23085e3002a1c4430686070e3a05241a196ad03de5c2416d82288293004c00a871d0c0e10f42f1814912064e220a6c905243a07ba0a4c013002a1c8c23085e30c0e4f8c388961b087a5af4342864b0c1a1044119814903d607bc96a9029069e135c1f4849109ee071404e80b282930054306801304660a0c23085e30c0e5c243bf91eb0e3a29f439193e30e22586c21e96bd0d0a191432584350b6a17b4059809d0292135c2808493128608fc79181d7108a20949e68fa8829322b46418dc3141237bc6fb8df3173a356c2ac826681c71c6449f8104802b00542088415002608ccb0d84610bc6038c13a860302e20a341418149065a0d0406f81bf0c6e18c41bd814d08fa4bfc0e781df042a00aa0dfc5e301c6004c0b88149065a037c141828d0c0609d421e84110466586c23081eb0dde4b54814868504ea070c05981bb14c206fc98b414981c619440b8801305060a343018275002a08ccb0d846102921afc31b8631131a0d640a681df145608a423e820902d6041a0a6c6bf08c240a490083ef09be135c15d87490d090526009823301c619440b889050bc6118413a828303d6087c30192d5002a10f420880eb06b20ba4059814d020a05246e6414d833a053210fcced122e224407e86b504ba58bc3b28db481d706f407542078aea3f320b8c0e30c06194413a8013046611842f181ef02e20b6c0f5898d13b507ae515899f0452469c105864e82e3004c11980e30ca2180c0f7829f002a10f4119835d06aa26340b582e9128e05c40a4c6c70292075e23984451f9905c6119835d02d60d54174910308ee052642287cd1f8e3db409f8f56827315eca7340fd82e215dc2bd912a81c700542088415002608ccb0d84610bc64f8c30b85a301c609c414181d703d603f419683411502070c97f802b02720524b5696cb0cfa081c2808215820e06ec0a74171a26215e489441398bc64f8cb8486ef06ca0aea07ec0130466185c07181eb03ae0a0c138858f08c2178c9f18435087a105409c80fd02931cfc3a2946925fe00ac060848d0f8503f62f18013046610f421a80150c2e163c071828303ae07ac09c82712c362634482835902d611849f18903082a4bfc3a8802b0cfa041c10380c501fa140209cc78b120a03fa082d4cf1ed9038e00982330c2e163c23085e3086a10f4b5e80e301d228ac15c835505c603fc3c7898c81ff1e1c08240e3802608cc00896bd0bc6038c1cf83a3074a03fc4c689d881ff) (q (ReplayFast.packedGroup 6 0x245c7d785791f550186030809d0bc603ac49680b3037604bc1bd809f046601e457193d6813f0dec35f84690c2e18dc04f86db05b640a2097c0610bc603ac49681c3037602cc2348089013a003c097823323c2259465093d7181e162c8eb86810a0a027c00680de825f01842f180eb125a06ec059809d0c2e04bc8f081ef20520b4cb1983a8825f06ec0598469001e178c0a481eb2052091c8cc4061813a03ac10f812f00c20764650863127ad01862f1892d016611a4044800f04e2018404d942b1456033c3a8860b0cf657ba138c233131a02cc234808904ce182c31b80cf070e027a133d705123504be10f898d0d7e178c075892d016611a404e800f0c2e18c431b8267025e328451582d50db65adc0db96fe84cf57a4141835903664acc61f86da84bb3e541908ead04423e1a124c2d503d5091e8eb8ca0843f178c075892d013a003c2da820982ee3ed204ec00f013a10040a9c4f514a10276482800f0b6a0274b6581c10376070c3518725180e459c8b8857922e902762f180eb125a02cc482809d02a6330c5158249070e50ac8cc415382a6178c49680b308fe182c482898d2bd2003c2da820882a724140a681ef0cda28ac3a8409d8bc603ac496800f0b6a3ed42f180eb125a02cc2348211043e2414119800f0206051c305847f0b6a0274338866d0d4604040a9852484230b8c0f54153816606741a3814b037a21fc7ca88ef0ec6230204ec5e301d624b40598469043e2414119800f0206051c305847f243a50ac04e952f1bfe475c967409da16a0b94151921d0bc603ac49680b308d2087c4828233001e040c0a3860b08fe1af42da85c3259a193c04e81c502aa0634a138493042223bc49f8faa828f178c49680b308d21af400786150c8a5c2432584110b86257c04e82490d220d1c0a98668820708cc081860b08fe1bb40a382f9145650acb19421f920a05340f786cb03d5040e23485e30c2e1914b8482330b8619ec41d40eb82064bc40e08103087a08d49c580870b6a003c2c785a5047e03ac20081770d7e091c1cd417782ca075cb178d908207040c30185b5001e163c2d2823f01d61004059847f02ee5b2409c81d79b92371c3ac8dc482ef178c007859d0166040c301847f0b4616d42c785a51c624b340eb8605047e03ac200817703c2087c123c6e709fa51a211fd16f22ea3c4c8a7845d22f5075e234898d0dda0bfc15782492bcd040e00785a501d610042f180b3011211a4261869d0ea2033c33e861103ae03a402a89650b4a10040e185312506040a0ebc00f0bc652e4261869d0ea219f44c685b50b4a03ac20081d704135c147ca41d7ab620d6494181bd0207040c280417786aa21dc7ca40eb801e16942d1858f0b6a03ac302817725e200fc85a82a107ae05a48fc8013033743548a190d922761174780417781d6181430185a32d961af4007859d0b6a02cc23f92cd041209e40098f9481d7178c075843d046a186a075c00f1212178c07586110b3602ca075c5a32d96241400785b50bc652e434e898d00260d547ca40df821a139a009c9052d9621da007c5ed2bfa1184007805d1216004c21c961b0bc6037c07587210e1e487c91b86850042017401c84390382070c29f84b1090a275c1f4807f03e6183c0f641218382150a075c01308721184007805d1216037cb0d81c129e9037e230800f00ba242c00980eb0e42586c38780df0e3600e490287a32b1d03ae00780eb0ca204161fc850e81d7037c00780130872178c0758615084a017423083f928ee2d0429e863109d62474a5d40eb8b46037c0078461010e017401c81352b1e4f244208f8081bf003c230805d1216004c21c85e32c36487c93085170a2a51a430e8663042a0dcc03f8b412aba041a00bca81123d003e0098439001e048415082a90562041411a866301be586c00b86710e425574a7a80c501d504862f695fd0026003c08286630bc608d406f84392c36118400b8721096e1854aae94f502424bfc05992b301d618cc083847c82431b2c14486b2802f037c21c961b002d041600985e301be10e4b0d84610c3a09d490f80890dfd037e1598104801f168c00984392c36178c2f6800f046a57f406f8017a46e005623f80b2801f005400b80130566586c2d182a9246e5754010800f054211e451592e0802f005c082c4610bc60adc58c824b27e5005e00985ed2bfa168c21c961b246e4b1c23f81810165005600995eb0316168cb0d81830e4e10e42a19237163202ca009c0152656004c00a8017007208cca798db708c208fc1138105073e0792082d61b00260054230805d1216005c11f812104ba133c0558177257a04141fc81350a0e124c09c910303ae211441290ed21563d5a090c039046653cc045816b02420a340e792cd08520bbc0cf814e824305ac01c823329e607d41ae8353004a1c8c17788c503365432082c23f002a00e4230805d002608cc055801702ee099c0828247039e09c40158107024109c69f7834f1281091e00a8039002e004c119823f29e6118402e890b2c3601fc5a0827108c2005411f807f28ee00e400b80130466089ca798db70c2e18cc180846103ca0d7c1234267802a004c11980170072118402e890b047e0974a79961b00fe51dc5a0826704e31c8c38894d484cf185c318891684bb005411f82270072118400982330156005ca798db702ee) (ReplayFast.packedGroup 6 0x17c00a84650bc64f8c0ef809b0c220e4c06bc1fd1f69026e23285e327c61a743a3946903be130c9c58101082a241404d803900b64f6420f81b701b9017e00a800f0bc60184044842100be100421a8a510b4a570c225861d09ee24b4119818d2df1017e0a1805f1456035c00a8061028e182c0e9847f0352119435f86370ac60b8436d41d38b6a003c00a85e301ae24b402f8465042208220a3c015035228ac23285e329b253c40a3824905aa18dc36d4147a9b24e74aa886372545017e00a814300c2035c0a3860b089608cc26682fd08fe178c49680890842003c2da81a903a62414123955127ea07a402f81d483d31d2c1c441d5831a3e5416e8bf718220c245ff41d380c200540d4814301ae051c305847f0a36112c11984cd05fa178c49680890842003c2da942b2aa2475c9e38f952a5e16f434281bd031a509c3518ca0828f003c0f79029120a091caa8414381ae005403085b5001e178c4968617046618542088f9506064a8a06bd2d3002a01840448421001e16d42c780d70c0604362d98e151d0a3a5474b8e99006215ec3ce40dd891a15aa06bc0610bc6167404480150b4613ec21e827081370a8c02a40618bc6018449680b280c30184301801508ca178c05980870726215c0ef406180c208d40594061a716015e21e80b2802b0054053806100ae026c00a825d001e035c03f80dc820750ac08140dd8bc6194430a840d1502247c3bc93e3082a00e411983a7026a016c08181d31252027428080dd0281040e1a381f305a2072435040d7813601842f1865104ba015c30a840d1502247c3bc93e3082a005401c81e9044a0734a868125021a141204dc015014e097411980610ca2178c02b8615081a4f8c20a93e7002a00e4b29891f01361cfcab581350f1e13bc36486cd00b6035c081807f068d040e9fc80b9148e03640d781c481af5564434409b8b6a003c12e82350466018432885e300ae18547ca840d27c6105412180150072050c04d8227039a0764a86805b00b20ecc0c682dd01ad026e01c93d701364fe416c812927b1026e98281bd0b79015e00a803904ba0184328800f0bc616742d181d50c22026c044846900ae1bf423f802b27c6040c34e4123855e0dec1bb87a08137018412e8235002a16740ee809b0b6a003c30881e7046619440f481352d22070419d82890e7e1de4a3481230bf65b3c0a342898f0a13d40768289182a3eb20f4c6510fa60e9c1d0803903864f6204dc25d0c2207542d1859d002a00e40308651001e178c513809b011211a402b86fd08fe1a7401581038dce4b342478524813701843288a2704ba075400a8039046608d400785b5013655ac3c7878b09de1b343a2873f00b651a4081848f069202f49ac814785ba0afa081d6ab0921026e2da800f04ba08d40308651144e08cc7ca81dd03ce005401c878b0e8a23c42de81bd053d005612e80610ca2178c00a81dd1456185420680e905720b8c3c74015801e0974119823500c219442da85e3002a040c30a843508023e5405985e30ca218542068a8127c64f9c1d381c103761b6c04d931728e247e42de892901724fe49eb4103802a003c12e823500c219442f1859d0b4a168c0f48611080202cc04484690dfa11fc9f1869d0dce4b34292848f0ef256bc0688054802b0184328825d046a0054059823302061e3c32885e31112289c35293f905b21e2c02f81470e7e4b7449441038ca21e3c2da800f046a08cc32885e30c2a10d47ca84010166090c081830391e25c120a3d52f0b76190445f4103801e178c30a8435080208cc0818146802b097411a80b308d209743088235002a01843288a27001e178c34e873f28d209740f481d5046a123c34480b2820351ac08042f789b2043a174c039044e07443c0950c857f3ebc7d58fad1e660b3c7b0429f853e1e3a12ec00f00c24ff421e825c855302f4970429f8d9a4f6214ac1350a0906d6b4c838f036a36b44c6875b1b5d01860308279815609c210fc279043e203a141c90505062634477412f851a0d1c09741ad91ee06b414480e1198a3ccc0c98f60851b0d1c95242899f2a3eb40ae8f4a85070e3c362827d043209543f787f11106212c3b786f708ee459a13ec905007207cc2c5880f1b3a172c6cd42799a1e33a43ae8d0c84ef3eb47a581591ec109c6007825d8b6a3dd210fcc8f0b61087643b95e91f2906d61c781b4820326b4080417780724f6404082d3204d052635f86e70d0a122c24385028203178c20686030d4103ae34e864708d2092a04ec48d01bd01e62f1840d0c061a72030c00f00c2495c200966d0872178c03c861501660274044846908fe1afc31880cf0a2a54bc1578a2b070e58cc20b8c0f0d4a50aa04ec5e300c2003c92b84012cda01e41d7843901661cf423f82790b6a02740e085411f2a16f410e8140813b01840079257080259b403c85b51f6a05dc2f183af0872003c92b84012cda02cc39e847f04f2145423480890b6a2414108942b04ba4acc7da86bd087218541d792570802475c7ca952f11de105c080875b0ec6364a03cc00f00c216d405985a30b3a10e423f8e69246d018600780610802294407585e3086a187430a84ab0976570c04e892d016611fc03c86bf0c621b9ca97868480f3178c49680b30b6a003c1198fb500f205048f081c10376040c1a388f7025f052c16e40799f6a))))) (q (q (q (ReplayFast.packedGroup 6 0x17c0cb85e30eea1a7420e8115083200b430787151c62070c2f695fd28d2015403b81c1020603bc2fd863e822b00b430785ed2bfa02cc200811500a9017e00785e30b6a0074328805f01ba3dd2092c0dd016502767d6815b1ec1017e2f6800f2bfa005400e870904e2017c04e80ab022b4bc42d2859d0bda57f42008021037a07e204ec00f00be00742f695fd002a1af404e405f84e2178c007801d0ca209bc2f685b52bfa0054384871d0e3602ac02f40ef817a12b420f80ee821f436453a90d48207167436085c305a251a405e82c080bf4bc4043802d0c1e16942c785ed2bfa10042f0805502d24fe48fd805f03350276384946902c607442f1865104de00b43b8869d0c8e1074105895f00f601d403f8397013a122427f401d803a09c4080c1c125e103ae20080ea81a304d43d1850680ab1f4c02a95af28d20a8c0e482a901a103ae07493d680c3070c0bb401d8bda57f400a8061003a11941388087087a4bc411a842106265afc0f7810125a603ac03f8020820309c40558271007e018400e8087084217b400795fd002a10f4232831325e25afc2f183930a361ac411a81f5039207bc53e840123d6141a075c047086a119408a861e81af32e4347858b03e208cc3bd4021854e0adc114401d80c217b42da800f2bfa005437885e304e2021c21e92f1046a00fc0aa801d14a24a4c24980d710360f5c30f8441004243bc878909f024a174a010d0d921aa29d48a1401d84e24bc40c0827125e205542f685b5001e57f400a801d0de2035c13c8a7d14564e2401040d7a2de45ec0c29174804310040928dc51b1a1d840b2401d80c217b42da800f2bfa005437885e301ae18240f78101008e5854010858b021e03ac9788155069e040c30f8639003a049687c805780ae43ba00ec10d0039043e38787271f320a6c15396e881d717b4afe801501ae1824080961500424b4c528806103de181c075846908fe102c24396bf0a4a13dc36a40eb820201840754101801e17b4afe801500c2035c30481ef120a09c401f969325aa40a404395590201043664785b1192d040e8909125030a448a080c0ab0802303a06bc0610bc6037406b80610bda57f400a85e3086a2944080808908d211fc20585390b5d040606e80eb852e02ca06ec43d2c95035e030800f01ae0374053840127ad037606b8061001e16d405980dd04663ed47ca8f87071e0f446d340dd8072178c955861925aa40a420a8db705a21a8206bc0610bda16d400795fd002a24143cd869f03de0d1ca1582a505460a843bf82e50c264e247da827b01ae11a423f80a70816100439685150a72159206bc00f0496191c9f682d080c317b400795fd002a178c2ce85a30c021834030846509f6022406b81630c92082c35040d78bda16d400795fd002a00b430785e30c0218342ce85a300c213ec01081ed120a043c42a8fb480f3059403c88ac813f0ba4a344061801e16d4030809b81563dd2047c60f0b4616742f695fd0e4e1c4405581330a6238c4047816b259a0d24a3892c502a20aec19b946a811f09dc15f4061801e17b4afe80150c02183404d80611456058c9c492070c8d01862f1800f0bda16d4afe80150c020184306808f0137178c234847f0d2a1a72047c5a5080218042c7808f27120abc02a408f880202cc978818102ca08fc6e180798ec6363a030c79b12120a8c150938901d5017e128815e80af15ec2bc9170802b003c2f1801508ca017c02b86510e862a0434e93e71156247a02bc5e300ae003c06b405780ae029c030805700be0054232800f0b6a178c05581431f6a215c2d1859d001e178c0fe8465044a058c48a82990c9e1d2c06e406180ae029c030841500ae00e402f801508ca003c047860b0822119451986d3013659d403c409b9b6e07bca4081bb1015023e2f18a810c2e5c341198ae3020501e6405950c80c3105402b805f002a003c2d180790c225b2c35f874b0e8e51a403080a70201018616981c300b6107c244848d0a01015e007805f002a11942da85e300ae112c0308089099a1084086892d0c2a187411991e1013e06a49e3808f0802294402395c3253e05040e581f2811f08cc8f081c1011e026c4728c0a8137026c0eb410d8112108400785b50b1e1694086409f92ca5b2c59882df0cde5524af3405780be005423285e300ae051c16d81250c06182c0f581a9013d051e02b841100be00540a386030c1606a404f92a2828f015c00784350802017c00a84650bc62a040a3861704660ea416f93d6828f178c23293e3001e104434e874728d213544fb41258bc603a202fc01500be1944ae840dd81ba1a1206cc0d90319017e007805f0bc6035e2da892d1ee9026e7d5857b1f59017e02f80a7001e026c02f85b501ae180c05581431f6a01fc0fe40d780be0054232800f0bc64f8c34e84c30e8e51a409280150b3a168c087800f0b6a178c0a3861101ae13ea0a3c01508ca178c9f1800f0d3a1d1ca3481df0136017c9c58415001e135423285e30d3a04d4080856b120a53942448077083d026e04d80a700bd026e02f80ab01361814301800f0b6a3ed40b88143802a119400785b50bc60e4c71881de824b077417484152715043e2f18087087a13ea04dc01508ca178c9f1800f0d3a1d1ca3484c300be0374055809a81bb089c112950d2cea016c09284e30182043a04dc5b5001e) (ReplayFast.packedGroup 6 0x1b0c3ec40db80163e22060c69f029902e60b5814e810337646ee875f1b85016e0f78cb90d56492a02cc28b2b624a94076959d05fe1224159946880af3c8cb78857b0af24562011cf890027002c7c34011804659b4011843900b200444a481210872108c28b851528d21852008c01300f60044009805921be008c21c80b300ba015c08a80c10c2a242c2f385e507f2034202bc4390c2e53bc30d859d0b46179c02b40118026004403d40138046003c00991f111ea1afc3a6867d0cda19ec20b846b0872003c8f895f12cfe049430a4013804610e402c800f0d7a0044235824f0026131435e84390b3a168c0ee85fd246e07f41c94013801e03fc21c86170c36168c02d80128023003c0118011023602ca008c4392972185ca77861b0b3a168c21385e70021016e2f382f90dd60acc2e74057aaba528c29e86eb0f4621dc153829280231af4482921d082e00443d192d68047016c080805b004601640dd81c1038602e4007953f072a01ec47b808101c20c3c0058057035902e6059800f2a7e0b7c48296cb01c60ea433885a30d460ac41ba84e701da13fc03f80f1068e04bc0a58baf05ad016e0118059001e016c21e92f1015608d4af8861b02d2185c2f382fd0b4a168c12784010026099a02dc05b0046003c05c87532cfe1d3415782a10cda1b9c2e290b50166003c235807b11ea0e4c3088cb900fe225a05cc02301b6016c0598039001e08ac011846b00b21af4482807b0172039c09a80eb039a089c112921d00fe19c435180f109fe23bc27382b1024503ae05980f101d6002c13e838f1f1103ae05982831f0d039e48286110bfa168c0ee80f1216a07f41508393109e23ba02dc02300b202cc02d800f0c2e168c075875325620e1c3a682b1054219f4273811d052604a40e280e70fa103c60788f94823b21dc10e80f180164352075c02300b2016c06dd1f100f743e4005910280b7003c30b85a3216a0a843a982a32926241412980f10172087c19290be80470164007805b087a4bc411a95f10c3607040b48179037a185c37585a50b46093c00991f1123621dc14982a725ce135c280849320c6440c01190028027524c00990df217e5a6410f405b80b201ec05980db023a03044b2800f04564af402e805b2a7e0e2c0e081c3072a085410c82db15c603ac158947707d246542c486810cde18549ea84110926131c3818081114e1faa08ec12501b702cc007805900f652e430b8965255e1f2a040c8f711fe5a6c2bc811c80b72414b65866f0b46185c060811b12ca47842e0942b00b501ee02c800f0102093c0598131042a089411381d90182003c08d8039257a01742f6807f00f651dc8ca85890d0219bc33d86150e9a10541b981e52b1e131c06d92e905fa1302098c081024b045405941238a9e47e208dc1150182085490e83f90cde4654a3b4115807207740f140ff8ea61d34150866d2169038e0a992d28183103420d40b9836a03f2040c00f2972185c2ce80b3042a46543e54061a04245948af82cf2171016e1f784ef23b5016603080592c0e38c40058e6c80b308cc30b859d00b22b340c185852b4101660309607016602041cf81c300b6543405c805901e102e605c858080b302041cf82332c0e0184059805b2a1a003c12780390c2e074402c81e10b465b2c2d2839f001e54fc30b81c106b60bfc33e928301c5016e04083a30466581c03080b3073e016c007953f0c2e168cb6594750b4a53bc08a81bb0382093c90082bb018251c494180f101c7003ca3e827701c632bc0058893205e45fc1209128810308ccb0380610c2e168c0078081243a07841aa838101fd0206119960700c202cc00786170b46169404082b1054242d408a80f123e21d34321867d09ce4a0c3e8411582f60d9a040d60700c2003c3a9808101ff47c4078cfb500163efa040c2332c0e02cc01c86170b460c0409a90b505b20af4a46835d003605540b580810ffe13d415f800b1f7e04e40784061ac0e018411994b9121601740df4061846653bc03084390e5d018607f839f07464bfc11994b901660fe40f291db041e018207fc2330c2e1674a5c800f01fe0abc2e081150f9628aa07fc2330c2e168c2ce85a50b1e52e40078753022a465490e87cb01fd045610a80b28183030409382f681c3059c0704109889a189a081c1310a8903be361811a81d70b6c27c407d87fa01f206fc59d05f50376228862c813f114c2a6409d8872487a03bc2c905390026041800880bf1aec8df4055858609fa016c0830f8d007615b82b30496088a00ac109035d003e2f6800f2bfa178c00a801d0ca2017c3ba802d008e169402a84690c8a0db4ae1858b01d2220202ac02d0b4a0a5c2f1801d005a19442d28124805b00b4053800f003a17b4afe801500be1dd42f1865108d21a740cb80ea805b003c00e86510bda57f400a871b00be065c01685e301ba02cc01c87750e2a015400b8915083a11949558647039a288c34080df00fe2cf202ac0390b6a003c2f1801d0ca203742f695fd002a017c0cb871d0e361a3c19889d7038206ec0d8889d013a3e52016c01d0bda16d400795fd002a017c3ba81970e121c7432885e302461a7420e8115005a17b4afe809f015638c2016c00f0bda57f400a801d0ca21c74384805f032e178c3ba869d083a045405585b5001e17b4afe8015003a194438d871d0e12)) (q (ReplayFast.packedGroup 6 0x316059804714520fcc58c846300c6522cb0580ff0822031400f812d048a12f42b8936723aa0ce495980ed03ce22e408a40c5ac1650b406280ee81ff02241f9804707960f242d380dc81df137ca458463163203bc4048213149a03fc366895f27f24c5c2e340ff8f1e06e43c640ef831a0b7445c8bd2818b50b426f84d72c16522c23183a501de03140ce88092abe02e409b970a81df50b426b960b2916018c58c808910ea556408e85c0803f11841f9931b097a04b438284130a0e2224366801e819343fc0868f77086e0da407790d5019206044f692550b1e167c0f381dd01fe088478d8e191c2e0cea064c10d1dd63ddc077836921aa10dc064817915b227b42c781e703ba088487d8bbf19261bec18c87ec81933ddc06480a320b20da486a802f21f604943d389bd0216562c99a4125844245e49f09022819304347758f7706d24354077810d01d603248c087330df6088465f8d13145607648f08d651b5a0c644838c3902d247e207fcc93177e0c6419387ec81930da486a80ef086e021c02383f326364674a2285a70956037407f8e9b0192395207fc221233a169c2cf80ef086e021c09180ff1fbe4d348444123803a048c34240ffa33a0da486a812513da03fc87d4125849e0774648808d12322efc0ae917e824711848e9873f0816005c3c540dd9632522c06e4121a5620d5a08ec70d0a1d046e38f834a822b3234664825b19d504360558f768173067c17780b881bb118c031942d2c164f24276858701ba07e2080c1dd282103fe285815502fe0c8c86a40ef845608b436889ec81d7432487e80ef01fe04048b080eb1e49040607f80ef0202028c8738eef2cee3ff2080c0ef016603fc04980e081ff443407790fd00163dec1b490d9045a43cc777822107e603c6b6b919c81df02ac7bd40eb800e00c4afc903c81cf49b402e86ad1682047c02e84ed020e0e5cb3440e3845a4362070cfa3000e3ce206ec40b0f0a1b940a4839281b7093c69540d581aa1efc29b40d7a65a00b63dc802c81a329f43cd82e50275023e1f98dc281033d547e281591ed501fe4258843113220f406e4065801e3dfa02dc46300c61cdc222857910860194a33883d047616ac53093cf07dd016602d80a31ef6016402d80a31eed019623180630af2114439b884b1086519c44c883d0b56494c1f784090ab5016603f806500b61d5c00780590ea659fc56d94ad014e069c530808114c21144018800b294a163cb518f748103002c774407f80b61d5c00780590ea652b40d38a6100f7002c870405980ca15e402c407380164452032c05b001e028c7bf4061801e440202dc757002317b4afe801080b31cdc6fb405780fa5b2a008c01100b24bc40c09607046a015c52897070dbe4a5202bc0592c0e015c86f90cf00224bc40b4843d23f606cc0078adb0382093c1c4818115be06f40bc8155046a02ac01f8087142e2ce402d85010a0e041c20083db00ca21d420582bb2d7e0b9c10c80612302455c85e8819211501860aa806103b63c8c0189473208215d481d405b8de24fe453e80c11176163c220805b2302455c8c2849d2115016e0308073294a00c4791405780b2581c00892f102d210f48fd800f049e060456f8179038208d4055808715b6027435e869f27f24b942c785a52926038c220805b00f6015c31e90d480af015c039407b821a5a6402b829080b703f40ed90be80b3004402c87210e1e10e402d80b3007204d403d83f903c6563caa38a7d0a7212a4342946925ce0a54a9783e315460e4a02cc05b0166004403f808100b201fc094807b22064ba41fc850711ca22ba02cc1290072035c02c4081802202cc02d808115be01fc1b6813500f6285c1fc850681030044059805b00fe1c8c1b6813500f60fe406d407f807229f40f1807a80b702cc02d808f010201fc37c408180b6023c0be80b3007204a425880110e421c9c387800f010225944a492e728d21a14a97803903c61712040c05b01c20044390921d120a0202047c01100b61c9c38780b3001e2b6c04780e700fe01d404e8331038206ec4a48ae329f22cb4158803901a2535caac40e780b6004439087270e1e10e40598039001e039c0e089651292275c2e380df246e0cd2073c05b011e0386007801115b6027645687950ed61d8c705408f80221c9c9fc8a7d010302cc00886bd0e4200e4007879b054609ec0f185c708d6037c91b809d099617fc0a6405b8166004400780e10382070c047819701ae016c03f8adb0101016e0078adb032e2cb40cb800f267e11ac071828d0ef60a1c02d40d783860704391871105161b64298858101da16942ce807f017a03bc59e408f81c2070c00880b3011e2b7c0cb80d700fe4b4c07540d7832e003c56d8b2d0072078c06b408f81c200440e180b30e460e8c3cd808f00fe4b4c06dc5070e720a52047c23301c200444eb81ef074602cc3cd8711011e036a06bc46b01ae038e306840b213501660bd82330e22016436c40e18022038407180e681d7285c28340e7801e2b6c09c88ac811f02cc01c81e3002204d401c8233001e20d456d808f001644049548e072061038e008869f016600e40078a7d03c609ec23580e30e5a1b8420584cb0c260532071c01114fa08cc09c807281c302cc00880fd001e2b6c456803914fa078c01140db8072003c2ce80db1f0e078c1fc919507da) (q (ReplayFast.packedGroup 6 0x4c6c8ce944520d61ab424980dd201a0da485f815d0a66041442f81690fce42ca082c3f30aea302206bcefd225a15d42228237223a1f94238803121662114a1d803f104a044495d93cd2ae241aa064c00b008228a4861408fa8b2023c53a408d80ba1f7a00ec0510042433c075808d0039027ea318845137a207c2ba850b0a6a03ec0aa849313da50f4115923c811f08acaec408d808210dc8628445010e397405580c9011a28a41f98efb233a511425d80dd2012020c025808f08e62a9404f810b21990236222800b224612d44e9808d2879032686280c90aea023a064d0c500e7002c861401d819203ac01090cf00a2431403980d7020a44640518e5d1dee40149ee801d11b9041608290c480ab0e940bf8054820b1114a9e40d781d6008406490c1218a15d4222940d1dc501ce862844500e6002ca9d8ef8819302ac028407782f204b425e811c80ab046ca0340519ede008606480a300aa0144876807700aa035c028802101923b9c08288dd27ba3fd2082c00b21c200fc341801c81cf2bec9e840d78156032602880c8817f543405f40cb8a22064c06b407780aa438c028c00701ce3ffc09280e700a22134778405181ce001c7ff80eb0042049407395fd222611140558133007201ac09a83f903c6551c1138077020a04642398843236a025499680511cf23a745c88c75032a06cc0dd9639181a363c69280cb05920d8c08b823d2371046605581931ed104161fc81352a8e01744718b410186135c1d094190209039e092802100aa046409780e7007e06044b3822b23ce1732073c0eb0042049408c812f088a060401f8967045659dc09c80e6803b060401f89670876021c230801d06761a0433781cb0bd216e42c691ef0d42079c15a88752c025aa208dc11b0e3e10ecab584b90a1e1e2c4588120825f02ac08cc12501d6008409b812f000e3cfc222940709720462097c137024a03ac003812f088a54ec74f41418282051e0058f32828300e41fc81e30b26545467a4137ac46049401080eb025e05042229417026d050e0c9819482830e94a03849303061114486818f032904be09280eb004222e42228139025e0fe411c8cf4825f002c0974139aaba1bc41634137aa263d5a097d5131e95049609290fe80d30ab41558069081d04960868007025e3fe203bc22502da1464a38950d149a067c486402180aa03ac0108077024a40740518fa4824b454c8ad8575024a57f409b40db8482036a09bcf090016452c746822108ee57e46598843005e267c51591b520f224aca0d90b6824b02ac7d240778042441c07580770aea11140038021024a588c09b8ec508e2211442388250f524aec9e68fe3092605e4096965b2a823fb486d815b184504de2ba8445109a002c2398dc3108a209495d81751dae04b45ce81170f821f2490188b713be37cc27a84ef1bc637bc24a80f909a1049605580eb00ee0084092813380163ec2092c3f90fb501de87f802180aa00848728133004201dc05580eb00aa028ca3188470f52210c285857515f6111403d91b51dce3fd4025941b02564f741108ae72b0a42740c7823b11ba01c401785d902d2118408890550c9653ec47889008043008409980eb088a01dc055866a804304cc0928077007e015434180eb28c6210c41e84450aea04dc010940d01cf544c7644021846205fc180850b0aea00fc22280c7025a54041458021145623a40fa858f08ba039c77a4137a8c61114422882505024744772413380aa438c00381331ff100b61d5802d24e904ce092812facee3baa092c0ab00ef3ddc03b80ee824700b447640779ef2048c06480071eee03aca318843236a15d40358077026a049203bd46310961e5c3f88845137a00e4035844507f204d40f1821904ca164c1639335172201dc2eb4123ac46032602a8f72818b04bc0044055818a01540648101801643d2062c0c5015603140208a29020104764f693492879040606280552bfa032408080ea82170fcca22919d0d5a12ac04384370b3e048a080c3f32bb604047949097044200bca3980a3208504061f99445233a1ab40208437010e03741f994450956467435695db086e167c3ed80871e3e423c81b8221005e5b54091918c81cf0e946cf8b9d156a045c164855f244620746ea40c580aa3df2052ca3f247e0fd400e80e680ab015405580c480ab031406480eb00aa495422289d3011b06044f6822b078211cc052813280ab0324075811d018a0da4222800b00aa08ac11689ed228605542ba850b030a2bec57b85ef26bd01560058445021611d442587f11dd208841328055011a342202ac9ed086e32cc61181dd0202015427b919c826750f49238540825f23242ab932c823b03140208a29018a0474064812f01d504c699a958b0b7d04be1b48437088a4c6c1f9919d0b1e04c423a8845137a04bc99a8ee520a621247f94131886e4c6c2ba812f9ff63bb4424905a823b028c062411580161f82062c0eb0192031407780a700d6111409a811508ea210c8da811d024b08b445c8f811e5a0e946cf8b9d04b22ad49f5411da49a3de401d844508ea212c3f881e30432097c1328135014e0fd41c58f811c463cb412080551efe0614378850e822b49342ba8f788217002c2ba90f080ab34245ce81dd03b237c46ad869900a903167c080c9018a03ba07fc6fb02ba0612077c00b1ee9) (ReplayFast.packedGroup 6 0x543c06080c310a63caa061d50f10a63d54120932b07f23d4412785751a45030600588531e9502f62bd8206813700dc086809b017a3cec79595132656045a05ec44910a63d0a04dc00b1e963ccc6568fb080270e9402e8461121600e413a83f911c602340f19477275a135c26f950d0c62004a01bc09b006e030c0084037813605ec0948037021a004413a85810932006c32d80bd074a071407781e326560fe423088e3011a089c38386cf2a8e0304a3b40c3979a006a060c7450025026e7bc809b001e0434077932b07f2093c79680a51a4615d47bd40a584823dfa04dcf79017208e4008865b003610fc086809b00ba11844858129006e09d497481e307f24cac471808d044e0894a3b84d709be030c52680a4817322e47be40a58c6618c4230890b04ea02e425f93c9014a1a1401390d9081615d44e740b98a0e1df4364820d0b5248cc06c81cf005627344e7852913c50296230890b097e4f2434280270dc6102c1c489c7138606cc18389208137026c086409d949a1e2204dc00b1f2a002c546832b00160b2c7d8407f8816009a00dc661001e197a009c70d004e1b2434282f1071206cc1ab81d906b100460088013257a006a008c01b00260044995805880c3077c265401b803601cc862801b8036015e005809a80371adc0098061255243ba009c013003602ac7c7401b81824934008801b0182015c00995fd01560fd4053932b00ea3f0c79d81171f9211d44228843103e20f403f80ab26563f240538f3b0076078c11383f500ba2d0406184c909ae15740c98f6901164ba47a987e921b602e420880a480ff01fc7e740758af615e48c440578156006c0098132803743fc009c0ab0182493400880570182006c009932b01fa01d43798f8a80eb00ec0f1875700fa37d453e807480fb1ccc6fa4057a18a006e008801b0de63de200dcf77001603041fe80a7026a00443ab811b0a8e047404e807d0e521b843718a7d2cd2015c85a8a7d01a20a8c150852d0036092ca46835102a209dc408409d807603bc0f1807584f60ff409a8757044a01d4ade95470a0a141c26f84bb02161ca436e809c823b0ff46ed411b80221d5c39988b91119045e22484451e710306055810d0022030408b800b224e4cac1fc87dd2269045e0608f85021a001c0608f2f0223112400594572a2611cc7c380011e8a210c99592e9236a095c7c640e18b261e72060c0c1021a00440058fb126560fe43ee8fc8818303047b9407f848201fa060c0c1021a004408b932b07f204443ee80e082230fe499587570892044408cc57b1b8504467bc81112a26370c2bc8f50822f03bc08640c181822f3c08680111f26002c7ce932b1f4611142bc8475109600e43f881e304320952060c10d00221d5c060822d00163e5499583f9125d030608b8007021a050400887570892046499580c12a26164c7a883291e8d046600584491f2a1bd4163411780221d5c399810d1ef21bcc2c98ddb25020fe4447832b10964dd2060c3f9267e5574b00955703c20764060411182f604d406e80370972563a008c0ab0021005e7f78fe510324052008c0170022002c9958f7482170e8c1cf82ba820b0fa4a3c82c4802f02ac8628011002e029c9958f351f56003c9548fbc802f3e2400b80112656029c7dd8f351f563ef4075c2412351005e00880a708ca14bc00b91031cd61d0c87d955304d6247a00bc0110a5e4cac0539103002e0e94a8886c91cd603ac0824091889e0242082cf3506fe3eaa075c423018f54b48e940178022440c93380eb018e149c0c680111f7e14bc23280a70e86005c2f585e9020a104c01d83fd079238d494f4105814e11943a18017084622cc2138527087e06ec10d4017923e005c1c1890c81d741642938011020a00dc995813507fa4a5c25e8923079a104c075807d04de42d2082c0112a6214bc2328135014e440c3a18105074a05ec4868e6101ba06ac8e9891e820b0044881843f157a04d42a4806b11fe435411c810b020a1cc47be410b836607044598425043504165e88b490c9a15fa075c03705b20b8c1ce40dd851e24ca06dc57508dd0046055801080ab112481f4011803a0db402a801d014e004202ac05507f204d400e800f0bda3ddcafe80db1f0a3e346e185751f1610e438d80dd0df2154ca5180a7217e3d142c780eb1eb63cbc0198493032602dc0ab8783077d036e2f68f772bfa0fe409a800f01b610e438d80dd0df2154ca5180a701d6124c0828fa71f463d2479885f125163d7a082c00f2b6e163c9d983b881b73ddc00780a7020a3e847d38fa301b63cc2082c3f9020a042cadb81111f82214c7a8411187f2370c2ba81111e6d036e2ba80da82170fe405392e92b6e04140858f3902230904b2f410b9b8611cc2ba88431e6e3d948da92ec820b3f2c3ed8fc481d71c6c21c83f92a8e14f42838419084a145436494770b0e105a02ac0ef00aa007206ec439166a0e940c185172ac656ca02ac0a7001e3fe47c48fbd25523eaa00ec0eb0042433c00e8051225a037402a8041001628a4893405581ba44b472e8237223a002c89380ab1dfa015485f810520d6042c09e90b2821700c4222942f140104160558efd2a060bb485940dda25a44cc05580d70016037489340bb8a46108c05d8041010e39f499784b30b3e55640e5919d07c2163206ec041086e15d4285808707e6)))) (q (q (ReplayFast.packedGroup 6 0x4f8424981fb06de0b34b628161024e14044828d5681871124061935a81fb136c414953508da001c01883b71cba08dc722807328ae47442c9857b080a20ac867888f0e864d6c2f981a50de20aec526917681a311b4003800b01a203d6893964f200d03462368007013200c4ac380f501fa4edc24d80d120d503f626d846d000e02640188179025a11cc9db8843092646d40768501025624140c7856d0ef2071207ac46d000e0edc1d5823714c60cfc7f340ef88da003c00f8f6f0146026401885e1276e126c82840e788da112422280f480b3197c02c40e1888e111489b40d988da588a068d64f1fad0326232845f2055031e21d818123fe59743548513010e11941ff8a1f018e1282061c18f280604aa060d403100102fe883800f221102ee95d9060812b54cc81a408da8ae3f8a039c03101c1007e860808d003d017602e8104803f01ccae5801f1f150236064801f218d0216020843708c20fcc046919d1bf60212040c43908c6022428983130726179426d87a3289624e203ec447231d007e00f8ee280af011ca09926d09d20f2a00fc07321820254040801f07e61c14a2d942d2c162bbc03e80a308da397458c81a3033a063c26b84df0992003c05d8057021606cc053801d0af6308a053c01b0c621b34a4f4057814e21b402b8f8c80fb02041f9960b15de11b40078a610c66046400e401f897a0fcc382846300c62c64096801f14c24acc0d3862e803f04b425e83f3285a137cb058aef08da003c58c8e5d262e18cc00e801f0af60a1485f86f700f902ee29383991e89029e85f881f1f1a3d6c7c785750949020605180a7017e2bbc23685ed0cb6149c02887570af61bcc03e82450176118c03192b318460e64040906900b64e0203ec52700f902fe0538aef08c6018c967846d0bda196c29380510eae15ec37980bb9bea574c9d5866f2349029eb268f8e812b029c7f8895d012a397401980bb0a4e01dc1b490bf017e057447940bb88da003c72e90b30fca02ea05fc6fb030a432204ac95d1cba00cc236800f012a0da486490bf0df6027a04ace5d012a02ee0199134812b012c224946310860da48da90bf012a063c05d881720d502ee72e80bb24e5029e7f8895d014e030472e8033017e11b432d80832162007489a91370a1a15ec07340bf88da196c2a480bf28c600744f6884502aa05fc0bc881f0f7a42fc3f490468183029c4ae8e5d103600cc115846d0cb602fc2369135226e0dc400e40bf88da196c2a4801d017e44e4379809e817f08ac1b890ca814f25740208e5d07ae42fc05f90990f26029a05fc95d046a206a053c033219102662248098810b49b42d3811e806700cc042405d9bf6017204dc7f900ad017621a85a100b9008e1f98023114502361f98554810b0fcc22f88a309b649dc6fd800d00ce4abc2e083cb0cf610444a6856903561d3cab6812713f90176973869280af11142ba855c8077002c87b403388ca00cc1f98dfa8073002c7fb403387e61c1423084db24ee20a42dc8127010a26fa011d27700ce4aba009c3f3288a467421b808724ee160cb12401180ae00cc95e80110036008c009865a805751d42e282d1079e0ad49484023814e00cc92680330046004401592bd0cb500ae008801b0066008c015800f007200ec05590bf26563e2c7c78f4501fe3e3201dc1292cd2118402e890b07ea2d0438280ab217e09d499584df097a248c52689830efa07740f08f7b064a15d47c54039815600ac7c44023805602ac01140378f725642015c03306da00cc01c80ab0022006c32d80b91ee200ec0f1822704ea023426f83fd006e118451b86330c6204d4aa38705149a135c055805d249a026c11c80bf130628fc28381e103a249b420a877d005621dc17a8106817f12ec2758293004e0cf41c481b30619026e09a84bd1246040c4c1877d036607840ee831b08f500e6019836d021a004400d80330656196c05583fd026a551c13a811500163ec47998f950df600e40818f4b02ba06147d7926707b23d840c79675251a04ec3e78049250d00e600583fd026a551c0aa81b3030a0f647d74033814e00cc8608011003600cc01c80bf001e030c04d80ab0e3610e4a518f5b2a1e3cbc85f80d11e8a055c00584731f0e210c99580c081a302ac38d843929463d6c797817d2ab647fc24981431f19030e05580bf001e00e4008801b00663e2ca8780c3179a214c7a240c3807200cc05f800f2a1e3e2c797800b08e63e1c4228843104a4aec7a292e926563d6cb4f80c191a63e3205fc039006602ac79781111f1d0266223900e80734314019c0ab1ee6029c08680330156004400d80390136196c00980ee807300cc008801b0eae043401c80ab00ae02fca87865b049e1c6c79680ab014a01ac09a83f903c608642398d2716e2212c42187f1236a097c1318099063e2ad205fc0ab001e02e42cc80ab1efa112405581392a263d0a02bc0570219026e007809a80ab111402a409b88721c6c13a8233298e518459a940f2562145c28a94d90f121af4a34403780ba11844858039017d00ce05580a71ee6026c01b810d1e9e004479b8135089203047e2824100163eb49958fc100660fe40418e391c760eac00d8473292e419442185910b2a124c24b91b5068a141c99688150eee1df412788cd1a52348c47c8d268183003ca898fc2813700dc086809b001e) (q (ReplayFast.packedGroup 6 0x11b405f90a70fca443201ec02100723ffc0258005003e0ccc8884039ac9a0052013c95d0043028c00a95cb002a018c01f803d0072118c58c95fd08da0fccb05942d28b61c1426f84d7004228ac11492b523d6257c16d8051003618cc01392b30a0e029c354833d21b608e4186405188da014403a8dc2804300541f9942d09ae137c01f870528b6582c0318039007a118c58c95fd000a007c236805b0042006c3198a4d14c24acc40481a7036e051402c80a7047202e416e8bc517962ec202dc3f300ea088464f4059808e091425e8287047254e201fc03d00720054ae5846d0cb6014403e807508ea444402d910c807b0054236800f2bfa011c1f9942d09ae4c2421a806308c6022402e83ca80732bbc00ac005002a43a4002846d001e43ac00bc005003e4e0442191b524ea3fd200ac0a3000f3dcc002c00700163ba401f801703160054230803d007e005c21d80390892001c00294572a2611cc70980011d92210c06091b51dba031c332403f800e3bb404c8039007a005c224800708e621144de882525763b240bc859307724cd4249936d1dc900f600380648073001423680070cad0056003809b1de5001e01880592bf200142368059000e00c404d80bb002a00e4a2b84451ff900e623680070016032401e803901a211b40038146807b032406b40398a26021c21d81812cba0ffc2a184930bb21bc49e6882b111e17dc115803f12cd005605d800508da001c0188039012a0014018803908da001c00a803d0936536c2ba8ffc807b02342228fe0802b0164002846d000e02ec01c80d9010e00c4096803d02f201cc1458581104e540407680251456124c00a94db27960382039c07323ce15d407140e18aea15ec82040d9800a11b40038f2c8073026c002846d00b2001c00580c90176034423680070071035e81580d18062136c4bb85930442012444240bb800a110a04dc09b000a11b400380ba8137026404d80d0817702ec75e40d180ca02ee02c800508da57d4ae2853a81370904b1f4065800a3bc200bc0d9000b11b400780051de6005cb3680648103026ca314065800a0194776844708e62114412800525763b22032c5e1002f3a94002c017000a034200bc059000a005c026c0a3001657d47fb401780163dd4002c0172cda001200bc065000a59b400b80f500b1005e05193810062111c9db84932de2163c002801704562c642f695fd08da003c0408f7b00b63e0438d94d926b1005e2368059000a111c58c846300c64e0401893b7092617b4afe800f01023dec02d8f812cfa03bc959400580b2001400b804d2c0e03fa026c00500b257d47fd8059088e00c49db95f5002e001424d804d130e3f52026c0592bea00147964017800a035c02c846d001e0134082846d001e08ac032882125e205a400b95ab0175013602c8031088e57d49db804d09363fea026c22b1e5a20847ea4005814611b40078f7f0146039c02c9381108a2094018804d01ae08ac0708f4f0062111c9db84971c7238ec9c088470f52212c44c96f10d2e210c18085ed07560f0c7e0859115ce00141a2889f0fc608ba073c0a300624e044228825009a035c11580e10062111cadc93b681c305eca91404d81ce028c7bc80a300b200c422393b709364e0442387a910961e5c44c87f110860eac1e18221244a2b9c7bd8005009a016c4a28f71248603842ea862304c5035e06b805908da003c07e8103020b213481c410388da003c08184492001040e081803108da003c9db849b0bc24182081c05901ff00c4236800f2bf23cf207ec0d700b257d47fd80590062111c9db849b2bea035c07a85e11fa903d6afa8f2c81af035c073c0a300cb11b403240d7888e035cb78858f00624edc0518f7909361c2c7a140d781ae028c7b840d781ae016405180e681df088411d8a7881cf4e0442587f11ef22ab4070c44700624edc24a9381108e1ea442288252de21a5c42183ab071a164457392251ef6001402689e90aea142c1a287c103ee541a06bd3811096226422383c281a311b4007803a818711242228ec2818314640b983b481333b8c02cc01f076e016404c80e701a2433c061803101c2515c0c0843b00620edc2368237226a15e4a0f9659108a064c41290b324d20eea04cc0c30a26397404c8465143e0384043843b2cba160c13083928133030c236801f00b2001c0188099276e124cb2e80c081a31d5c236801f00b2001c0618031076e3974070818101a2039c00e93b708e65bc424988430b1e28049cd936b0a8246d438b80ef246e035c07a85b92a5d03d60059457224d03be7228e7b28363962068c43b08da001c0188e5d2cba5b9424980c701a10386236801f00b2588a06bc46d0cb503067c895c51f1d0166236801f0182035c007805881af3dbc236800f01820384061801f0e3600c40c080d680b30edc02c40d7a85e150202cc059219d0306061801f018211b400780312cba028c24980d181324eda060c46d001e3e44061800b01a23e1c22380c11fe10346061800b08da2b447c38467001e59ac1c2824d042654aa061d0c701863dbc00f8031076e03bc0739457003e0edc23680d72269030e7b7801f08da002c077800701a203d4005854900620eac2368e5d09b654d441480fd0106112402580c3219e006c2bd852f08e250ecb2c88451086211c07b8825236a06643d483bb2812) (ReplayFast.packedGroup 6 0x3a40578f27019e040e0818f87094e3eb2081c031001e116c07485e325be1e9441192bb22f23e2a067c00f085e116c2f18103019e3ebc7c38f6108a6042a067c00f08b603a42f192df0f4a4f8406791791f19033e007842f08b6178c08191791eb6033c09e9611046642fa067c219001e10bc22d85e3020603a47ad90cf027a07f485f80cf075d04ae088811b001d049e3d2811f88ca59bc08f4111824e02bc0888f7282532c448bc412780a204460938111015e3df2093c0bd02230444090c0af02420496b3b8f6e82230444090c121024702bc08c4121823a3a9208fc45b07a904760588010823702c40578ea4819f1a7426180ce8233004402e4117827a021a08ac051022359dc02d410f8156017200cc00d0032203497f410d889e0eb404188030bb24b7a085c2212cf10236008808c820f10b41ff40378caa116c3a18036820b0eac9a24103811614641c94101845a3aa207fd677004d03f60c580cc806f0dfcb418423106e00dc2b740f38bd603ca07dcefb015a027a07ac83f0041005622c801481e349b490d40ef845a4d3202bc6c300ad008622a802081c303849c540ed8fea003a074c653001d002622a800881af0eb4091850901ad039e2158481152e371c20592170e521aa41e340e3a4ea0172070c42f001d037e018885881b7164c4de882501b655ea06ec5db23ca473c0009621110d036e1dc86f1262103661208f6e81af176c120805311da18ac3d987351066508c2b44005800a385a068c005230d033600290d48193001471940c7800a3ef2062c0051c6d030e0028e6a8183001475740bf800a45aa05ec00521fd02ee0029116814f0014897409f800a44a204dc0051f6d02660028e9a812b00148be408f800a3ee2046c0051e2d02260029150810f001482c4081800a422203fc005210901f60028f4c80f700148aa4079800a460a03ac0051e3101ce002917e80e300148504069800a42ea032c0051dc1018e00290ac80bb0014775405b800a431202cc00521f5015600290ee80a30014871404f800a43f2026c0051ff100fe0029100807b0014786403b800a3eaa01cc00522cd00ae0029120804f001478a4025800a3e7a011c0051f11007e2c983ab0bb647444158823111e200cabd85092afd004e0028f76801717cc71783be800b00142368010800f1cdc00b4005801600140038ee68017004c00580071dd1005e32d801c8027007c00380131d4a01045148016804346d40624017802e001c77785751dd9005e00380c3002e00841b48ee4803f001c7098032802f001c776401381463a94003c013002e001a009c0130016005c7ba4013802e11b405995cb08c6001400f8221002617b42368aef07e650b4b0584df004a516c38280472916008c9d6863b0c82007465280e912be01e2011c017000a007c236801307e617b41108aef2c1650b426f8025008e522c38284d709922c6423180630112298440483392566063c0d381b72996008c7bc80170102009c7b383eb1ea1009e0238017000a11dc1e280bd07961b3403f926c804b196c33c801d194a1d5c51591a70ea60b6c1718078804712f43174017800a005c03d8017010e001400f800b002617b42368041086e008c92a82210146060403489ed0456062c2cf832b21a611cc42587f104aa39a419d90f8804710dc00b8005003e002c0098023089257e4239802f108a43c44de836921a6085c82b4023802e002c01540178046005c002801f002617b4013844904424f74afc8473047a00bc4258843108e41543f891b50f5239947318179278a01c407b80cd04ca08ac027812d08c24db42c080dd00320094b0e85a915824fdc27491da804f028c01180051fe9008e0208a29086e001400f801306d2008c22495f908e600bc42289bd07e64c6c8ce905304e6416a011c0a31ff611b400b80a306d2004c01386fb013e09d4011402787e6511424984372636391c7ec808500663fa40ac810e804700cc7fe4017800a007c00580170146008c80c95f52299008e00b8005003e002c009802724aa062c2c7802321a608b42fa4027802e028c002801f0016004c01c83692702211442189bd236a009a01cc0170146001400f800b205657e401780772105008e01d80178026001400f80170146008c01c844703162374027822114f100e601c8023abae005e0518023002e00e600290ea8047028c23680130bda001400f865b008210dc1f983cb2636008c00e805506d200f401c822101e208b486b40398af600e401090d8807b1d5c00985ed0e66001400f803d20722124848403d88da004c2f6865b0de6376a01cd445092646742c780130aea023a013d275204a54dc80840218026001400f8475108a207c4de81308027002c01080131dd100860098101004e495c01040278016004c236800f21ee009c0098005009a007a015c0a31fed009e236800f0026009c41c802114a2124c2d28435001657f4ae18fad1c623ebc7a592a101f6036c37894991f29009e236800f0016004c7d9802125a62944023843508da003c002801f0016004cafe95c309d238c47a58221270200bca3988471e661ea4044846726a62b9c1898049253e00ac06f40218026001403d40158a3e0e4a009c01500263bc200ac0132c9a00147734013802a009c0208a29002a009c01c80212bfa0fcc7ff803d0c4211840428dfb0026))) (q (ReplayFast.packedGroup 6 0x547c7962b1ea600bc9908fb0805300f40048eb5002a58ac7a985271ed202dc17580292dbe3f22004c03300523a9402b8f7b1ede00541fd84571bf6142c2ed842b01ca01f400485ab0e6a1cdc44383e711a24f7c006806704ea0fc41e584eb0b1e17cc378809d1f01015e7ba93fb1ef6142c041832f0f62015c8e28ea680af020c403403d800600f47b74037806e3dca02acfa91d56014639b807c807b00546148f73023a3dfc01bc0df1d490086b699274802b00640108015007a02f40b792f0802b00dc00a804e806f01c400180510a9200dc02d80110f6a21bc22a819300da005a008c24124ea4bac008806480a3178401ec021017a00dc02d8087048200f49ed8029009d00f6038816925e1008602880cd00b6004401b9537110e46d441f8009004249d4476932d11921424046803d031e1cd4037405180a2581c05e405180b600441b4801500ae015402840578a16013a02ac037005a0172023c0c1265600ea014c0290026005600a802900b5005600a8055093e00a40018055008e005202ac11d00520172023c03100962164040817912ee4bc40684029815e00540148031006621647b7403380063dfa014c0b11d49005603a8033002a0fec0578061005210ac22c805700aa06ac0db81bb0366017c03f8567010a011c91740858006024c275824f010a03640528f90810b09d4215962b0006149c61480450cf619643c4870d08160b74493407f8a0a15a43bb96ff094607f4a5d405f8956135427f405784ea0fec02f405587f600a422c80030ade30a4030827507f6015c32c401587f6068400a403380ea046400c8033006e0da406680ef00b500ce001803f0032016c93a87b3106656fc02a95fd006602fa02ac7130066015203ec04b048218aa03bc3f724ed01d67b980af00a101be22f857280db142c9e1404587f60112030c42b07f658da02fc51d0089015e3a08044802b10ac13a80330052116404593c10a3e005426a84dd28821b94022c04701e212ac917404384ea56a493b943f008606ac452956c808756a4a1f84db036e268201bc003007d006e0018ef2801f004403a40038006003c1fd801b015e03b47be4029aa8e06dc9e3401b806e000c007842b07f609d490d85a7008e48bc25580430926163c4508033015e02c4014962b01064fec7bc801b1f021bcc7a18f59005e056405b850d01aa14dc134886710be218c44791b523661eec2f9813f251a034c20284070bba0dac07b8113012e1e440ff8e25038d00de001800f00520fec22d80af006e03b47bc8f7b1f021bcc2bb80e6806f003c45080028037046c007c003002601dc01b801300065a1400d84650022003c02e80710a1a016c04380c3044200bc019805527c212bc3d284230089006e2328011000601fc04c809f004e00bc0198039095e45e421187a500364b7a022c465021a006e0488743003500de001801900ee000c008800f06d20334038805d022e013a007c003001e1194af681a10a3e4f042b784d50e8e00dc21b8056806f004400784650a3e561c001804500fa008c01d80370181003e007801304ea000c0428054801f003c05e800300be004c022806102d2004440d822b089e011402e805b010e088401791c119b61e9c3d5818f137a1fc4132838b038a13dca1e858f03ba17e43788bb680c3013c008881b233a0774227805d00b6021c017822122f2336c64f87a50aa220bc9da405f80062a6c02c404388ca147c50f83b0806f00bc25740198126004405940038216041c037812d003203a432a800307ee136c4df9277289e1414b7f84bf15822414a154003820e006432a80e900de042c0888abd0a9202c4057803700063dcc0928f7c8007020c7558eb51d4e383c0808ea91d5a3a8c75883ab1bd6164c2fc815b089e1434443888b06c246cc417880323c650842ee85df077a017c0018190806f041c00c80e900de02c40578ea51ee604b42c080b52a9e124c9fd80830062033c22787990776208c416882f0f5a514c100844f105e0f4c8da826d236e4cdc03693e106de03dc16680a0803301bc021810b020e02c4057812d0a5e00dc1fb84db137e1c1493b80ed289e20a428284bf15821a0c00c956d05c642a201bc10b020e14bc03780b1015e116c08180611d4a00dc0188f72806f02bc0588ea51eea10bc2f1852f022254c422d812d023e03cc01b87a527c20864070946904423972070c615252a394ca134061808605ec119828b0e16581407091d900c1040e083810b015e3dcc057811b019e00c409281031f1d04460be84b90fa9042e08380af1ee601bc021810b020e02c4057845b022203a42178f271ede03a42f18ea5006204a47ba4111816202bc0968fc91f1e3ad422980310442336c0c98f692cc6291a085c107015e3dcc090810681ff03fc04f41078022003c05e811500b9033e7c396771f6101be088800f085e03a479380af025601bc088800f08b603a42f18f491f0a3e74017812880df044409580cf00de003c21780e91e4e00c40578f451e96040e093917880df0444067812b0096003c21780e91e4e02bc081800f01d202bc2178f270bc6144c083806f1eea003c018845b095d01be007842f01d23c9c018804b1f0e080c01b87a5219e081403740cf819e04ac0188111001e10bc22d80e90bc602bc7938f4502523d2a067c12b0062012c088800f085e) (q (ReplayFast.packedGroup 5 0x4027400f80b602bc7b7400b87ee010ca2a400780a6477406d8830800b5a1403d4001800202bc0024001800a001c0008003001200440399369069a557406686f10031001600280070052012c4bb8005000e01ac000800f002e58ac022800b0312015a00bc001001e004600280070052176c03e87370a92007a007c003018e58ac7d34007800e001402580010052000c00480231f163e44b1588df0bb63e140828f5a800f02bc004809f000a012c0008029000612e4582800f002d0016002810f000d001600380050002114c0148003010610c4b158011030e4da425c80ad04563bfc77b85db07564dc2008c007000a002407d4007800e00140588ea6800f008c002c0010012001cb158005013649340604005897a58ac0048035004e00142194007800200a400181230232011446f80b11d563adc75183ab0195000600080af0002001c017810f0022005e2a48029000602ec05380330082176c39b8a29021200aa008c001000e043c025801d0052000c007c3ab014e58ec03140078a9200a400185ed023a001c0248016800f00a42f685490006007400780070052232444d87b90021003e001801d0002011c0078069027a03f200ec0010a9200a400185ed007a047432e805b003a012421d94a30de20474024801901f901260148003001201cc01385db00a100f62a48757006700a400fc0030bda005a00cc029000608b401f80292a5203d4443400180020062006c0290bda3ab406788a11f39000600080331ede4aa47ba400b8052000c7d38f850bb60152000c11d008a515402385490052000c2f6865900023adc7c896771f4e12d454d94070079000601480030bda0114a2a8659023a0004753800b1f0a12d454d94071eb604f485f400b823a3a9c02580290bb6011422980830756007c9a2816d1eb5000601485db023a0114120800d0b5603943148895113626f441287b9238a4bac45080011d463aac0b685930015003612080290bb6000c2f6804528aa196408e827507ee115c6fd84530106024c46883e727be00340248067145218ac8e28a4d0e6a1ec48b68057075620142a58239049e22e4663405780523aac0778f92808f3d0c0578086808b00247bc403d9f363adc7aa8f6b027a3f2a01bc04b00a6011a017c00900b100a601480bd00320024b368058805302bc7be80b11d4a00cc0358c29006e3dba00dc97722c50056056801a8013002405780148013005405880291d4a04940048f72805300f47be4009805200f40048eb5002a00bc215845700063f3c7c792750f6e1fc4120808b1c82390c9a682210456098c1c58045081602e40b582f306b100be01e80031f9e) (ReplayFast.packedGroup 4 0x3000a0002001c003000b02a40518012800302bc0008f2c80070134000c007015e00040038005001e00a4001800900e6009c07f808901de0da40664001800a003c000802900060024005809500e64cac0758038801702b4003c045000b003c0148003000a0054008800700164fec00689771d6d002e00b85130032116450f80030015003600c8007000a00340078029002e006422c80d68033001c00b8029002a0044002800f0002000c06380c5019200dc06085db048218ac8e28031005a039439a86d70f621ecca1f88250f5220cc01d9319284216dc1dd83bd01f2120c2cb91bc800f005c0148005001e000c9958007018e03ac01d4007800a000c7bf801700524cac00a8011000e00147ba4017800a00047bd4015800a000400a88a1011d00569268005001e000c4509619018e0304010803a802300140008fa3004a003c01480031f4e02c475580e50b5601dc4b54005815e0014008843b001e00a4055818123fe1bc400a822d01f90056014800f0bb617dc44391b501c5001600a80af0022000c0024015800600fc014800f2cee0052008c0010006443c000801103164362008c0112c86005c0008019015a3c1a00cc00f005208b400780dd0051005e00780010052062c86c80ef001e00a4000804b000601e4b21801a8023)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38664 : (runProg 6 (evenMask 217) (s38664,get4 s38664 0) p38664).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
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
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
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
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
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
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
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
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 20] [24] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 20] [58] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6171 := (m.poolC false [9, 12] [58] 0 0 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6409 := (m.poolC false [20, 33] [24] 0 0 (by decide))
  have Z6411 := (m.poolC false [20, 33] [58] 0 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6427 := (m.poolC false [20, 45] [58] 0 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6437 := (m.poolC false [20, 53] [24] 0 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6703 := (m.poolC false [53, 54] [58] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h6 h8 h21 h36 h38 h52 h56 h72 h80 h82 h85 h88 h108 h112
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s38664 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3574,(R (R Z7105 u21 21) u85 85),(R u1 Z3 1)⟩,⟨(R u27 Z951 27),Z4398,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R Z1867 u116 116),(R Z5141 u112 112),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2790,(R Z5857 u56 56),Z2790,Z2790⟩⟩,⟨⟨Z191,Z3794,Z7260,Z191⟩,⟨(R Z1331 u18 18),Z4542,(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨(R Z2058 u112 112),(R Z5293 u112 112),(R Z2058 u112 112),(R Z2058 u112 112)⟩,⟨(R u121 Z2942 121),Z6496,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4098,(R (R Z7610 u21 21) u85 85),(R u91 Z546 91)⟩,⟨Z1500,(R Z4664 u112 112),Z1500,Z1500⟩,⟨(R (R u108 Z2272 108) u112 112),(R Z5484 u56 56),(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,⟨Z3181,Z6830,Z3181,Z3181⟩⟩,⟨⟨(R u80 Z712 80),Z4248,Z7807,(R u80 Z712 80)⟩,⟨(R u91 Z1592 91),Z4994,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2461 u16 16) u44 44),(R Z5694 u56 56),(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩,⟨Z3305,(R (R (R Z6970 u6 6) u21 21) u85 85),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3620,Z7136,(R u65 Z29 65)⟩,⟨(R u52 Z1008 52),Z4436,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u101 Z1899 101),(R Z5173 u112 112),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2806,(R (R (R Z6049 u6 6) u21 21) u85 85),Z2806,Z2806⟩⟩,⟨⟨(R u72 Z380 72),Z3835,(R (R Z7324 u21 21) u85 85),(R u72 Z380 72)⟩,⟨(R u91 Z1379 91),(R Z4572 u36 36),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2138 u44 44),(R Z5376 u36 36),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2974 121),(R Z6714 u6 6),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u80 Z592 80),Z4130,(R Z7652 u88 88),(R u80 Z592 80)⟩,⟨Z1516,(R Z4696 u56 56),Z1516,Z1516⟩,⟨(R u101 Z2320 101),(R Z5535 u112 112),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3201,Z6872,Z3201,Z3201⟩⟩,⟨⟨(R u80 Z754 80),(R Z4286 u112 112),(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u80 Z1642 80),Z5054,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2584,(R Z5735 u112 112),Z2584,Z2584⟩,⟨Z3339,(R Z6995 u6 6),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3670,Z7166,(R u65 Z68 65)⟩,⟨Z1158,Z4472,Z1158,Z1158⟩,⟨Z1958,Z5192,Z1958,Z1958⟩,⟨Z2850,(R Z6090 u6 6),Z2850,Z2850⟩⟩,⟨⟨(R u65 Z447 65),Z3875,(R (R (R Z7568 u21 21) u85 85) u88 88),(R u65 Z447 65)⟩,⟨(R u27 Z1396 27),Z4602,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2160,(R Z5414 u56 56),Z2160,Z2160⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6742,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z647,(R Z4162 u112 112),Z7696,Z647⟩,⟨Z1538,Z4730,Z1538,Z1538⟩,⟨(R Z2378 u112 112),Z5596,(R Z2378 u112 112),(R Z2378 u112 112)⟩,⟨Z3240,(R Z6901 u6 6),Z3240,Z3240⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4320,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1752,Z5085,Z1752,Z1752⟩,⟨(R Z2642 u116 116),(R (R Z5768 u36 36) u112 112),(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3432,(R Z7022 u6 6),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3743,(R (R Z7225 u21 21) u85 85),(R u65 Z126 65)⟩,⟨(R (R Z1225 u8 8) u56 56),Z4510,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u101 Z1996 101),Z5245,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R (R Z2911 u88 88) u116 116),(R (R Z6406 u21 21) u85 85),(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩⟩,⟨⟨Z498,Z4060,(R (R Z7588 u21 21) u85 85),Z498⟩,⟨(R u91 Z1428 91),(R Z4636 u56 56),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2207,(R Z5450 u56 56),Z2207,Z2207⟩,⟨(R u121 Z3137 121),Z6771,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z694 u16 16),Z4198,Z7760,(R Z694 u16 16)⟩,⟨(R u27 Z1554 27),(R Z4927 u36 36),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2407,Z5645,Z2407,Z2407⟩,⟨Z3271,(R Z6923 u6 6),Z3271,Z3271⟩⟩,⟨⟨(R u82 Z924 82),Z4360,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1801,(R Z5111 u56 56),Z1801,Z1801⟩,⟨(R u37 Z2714 37),(R Z5788 u36 36),(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3486,Z7048,Z3486,Z3486⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3579,(R Z7112 u88 88),(R u1 Z11 1)⟩,⟨(R u91 Z964 91),Z4410,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1885 37),(R (R Z5150 u36 36) u112 112),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2794,(R Z5869 u56 56),Z2794,Z2794⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3811,Z7270,(R u101 (R u65 Z233 65) 101)⟩,⟨(R u82 Z1348 82),Z4550,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R u121 Z2100 121),(R Z5297 u112 112),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2947 57),Z6546,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4106 u56 56),(R (R Z7621 u21 21) u85 85),(R u91 Z555 91)⟩,⟨Z1504,(R Z4668 u112 112),Z1504,Z1504⟩,⟨Z2276,(R (R Z5490 u56 56) u112 112),Z2276,Z2276⟩,⟨Z3186,Z6845,Z3186,Z3186⟩⟩,⟨⟨Z716,Z4256,Z7834,Z716⟩,⟨Z1603,(R Z5002 u36 36),Z1603,Z1603⟩,⟨(R u121 Z2525 121),Z5705,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R Z3313 u112 112),(R (R Z6974 u6 6) u88 88),(R Z3313 u112 112),(R Z3313 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3637,Z7142,(R u65 Z33 65)⟩,⟨(R (R Z1040 u88 88) u116 116),Z4446,(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R u101 Z1904 101),(R Z5177 u112 112),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R Z2829 u56 56),(R (R Z6056 u6 6) u88 88),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z3848,(R (R Z7331 u21 21) u85 85),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u91 Z1383 91),(R Z4578 u36 36),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2144 108),(R Z5380 u36 36),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2978 121),(R Z6720 u6 6),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u80 Z602 80),Z4135,(R Z7661 u88 88),(R u80 Z602 80)⟩,⟨Z1520,Z4704,Z1520,Z1520⟩,⟨Z2341,(R Z5550 u36 36),Z2341,Z2341⟩,⟨Z3205,Z6882,Z3205,Z3205⟩⟩,⟨⟨(R u80 Z759 80),Z4294,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R Z1654 u88 88),Z5065,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2588 u116 116),(R Z5743 u56 56),(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3353,(R Z7000 u6 6),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z88,Z3692,Z7180,Z88⟩,⟨Z1194,Z4482,Z1194,Z1194⟩,⟨(R u37 Z1962 37),(R Z5215 u112 112),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2855,Z6157,Z2855,Z2855⟩⟩,⟨⟨Z471,Z3881,(R (R (R Z7573 u21 21) u85 85) u88 88),Z471⟩,⟨(R u27 Z1400 27),Z4610,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2170,(R Z5427 u56 56),Z2170,Z2170⟩,⟨(R u108 Z3090 108),(R (R Z6751 u21 21) u85 85),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z663,Z4170,Z7736,Z663⟩,⟨Z1542,Z4906,Z1542,Z1542⟩,⟨Z2382,(R Z5608 u36 36),Z2382,Z2382⟩,⟨Z3252,(R Z6907 u6 6),Z3252,Z3252⟩⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4328,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1760,Z5090,Z1760,Z1760⟩,⟨(R u52 Z2649 52),(R (R Z5773 u36 36) u112 112),(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3439,(R Z7028 u6 6),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z139,Z3749,(R Z7233 u88 88),Z139⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4518,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2000 101),Z5255,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 Z2924 57),(R (R Z6416 u21 21) u85 85),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z506,Z4074,(R (R Z7594 u21 21) u85 85),Z506⟩,⟨Z1447,Z4644,Z1447,Z1447⟩,⟨(R u108 Z2251 108),(R Z5457 u112 112),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z3144 121),(R (R Z6809 u21 21) u85 85),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u80 Z699 80),Z4212,Z7771,(R u80 Z699 80)⟩,⟨(R u27 Z1564 27),Z4935,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2429 u112 112),Z5650,(R Z2429 u112 112),(R Z2429 u112 112)⟩,⟨Z3280,(R Z6929 u6 6),Z3280,Z3280⟩⟩,⟨⟨(R u82 Z928 82),Z4370,(R u82 Z928 82),(R u82 Z928 82)⟩,⟨Z1813,(R Z5117 u36 36),Z1813,Z1813⟩,⟨(R u101 Z2738 101),(R Z5812 u56 56),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3539,Z7057,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3595,Z7119,(R u65 Z21 65)⟩,⟨(R u91 Z977 91),Z4420,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1891 101),(R Z5155 u36 36),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2798,Z5963,Z2798,Z2798⟩⟩,⟨⟨Z298,Z3817,Z7281,Z298⟩,⟨(R u82 Z1353 82),(R Z4558 u36 36),(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨Z2112,(R Z5336 u56 56),Z2112,Z2112⟩,⟨(R u57 Z2951 57),Z6562,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z565,Z4114,(R (R Z7630 u21 21) u85 85),Z565⟩,⟨Z1508,(R Z4678 u56 56),Z1508,Z1508⟩,⟨(R u37 Z2291 37),(R Z5503 u56 56),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3193,Z6851,Z3193,Z3193⟩⟩,⟨⟨Z735,Z4266,Z735,Z735⟩,⟨Z1624,(R (R Z5017 u36 36) u56 56),Z1624,Z1624⟩,⟨(R u52 Z2544 52),(R Z5714 u36 36),(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨Z3317,(R (R Z6980 u6 6) u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3644,Z7147,(R u1 Z39 1)⟩,⟨(R u82 Z1138 82),(R Z4456 u56 56),(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R u101 Z1935 101),(R Z5183 u56 56),(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨Z2837,(R Z6068 u6 6),Z2837,Z2837⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z3860,(R Z7338 u88 88),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u91 Z1388 91),(R Z4586 u36 36),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2150,(R Z5390 u112 112),Z2150,Z2150⟩,⟨(R u121 Z2982 121),(R Z6725 u6 6),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u108 Z606 108),Z4142,(R Z7673 u88 88),(R u108 Z606 108)⟩,⟨Z1530,(R Z4714 u56 56),Z1530,Z1530⟩,⟨(R Z2350 u38 38),(R Z5571 u112 112),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3209,(R Z6891 u6 6),Z3209,Z3209⟩⟩,⟨⟨(R u80 Z804 80),Z4302,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5073,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u52 Z2600 52),Z5750,(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3384,(R Z7006 u6 6),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3708,(R (R (R Z7215 u21 21) u85 85) u88 88),(R u1 Z99 1)⟩,⟨(R (R Z1198 u85 85) u88 88),Z4490,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u37 Z1972 37),Z5227,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2887,(R (R Z6182 u21 21) u85 85),Z2887,Z2887⟩⟩,⟨⟨Z478,Z3890,(R (R Z7578 u21 21) u85 85),Z478⟩,⟨(R u27 Z1404 27),Z4618,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2194 u44 44),Z5434,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨Z3105,Z6756,Z3105,Z3105⟩⟩,⟨⟨Z669,Z4178,Z7742,Z669⟩,⟨Z1546,Z4913,Z1546,Z1546⟩,⟨Z2389,(R Z5616 u36 36),Z2389,Z2389⟩,⟨Z3260,(R Z6912 u6 6),Z3260,Z3260⟩⟩,⟨⟨(R u82 Z913 82),(R Z4344 u112 112),(R u82 Z913 82),(R u82 Z913 82)⟩,⟨Z1765,(R Z5095 u112 112),Z1765,Z1765⟩,⟨(R (R u52 (R Z2668 u36 36) 52) u56 56),(R Z5778 u36 36),(R (R u52 (R Z2668 u36 36) 52) u56 56),(R (R u52 (R Z2668 u36 36) 52) u56 56)⟩,⟨Z3451,(R Z7035 u6 6),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3756,Z7248,(R (R Z166 u8 8) u36 36)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4526 u112 112),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z5264 u56 56),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2933 121),(R (R Z6427 u21 21) u85 85),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z510,(R Z4082 u36 36),(R (R Z7599 u21 21) u85 85),Z510⟩,⟨Z1477,(R Z4652 u112 112),Z1477,Z1477⟩,⟨(R u108 Z2258 108),Z5463,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z3158,(R (R Z6815 u21 21) u85 85),Z3158,Z3158⟩⟩,⟨⟨Z703,Z4224,Z7782,Z703⟩,⟨(R u27 Z1571 27),(R Z4969 u36 36),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2433 u112 112),(R Z5666 u36 36),(R Z2433 u112 112),(R Z2433 u112 112)⟩,⟨Z3291,(R (R (R Z6960 u6 6) u21 21) u85 85),Z3291,Z3291⟩⟩,⟨⟨(R u82 Z932 82),Z4380,(R u82 Z932 82),(R u82 Z932 82)⟩,⟨Z1845,Z5124,Z1845,Z1845⟩,⟨Z2771,(R (R Z5839 u56 56) u112 112),Z2771,Z2771⟩,⟨Z3550,(R (R (R Z7095 u21 21) u85 85) u88 88),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3615,Z7128,(R u65 Z25 65)⟩,⟨Z989,Z4428,Z989,Z989⟩,⟨(R u101 Z1895 101),Z5167,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2802,Z6000,Z2802,Z2802⟩⟩,⟨⟨(R Z324 u8 8),Z3824,(R (R (R Z7320 u21 21) u85 85) u88 88),(R Z324 u8 8)⟩,⟨(R u27 Z1369 27),(R (R Z4564 u36 36) u112 112),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2134,(R Z5369 u56 56),Z2134,Z2134⟩,⟨(R u57 Z2955 57),Z6600,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4122,(R Z7646 u88 88),(R (R Z588 u16 16) u44 44)⟩,⟨Z1512,Z4686,Z1512,Z1512⟩,⟨(R u101 Z2311 101),Z5507,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3197,Z6861,Z3197,Z3197⟩⟩,⟨⟨(R Z749 u16 16),(R Z4276 u36 36),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1630 u16 16),(R Z5029 u112 112),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R Z2566 u18 18),(R Z5721 u56 56),(R Z2566 u18 18),(R Z2566 u18 18)⟩,⟨Z3327,(R Z6987 u6 6),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3661,Z7161,(R u82 (R u65 Z64 65) 82)⟩,⟨(R (R Z1145 u85 85) u88 88),Z4464,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u101 Z1939 101),(R Z5188 u56 56),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2842,(R Z6077 u6 6),Z2842,Z2842⟩⟩,⟨⟨(R u65 Z434 65),Z3866,Z7361,(R u65 Z434 65)⟩,⟨(R u91 Z1392 91),(R Z4594 u112 112),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2156 108),(R Z5404 u56 56),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z6730 u6 6),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z621,(R Z4152 u36 36),(R Z7685 u88 88),Z621⟩,⟨Z1534,Z4722,Z1534,Z1534⟩,⟨Z2361,Z5590,Z2361,Z2361⟩,⟨Z3232,(R Z6896 u6 6),Z3232,Z3232⟩⟩,⟨⟨(R u80 Z809 80),Z4310,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5081 u112 112),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2632,(R (R Z5757 u36 36) u56 56),Z2632,Z2632⟩,⟨Z3390,(R Z7011 u6 6),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3719,(R (R Z7219 u21 21) u85 85),(R u65 Z116 65)⟩,⟨Z1203,Z4502,Z1203,Z1203⟩,⟨(R u101 Z1986 101),Z5238,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z6248 u88 88),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨Z491,Z4052,(R (R Z7583 u21 21) u85 85),Z491⟩,⟨(R u91 Z1424 91),Z4626,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2200 108),Z5442,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u57 Z3118 57),Z6762,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z678,Z4186,Z7754,Z678⟩,⟨Z1550,Z4921,Z1550,Z1550⟩,⟨Z2401,Z5630,Z2401,Z2401⟩,⟨Z3265,(R (R (R Z6919 u6 6) u21 21) u85 85),Z3265,Z3265⟩⟩,⟨⟨(R u82 Z920 82),Z4352,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1791,Z5102,Z1791,Z1791⟩,⟨Z2700,(R (R Z5783 u36 36) u56 56),Z2700,Z2700⟩,⟨Z3462,Z7042,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),Z3762,Z7254,(R u72 Z180 72)⟩,⟨Z1307,Z4534,Z1307,Z1307⟩,⟨(R u72 Z2044 72),(R Z5278 u112 112),(R u72 Z2044 72),(R u72 Z2044 72)⟩,⟨(R u121 Z2938 121),(R (R Z6441 u21 21) u85 85),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4090,(R (R Z7604 u21 21) u85 85),(R u27 Z522 27)⟩,⟨(R Z1495 u85 85),(R (R Z4658 u56 56) u112 112),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u108 Z2265 108),(R Z5474 u112 112),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3175,(R Z6820 u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u80 Z708 80),Z4236,Z7789,(R u80 Z708 80)⟩,⟨(R u91 Z1585 91),Z4988,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2443,(R Z5680 u112 112),Z2443,Z2443⟩,⟨Z3297,(R (R (R Z6965 u6 6) u21 21) u85 85),Z3297,Z3297⟩⟩,⟨⟨Z936,Z4388,Z936,Z936⟩,⟨(R u108 Z1853 108),(R Z5131 u112 112),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z5850 u112 112),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,⟨Z3566,(R (R Z7099 u21 21) u85 85),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3575,(R (R Z7106 u21 21) u85 85),(R u1 Z5 1)⟩,⟨(R u27 Z953 27),Z4404,(R u27 Z953 27),(R u27 Z953 27)⟩,⟨(R u37 Z1879 37),(R Z5144 u56 56),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2791,(R Z5858 u56 56),Z2791,Z2791⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3795,Z7263,(R u37 (R u1 Z207 1) 37)⟩,⟨(R u82 Z1344 82),Z4544,(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R u57 Z2067 57),(R (R Z5294 u56 56) u112 112),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2943 121),Z6533,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4100,(R (R Z7611 u21 21) u85 85),(R u91 Z548 91)⟩,⟨Z1501,(R Z4665 u112 112),Z1501,Z1501⟩,⟨(R u108 Z2273 108),Z5487,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3182,Z6833,Z3182,Z3182⟩⟩,⟨⟨(R u80 Z713 80),Z4250,Z7810,(R u80 Z713 80)⟩,⟨(R u91 Z1596 91),(R Z4995 u112 112),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u57 Z2490 57),Z5699,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3308,(R (R Z6971 u6 6) u88 88),Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3632,Z7137,(R u65 Z30 65)⟩,⟨(R u52 Z1009 52),Z4438,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R u101 Z1901 101),(R (R Z5174 u56 56) u112 112),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2819,(R (R (R Z6050 u6 6) u21 21) u85 85),Z2819,Z2819⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3837,(R (R Z7326 u21 21) u85 85),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u91 Z1380 91),(R (R Z4574 u36 36) u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2140 u44 44),(R Z5377 u36 36),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2975 121),(R Z6715 u6 6),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z593,Z4132,(R Z7654 u88 88),Z593⟩,⟨Z1517,Z4698,Z1517,Z1517⟩,⟨(R u101 Z2322 101),(R (R Z5544 u36 36) u112 112),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3202,Z6873,Z3202,Z3202⟩⟩,⟨⟨(R u80 Z755 80),(R Z4288 u112 112),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u80 Z1644 80),Z5059,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u82 Z2585 82),(R Z5736 u112 112),(R u82 Z2585 82),(R u82 Z2585 82)⟩,⟨Z3341,(R Z6996 u6 6),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3689,Z7171,(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z1170 u21 21),(R Z4474 u36 36),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z1959 37),Z5209,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2852,(R Z6092 u6 6),Z2852,Z2852⟩⟩,⟨⟨(R u65 Z450 65),Z3876,(R (R (R Z7569 u21 21) u85 85) u88 88),(R u65 Z450 65)⟩,⟨(R u27 Z1397 27),Z4604,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2161,Z5415,Z2161,Z2161⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6743,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z650,(R Z4164 u112 112),Z7699,Z650⟩,⟨Z1539,Z4732,Z1539,Z1539⟩,⟨(R Z2379 u112 112),(R Z5601 u112 112),(R Z2379 u112 112),(R Z2379 u112 112)⟩,⟨Z3245,(R (R (R Z6904 u6 6) u21 21) u85 85),Z3245,Z3245⟩⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z4322,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨Z1755,Z5086,Z1755,Z1755⟩,⟨(R Z2644 u116 116),(R (R (R Z5770 u36 36) u56 56) u112 112),(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3433,(R Z7024 u6 6),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3745,(R (R Z7226 u21 21) u85 85),(R u65 Z127 65)⟩,⟨(R (R Z1226 u8 8) u56 56),Z4512,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u101 Z1997 101),(R Z5248 u36 36),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u57 Z2915 57),(R (R Z6409 u21 21) u85 85),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z499,Z4066,(R (R Z7589 u21 21) u85 85),Z499⟩,⟨(R u91 Z1429 91),Z4638,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2209,Z5452,Z2209,Z2209⟩,⟨(R u121 Z3138 121),(R (R (R Z6806 u21 21) u85 85) u88 88),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R (R Z695 u6 6) u16 16),Z4200,Z7761,(R (R Z695 u6 6) u16 16)⟩,⟨(R u27 Z1558 27),Z4928,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2420,(R Z5647 u56 56),Z2420,Z2420⟩,⟨Z3274,(R Z6924 u6 6),Z3274,Z3274⟩⟩,⟨⟨(R u82 Z925 82),Z4362,(R u82 Z925 82),(R u82 Z925 82)⟩,⟨Z1808,Z5113,Z1808,Z1808⟩,⟨(R u101 Z2729 101),(R (R Z5798 u56 56) u112 112),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3527,Z7050,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3589,(R Z7113 u88 88),(R u1 Z18 1)⟩,⟨(R u91 Z967 91),Z4412,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z5151 u36 36),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2795,(R Z5870 u56 56),Z2795,Z2795⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3813,Z7271,(R u101 (R u65 Z238 65) 101)⟩,⟨(R u82 Z1350 82),Z4552,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨(R u121 Z2102 121),(R Z5320 u112 112),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2948 57),Z6552,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4108 u56 56),(R (R Z7622 u21 21) u85 85),(R u91 Z557 91)⟩,⟨Z1505,(R Z4670 u112 112),Z1505,Z1505⟩,⟨(R u37 Z2278 37),(R Z5491 u112 112),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3187,Z6846,Z3187,Z3187⟩⟩,⟨⟨Z717,Z4258,Z7835,Z717⟩,⟨Z1606,(R Z5005 u112 112),Z1606,Z1606⟩,⟨(R u121 Z2529 121),(R Z5708 u36 36),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R Z3314 u112 112),(R (R Z6976 u6 6) u88 88),(R Z3314 u112 112),(R Z3314 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3639,Z7143,(R u65 Z34 65)⟩,⟨Z1095,Z4450,Z1095,Z1095⟩,⟨(R u101 Z1932 101),Z5178,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R Z2830 u56 56),(R Z6060 u6 6),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3854,(R Z7333 u88 88),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u91 Z1384 91),(R Z4580 u36 36),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2145 108),(R Z5381 u36 36),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2979 121),(R Z6721 u6 6),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u80 Z603 80),Z4136,(R Z7662 u88 88),(R u80 Z603 80)⟩,⟨Z1526,Z4708,Z1526,Z1526⟩,⟨Z2342,(R (R Z5568 u56 56) u112 112),Z2342,Z2342⟩,⟨Z3206,(R Z6884 u6 6),Z3206,Z3206⟩⟩,⟨⟨(R u80 Z760 80),Z4296,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5066 u112 112),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2594,(R Z5747 u56 56),Z2594,Z2594⟩,⟨Z3357,(R Z7001 u6 6),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3694,Z7182,(R u1 Z89 1)⟩,⟨(R (R Z1195 u85 85) u88 88),Z4484,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u37 Z1969 37),Z5220,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2856,Z6159,Z2856,Z2856⟩⟩,⟨⟨Z472,Z3882,(R (R (R Z7575 u21 21) u85 85) u88 88),Z472⟩,⟨(R u27 Z1401 27),Z4612,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2181,Z5431,Z2181,Z2181⟩,⟨(R u108 Z3094 108),(R Z6752 u88 88),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z665,Z4172,Z7738,Z665⟩,⟨Z1543,Z4907,Z1543,Z1543⟩,⟨Z2385,(R (R Z5610 u36 36) u112 112),Z2385,Z2385⟩,⟨Z3257,(R Z6908 u6 6),Z3257,Z3257⟩⟩,⟨⟨(R u82 (R u65 Z866 65) 82),(R Z4332 u36 36),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1761,Z5091,Z1761,Z1761⟩,⟨(R u52 Z2651 52),(R Z5774 u36 36),(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3441,(R Z7029 u6 6),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z141,Z3750,(R Z7235 u88 88),Z141⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4520,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2009,Z5256,Z2009,Z2009⟩,⟨(R u57 Z2929 57),(R (R Z6418 u21 21) u85 85),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z507,Z4076,(R (R Z7595 u21 21) u85 85),Z507⟩,⟨(R Z1469 u21 21),Z4646,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u108 Z2252 108),(R Z5460 u56 56),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z3149 121),(R (R Z6810 u21 21) u85 85),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u80 Z700 80),(R Z4214 u36 36),Z7773,(R u80 Z700 80)⟩,⟨(R u27 Z1565 27),(R Z4959 u112 112),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2430 u112 112),(R Z5656 u112 112),(R Z2430 u112 112),(R Z2430 u112 112)⟩,⟨Z3283,(R Z6930 u6 6),Z3283,Z3283⟩⟩,⟨⟨(R u82 Z929 82),Z4372,(R u82 Z929 82),(R u82 Z929 82)⟩,⟨Z1814,(R Z5120 u112 112),Z1814,Z1814⟩,⟨(R u101 Z2740 101),(R Z5813 u56 56),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3545,Z7059,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3602,Z7122,(R u65 Z22 65)⟩,⟨(R u91 Z980 91),Z4422,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1892 101),(R Z5156 u36 36),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2799,(R (R Z5978 u21 21) u85 85),Z2799,Z2799⟩⟩,⟨⟨Z300,Z3818,Z7282,Z300⟩,⟨Z1356,(R Z4560 u36 36),Z1356,Z1356⟩,⟨Z2117,(R Z5348 u56 56),Z2117,Z2117⟩,⟨(R u57 Z2952 57),Z6564,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z579,Z4116,(R (R Z7631 u21 21) u85 85),Z579⟩,⟨Z1509,(R Z4680 u56 56),Z1509,Z1509⟩,⟨(R u101 Z2304 101),(R Z5504 u56 56),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3194,Z6855,Z3194,Z3194⟩⟩,⟨⟨Z739,Z4270,Z739,Z739⟩,⟨(R Z1627 u16 16),(R Z5019 u36 36),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u52 Z2553 52),(R Z5715 u36 36),(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3319,(R Z6982 u6 6),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3645,Z7151,(R u1 Z44 1)⟩,⟨(R u82 Z1139 82),Z4458,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u101 Z1936 101),Z5184,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2839,(R Z6069 u6 6),Z2839,Z2839⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z3861,(R Z7340 u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u91 Z1389 91),(R Z4588 u36 36),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2152,(R (R Z5399 u56 56) u112 112),Z2152,Z2152⟩,⟨Z2998,(R Z6726 u6 6),Z2998,Z2998⟩⟩,⟨⟨(R u80 Z608 80),Z4144,(R Z7675 u88 88),(R u80 Z608 80)⟩,⟨Z1531,(R Z4716 u56 56),Z1531,Z1531⟩,⟨(R Z2351 u38 38),Z5587,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3210,(R Z6892 u6 6),Z3210,Z3210⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4304,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5075,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u52 Z2601 52),Z5751,(R u52 Z2601 52),(R u52 Z2601 52)⟩,⟨Z3385,(R Z7007 u6 6),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3713,(R (R Z7216 u21 21) u85 85),(R u1 Z101 1)⟩,⟨(R Z1199 u88 88),Z4496,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u37 Z1973 37),(R Z5228 u112 112),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2888,(R Z6187 u88 88),Z2888,Z2888⟩⟩,⟨⟨Z481,Z3891,(R (R Z7579 u21 21) u85 85),Z481⟩,⟨(R u91 Z1421 91),Z4620,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2195 u44 44),(R Z5436 u112 112),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 Z3106 57),Z6758,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z670,Z4180,Z7745,Z670⟩,⟨Z1547,(R Z4914 u112 112),Z1547,Z1547⟩,⟨Z2392,(R Z5618 u112 112),Z2392,Z2392⟩,⟨Z3262,(R Z6914 u6 6),Z3262,Z3262⟩⟩,⟨⟨(R u82 Z914 82),Z4346,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R Z1786 u36 36),(R Z5098 u56 56),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R u52 (R Z2670 u36 36) 52) u56 56),(R (R Z5779 u36 36) u56 56),(R (R u52 (R Z2670 u36 36) 52) u56 56),(R (R u52 (R Z2670 u36 36) 52) u56 56)⟩,⟨Z3454,(R Z7036 u6 6),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3758,Z7249,(R (R Z167 u8 8) u36 36)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4528 u112 112),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R Z5270 u36 36) u112 112),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u121 Z2934 121),(R (R Z6432 u21 21) u85 85),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z511,(R Z4084 u36 36),(R (R Z7600 u21 21) u85 85),Z511⟩,⟨Z1483,(R Z4654 u112 112),Z1483,Z1483⟩,⟨(R u108 Z2259 108),(R (R Z5466 u36 36) u112 112),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3172,(R (R Z6816 u21 21) u85 85),Z3172,Z3172⟩⟩,⟨⟨Z704,(R Z4226 u112 112),Z7785,Z704⟩,⟨(R u27 Z1572 27),Z4979,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2434,(R (R Z5668 u36 36) u56 56),Z2434,Z2434⟩,⟨Z3292,(R (R (R Z6961 u6 6) u21 21) u85 85),Z3292,Z3292⟩⟩,⟨⟨(R u82 Z933 82),(R Z4382 u36 36),(R u82 Z933 82),(R u82 Z933 82)⟩,⟨(R u108 Z1846 108),Z5125,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z5847 u56 56) u112 112),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,⟨Z3551,(R (R Z7096 u21 21) u85 85),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3616,Z7131,(R u65 Z26 65)⟩,⟨(R u52 Z999 52),(R Z4430 u36 36),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u101 Z1896 101),Z5170,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2803,(R Z6033 u6 6),Z2803,Z2803⟩⟩,⟨⟨(R u72 Z332 72),Z3825,(R (R Z7321 u21 21) u85 85),(R u72 Z332 72)⟩,⟨(R u27 Z1372 27),(R Z4566 u36 36),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2135,Z5370,Z2135,Z2135⟩,⟨(R u57 Z2956 57),Z6606,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z589 u44 44),Z4124,(R Z7647 u88 88),(R Z589 u44 44)⟩,⟨Z1513,Z4688,Z1513,Z1513⟩,⟨(R u101 Z2313 101),Z5508,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3198,Z6862,Z3198,Z3198⟩⟩,⟨⟨(R u80 Z751 80),Z4278,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R Z1631 u16 16),Z5034,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨Z2573,(R Z5732 u112 112),Z2573,Z2573⟩,⟨Z3331,(R Z6990 u6 6),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3663,Z7162,(R u65 Z65 65)⟩,⟨Z1148,Z4466,Z1148,Z1148⟩,⟨(R u101 Z1940 101),(R Z5189 u56 56),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2845,(R Z6079 u6 6),Z2845,Z2845⟩⟩,⟨⟨(R u65 Z437 65),Z3868,Z7375,(R u65 Z437 65)⟩,⟨(R u91 Z1393 91),(R Z4596 u112 112),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2157 108),(R Z5408 u56 56),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6731,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z630,Z4154,Z7688,Z630⟩,⟨Z1535,Z4724,Z1535,Z1535⟩,⟨Z2374,(R Z5591 u112 112),Z2374,Z2374⟩,⟨Z3233,(R Z6898 u6 6),Z3233,Z3233⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4312,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5082,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2633,(R Z5759 u36 36),Z2633,Z2633⟩,⟨Z3415,(R Z7013 u6 6),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3722,(R (R Z7221 u21 21) u85 85),(R u65 Z117 65)⟩,⟨Z1206,Z4504,Z1206,Z1206⟩,⟨(R u101 Z1987 101),(R Z5240 u112 112),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R (R Z2908 u88 88) u116 116),(R (R (R Z6401 u21 21) u85 85) u88 88),(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩⟩,⟨⟨Z492,Z4054,(R (R Z7585 u21 21) u85 85),Z492⟩,⟨(R u91 Z1425 91),Z4630,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2201 108),Z5443,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 Z3123 57),Z6763,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z681,Z4188,Z7756,Z681⟩,⟨Z1551,Z4923,Z1551,Z1551⟩,⟨Z2403,(R (R Z5634 u56 56) u112 112),Z2403,Z2403⟩,⟨Z3267,(R (R Z6920 u6 6) u88 88),Z3267,Z3267⟩⟩,⟨⟨(R u82 Z921 82),(R Z4354 u56 56),(R u82 Z921 82),(R u82 Z921 82)⟩,⟨Z1796,Z5107,Z1796,Z1796⟩,⟨(R u37 Z2703 37),(R (R Z5784 u36 36) u56 56),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3463,Z7043,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3763,Z7255,(R u72 Z184 72)⟩,⟨(R Z1328 u18 18),Z4536,(R Z1328 u18 18),(R Z1328 u18 18)⟩,⟨(R u72 Z2047 72),(R Z5285 u112 112),(R u72 Z2047 72),(R u72 Z2047 72)⟩,⟨(R u121 Z2939 121),(R Z6476 u88 88),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4092,(R (R Z7606 u21 21) u85 85),(R u27 Z531 27)⟩,⟨Z1496,(R (R Z4659 u56 56) u112 112),Z1496,Z1496⟩,⟨(R u108 Z2269 108),(R Z5477 u56 56),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3178,(R Z6823 u88 88),Z3178,Z3178⟩⟩,⟨⟨(R u80 Z709 80),Z4242,Z7790,(R u80 Z709 80)⟩,⟨(R u91 Z1586 91),Z4989,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2449,(R (R Z5689 u56 56) u112 112),Z2449,Z2449⟩,⟨Z3299,(R (R (R Z6966 u6 6) u21 21) u85 85),Z3299,Z3299⟩⟩,⟨⟨(R u27 Z941 27),Z4390,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u108 Z1855 108),Z5135,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2784,(R Z5851 u112 112),Z2784,Z2784⟩,⟨Z3569,(R (R Z7101 u21 21) u85 85),Z3569,Z3569⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3577,(R Z7108 u88 88),(R u1 Z8 1)⟩,⟨(R u27 Z954 27),(R Z4406 u56 56),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1880 37),Z5146,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2792,(R Z5863 u56 56),Z2792,Z2792⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3799,Z7266,(R u37 (R u1 Z212 1) 37)⟩,⟨Z1345,Z4546,Z1345,Z1345⟩,⟨(R u121 Z2093 121),(R Z5295 u112 112),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2945 121),Z6536,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4102,(R (R Z7618 u21 21) u85 85),(R u91 Z550 91)⟩,⟨Z1502,(R Z4666 u112 112),Z1502,Z1502⟩,⟨(R (R u108 Z2274 108) u112 112),(R Z5488 u112 112),(R (R u108 Z2274 108) u112 112),(R (R u108 Z2274 108) u112 112)⟩,⟨Z3183,Z6842,Z3183,Z3183⟩⟩,⟨⟨Z714,Z4252,Z7811,Z714⟩,⟨(R u91 Z1597 91),Z4999,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u57 Z2503 57),(R Z5702 u56 56),(R u57 Z2503 57),(R u57 Z2503 57)⟩,⟨(R Z3311 u112 112),(R (R Z6972 u6 6) u88 88),(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3633,Z7139,(R u65 Z31 65)⟩,⟨(R u82 Z1018 82),(R Z4442 u112 112),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u101 Z1902 101),(R Z5175 u112 112),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2824,(R (R (R Z6051 u6 6) u21 21) u85 85),Z2824,Z2824⟩⟩,⟨⟨(R u72 Z383 72),Z3840,(R (R Z7327 u21 21) u85 85),(R u72 Z383 72)⟩,⟨(R u91 Z1381 91),(R (R Z4575 u36 36) u56 56),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2141 u44 44),(R (R Z5378 u36 36) u56 56),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z2976 121),(R (R (R Z6718 u6 6) u21 21) u85 85),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u80 Z596 80),Z4133,(R Z7655 u88 88),(R u80 Z596 80)⟩,⟨Z1518,Z4700,Z1518,Z1518⟩,⟨Z2325,(R (R Z5547 u36 36) u56 56),Z2325,Z2325⟩,⟨Z3203,Z6875,Z3203,Z3203⟩⟩,⟨⟨(R u80 Z757 80),Z4290,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u80 Z1648 80),Z5060,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u82 Z2586 82),(R Z5737 u112 112),(R u82 Z2586 82),(R u82 Z2586 82)⟩,⟨Z3351,(R Z6998 u6 6),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3690,(R (R Z7175 u21 21) u85 85),(R u65 Z70 65)⟩,⟨(R Z1174 u21 21),(R Z4476 u36 36),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u37 Z1960 37),Z5211,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2853,(R Z6124 u88 88),Z2853,Z2853⟩⟩,⟨⟨Z455,Z3879,(R (R (R Z7570 u21 21) u85 85) u88 88),Z455⟩,⟨(R u27 Z1398 27),(R Z4606 u56 56),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2163,Z5417,Z2163,Z2163⟩,⟨Z3052,Z6745,Z3052,Z3052⟩⟩,⟨⟨Z651,Z4166,Z7733,Z651⟩,⟨Z1540,Z4904,Z1540,Z1540⟩,⟨Z2380,(R Z5604 u56 56),Z2380,Z2380⟩,⟨Z3246,(R (R Z6905 u6 6) u88 88),Z3246,Z3246⟩⟩,⟨⟨(R (R u80 Z826 80) u112 112),Z4324,(R (R u80 Z826 80) u112 112),(R (R u80 Z826 80) u112 112)⟩,⟨Z1756,Z5088,Z1756,Z1756⟩,⟨(R Z2645 u116 116),(R (R Z5771 u36 36) u112 112),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3434,(R Z7025 u6 6),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3746,(R Z7228 u88 88),(R u65 Z129 65)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z4514 u36 36),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u101 Z1998 101),Z5249,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2917 57),(R (R Z6411 u21 21) u85 85),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z501,Z4068,(R (R Z7591 u21 21) u85 85),Z501⟩,⟨(R u91 Z1430 91),Z4640,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2211,(R Z5454 u36 36),Z2211,Z2211⟩,⟨(R u121 Z3142 121),(R (R Z6807 u21 21) u85 85),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R (R Z697 u6 6) u16 16),Z4202,Z7762,(R (R Z697 u6 6) u16 16)⟩,⟨(R u27 Z1559 27),(R Z4930 u112 112),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2425,(R Z5648 u56 56),Z2425,Z2425⟩,⟨Z3276,(R Z6926 u6 6),Z3276,Z3276⟩⟩,⟨⟨(R u82 Z926 82),Z4364,(R u82 Z926 82),(R u82 Z926 82)⟩,⟨Z1811,Z5115,Z1811,Z1811⟩,⟨(R u101 Z2732 101),(R Z5799 u112 112),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3536,Z7051,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3591,(R Z7115 u88 88),(R u65 Z19 65)⟩,⟨(R u91 Z970 91),Z4414,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1889 101),(R (R Z5153 u36 36) u56 56),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2796,(R Z5871 u56 56),Z2796,Z2796⟩⟩,⟨⟨(R u72 Z287 72),Z3814,Z7278,(R u72 Z287 72)⟩,⟨(R u82 Z1351 82),(R Z4554 u36 36),(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u121 Z2106 121),(R Z5323 u56 56),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2949 57),Z6560,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u91 Z558 91),Z4110,(R (R Z7624 u21 21) u85 85),(R u91 Z558 91)⟩,⟨Z1506,(R Z4672 u112 112),Z1506,Z1506⟩,⟨(R u37 Z2285 37),(R Z5492 u112 112),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3188,Z6848,Z3188,Z3188⟩⟩,⟨⟨Z722,Z4262,Z7840,Z722⟩,⟨Z1617,(R Z5008 u56 56),Z1617,Z1617⟩,⟨Z2537,(R (R Z5710 u36 36) u112 112),Z2537,Z2537⟩,⟨(R Z3315 u112 112),(R (R Z6977 u6 6) u88 88),(R Z3315 u112 112),(R Z3315 u112 112)⟩⟩⟩,⟨⟨⟨Z35,Z3641,Z7144,Z35⟩,⟨Z1110,Z4452,Z1110,Z1110⟩,⟨(R u101 Z1933 101),(R Z5179 u56 56),(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R Z2831 u56 56),(R Z6064 u6 6),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u72 Z392 72),Z3858,(R Z7335 u88 88),(R u72 Z392 72)⟩,⟨(R u91 Z1385 91),(R Z4582 u36 36),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2147 108),(R Z5383 u112 112),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z2980 121),(R Z6722 u6 6),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u108 (R u80 Z604 80) 108),Z4138,(R Z7664 u88 88),(R u108 (R u80 Z604 80) 108)⟩,⟨Z1527,(R Z4710 u56 56),Z1527,Z1527⟩,⟨Z2345,(R Z5569 u112 112),Z2345,Z2345⟩,⟨Z3207,(R (R (R Z6888 u6 6) u21 21) u85 85),Z3207,Z3207⟩⟩,⟨⟨Z765,(R Z4298 u56 56),Z765,Z765⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5068,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u52 Z2595 52),(R Z5748 u56 56),(R u52 Z2595 52),(R u52 Z2595 52)⟩,⟨Z3359,(R Z7003 u6 6),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3696,Z7185,(R u1 Z90 1)⟩,⟨(R (R Z1196 u85 85) u88 88),(R Z4486 u112 112),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u37 Z1970 37),Z5221,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2857,Z6171,Z2857,Z2857⟩⟩,⟨⟨Z473,Z3883,(R (R (R Z7576 u21 21) u85 85) u88 88),Z473⟩,⟨(R u27 Z1402 27),Z4614,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2188,Z5432,Z2188,Z2188⟩,⟨(R u108 Z3097 108),Z6753,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z666,(R Z4174 u56 56),Z7739,Z666⟩,⟨Z1544,Z4908,Z1544,Z1544⟩,⟨Z2386,(R (R Z5613 u36 36) u56 56),Z2386,Z2386⟩,⟨Z3258,(R Z6909 u6 6),Z3258,Z3258⟩⟩,⟨⟨(R u82 Z910 82),Z4334,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1762,(R Z5092 u36 36),Z1762,Z1762⟩,⟨(R u52 Z2656 52),(R (R Z5775 u36 36) u56 56),(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3443,(R Z7030 u6 6),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3752,(R Z7236 u88 88),(R (R Z163 u8 8) u36 36)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4522,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2011,(R Z5258 u36 36),Z2011,Z2011⟩,⟨(R u121 Z2931 121),(R (R Z6420 u21 21) u85 85),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z508,Z4078,(R (R Z7596 u21 21) u85 85),Z508⟩,⟨Z1470,Z4648,Z1470,Z1470⟩,⟨(R u108 Z2253 108),Z5461,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z3150 121),(R (R Z6812 u21 21) u85 85),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u80 Z701 80),(R Z4216 u36 36),Z7774,(R u80 Z701 80)⟩,⟨(R u27 Z1566 27),(R Z4962 u56 56),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2431 u112 112),(R Z5659 u56 56),(R Z2431 u112 112),(R Z2431 u112 112)⟩,⟨(R Z3288 u56 56),(R Z6931 u6 6),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨(R u82 Z930 82),Z4374,(R u82 Z930 82),(R u82 Z930 82)⟩,⟨Z1815,Z5122,Z1815,Z1815⟩,⟨Z2753,Z5814,Z2753,Z2753⟩,⟨Z3546,Z7065,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3613,Z7126,(R u65 Z23 65)⟩,⟨(R u91 Z982 91),Z4424,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1893 101),(R Z5161 u56 56),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2800,Z5996,Z2800,Z2800⟩⟩,⟨⟨(R Z322 u8 8),Z3820,Z7285,(R Z322 u8 8)⟩,⟨(R u27 Z1363 27),(R (R Z4561 u36 36) u112 112),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2122,(R Z5363 u36 36),Z2122,Z2122⟩,⟨(R u57 Z2953 57),Z6572,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z586 u16 16),Z4118,(R Z7643 u88 88),(R Z586 u16 16)⟩,⟨Z1510,Z4682,Z1510,Z1510⟩,⟨(R u101 Z2307 101),(R Z5505 u56 56),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3195,Z6857,Z3195,Z3195⟩⟩,⟨⟨(R Z745 u16 16),Z4272,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1628,(R Z5020 u36 36),Z1628,Z1628⟩,⟨(R u52 Z2555 52),(R Z5716 u36 36),(R u52 Z2555 52),(R u52 Z2555 52)⟩,⟨Z3321,(R Z6983 u6 6),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3649,Z7158,(R u65 Z62 65)⟩,⟨(R u82 Z1140 82),Z4460,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R u101 Z1937 101),Z5185,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2840,(R Z6070 u6 6),Z2840,Z2840⟩⟩,⟨⟨Z406,Z3863,Z7348,Z406⟩,⟨(R u91 Z1390 91),Z4590,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2154 108),(R Z5401 u112 112),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z6728 u6 6),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u108 (R u80 Z609 80) 108),Z4148,(R Z7679 u88 88),(R u108 (R u80 Z609 80) 108)⟩,⟨Z1532,(R Z4718 u56 56),Z1532,Z1532⟩,⟨(R Z2353 u38 38),(R Z5588 u36 36),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3211,(R Z6893 u6 6),Z3211,Z3211⟩⟩,⟨⟨(R u80 Z806 80),Z4306,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5078 u36 36),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u52 Z2604 52),Z5752,(R u52 Z2604 52),(R u52 Z2604 52)⟩,⟨Z3386,(R Z7008 u6 6),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3716,(R (R Z7217 u21 21) u85 85),(R u1 Z103 1)⟩,⟨(R Z1200 u85 85),(R Z4498 u56 56),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u37 Z1974 37),Z5235,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2893,Z6202,Z2893,Z2893⟩⟩,⟨⟨Z484,Z3892,(R (R Z7580 u21 21) u85 85),Z484⟩,⟨(R u91 Z1422 91),(R Z4622 u112 112),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2197 108),(R Z5439 u56 56),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z3112 57),Z6759,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z671,Z4182,Z7746,Z671⟩,⟨Z1548,Z4916,Z1548,Z1548⟩,⟨Z2395,(R Z5621 u56 56),Z2395,Z2395⟩,⟨Z3263,(R Z6915 u6 6),Z3263,Z3263⟩⟩,⟨⟨(R u82 Z916 82),Z4348,(R u82 Z916 82),(R u82 Z916 82)⟩,⟨(R Z1787 u36 36),Z5099,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R u52 (R Z2672 u36 36) 52) u56 56),(R Z5780 u36 36),(R (R u52 (R Z2672 u36 36) 52) u56 56),(R (R u52 (R Z2672 u36 36) 52) u56 56)⟩,⟨Z3456,(R (R Z7040 u21 21) u85 85),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3759,Z7251,(R u72 Z173 72)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4530,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R Z5273 u36 36) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2935 121),(R (R Z6437 u21 21) u85 85),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z512,Z4086,(R (R Z7602 u21 21) u85 85),Z512⟩,⟨Z1489,(R Z4656 u112 112),Z1489,Z1489⟩,⟨(R u108 Z2263 108),(R (R Z5469 u36 36) u56 56),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3173,(R (R Z6817 u21 21) u85 85),Z3173,Z3173⟩⟩,⟨⟨Z706,(R Z4228 u112 112),Z7786,Z706⟩,⟨(R u91 Z1580 91),Z4983,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2437,(R Z5670 u36 36),Z2437,Z2437⟩,⟨Z3294,(R (R (R Z6962 u6 6) u21 21) u85 85),Z3294,Z3294⟩⟩,⟨⟨(R u82 Z934 82),(R Z4384 u36 36),(R u82 Z934 82),(R u82 Z934 82)⟩,⟨Z1848,Z5127,Z1848,Z1848⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R Z5848 u56 56) u112 112),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,⟨Z3563,(R (R Z7097 u21 21) u85 85),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3618,Z7134,(R u65 Z27 65)⟩,⟨Z1006,(R Z4432 u36 36),Z1006,Z1006⟩,⟨(R u101 Z1897 101),Z5171,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2804,(R Z6036 u6 6),Z2804,Z2804⟩⟩,⟨⟨(R u72 Z334 72),Z3830,(R (R Z7322 u21 21) u85 85),(R u72 Z334 72)⟩,⟨(R u27 Z1377 27),(R Z4568 u36 36),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2136,Z5372,Z2136,Z2136⟩,⟨Z2972,Z6703,Z2972,Z2972⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4126,(R Z7649 u88 88),(R (R Z590 u16 16) u44 44)⟩,⟨Z1514,Z4690,Z1514,Z1514⟩,⟨(R u101 Z2316 101),Z5519,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3199,Z6869,Z3199,Z3199⟩⟩,⟨⟨(R u80 Z752 80),Z4280,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R Z1632 u16 16),(R (R Z5038 u56 56) u112 112),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u82 Z2574 82),(R Z5733 u112 112),(R u82 Z2574 82),(R u82 Z2574 82)⟩,⟨Z3333,(R Z6992 u6 6),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3665,Z7164,(R u65 Z66 65)⟩,⟨Z1154,Z4468,Z1154,Z1154⟩,⟨(R u101 Z1941 101),Z5190,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2847,(R Z6080 u6 6),Z2847,Z2847⟩⟩,⟨⟨(R u65 Z441 65),Z3873,Z7376,(R u65 Z441 65)⟩,⟨Z1394,Z4598,Z1394,Z1394⟩,⟨(R u108 Z2158 108),(R Z5412 u56 56),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z6735 u21 21) u85 85),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z640,Z4156,Z7691,Z640⟩,⟨Z1536,Z4726,Z1536,Z1536⟩,⟨(R Z2376 u112 112),(R Z5594 u56 56),(R Z2376 u112 112),(R Z2376 u112 112)⟩,⟨Z3234,(R Z6899 u6 6),Z3234,Z3234⟩⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z4314,(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5083,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2639,(R Z5760 u36 36),Z2639,Z2639⟩,⟨Z3417,(R Z7014 u6 6),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3724,(R (R Z7222 u21 21) u85 85),(R u65 Z118 65)⟩,⟨Z1212,Z4506,Z1212,Z1212⟩,⟨(R u101 Z1988 101),(R Z5243 u56 56),(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R Z2909 u88 88),(R (R (R Z6402 u21 21) u85 85) u88 88),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z495,Z4056,(R (R Z7586 u21 21) u85 85),Z495⟩,⟨(R u91 Z1426 91),Z4632,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2203 108),(R Z5444 u36 36),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z3132 121),(R (R Z6766 u21 21) u85 85),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z690,Z4190,Z7757,Z690⟩,⟨Z1552,Z4924,Z1552,Z1552⟩,⟨Z2404,(R Z5636 u112 112),Z2404,Z2404⟩,⟨Z3268,(R Z6921 u6 6),Z3268,Z3268⟩⟩,⟨⟨(R u82 Z922 82),(R Z4356 u56 56),(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1799,(R Z5108 u112 112),Z1799,Z1799⟩,⟨(R u37 Z2706 37),(R (R Z5785 u36 36) u56 56),(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3465,Z7044,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3764,Z7257,(R u72 Z185 72)⟩,⟨(R Z1329 u18 18),(R Z4538 u56 56),(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R u72 Z2053 72),Z5289,(R u72 Z2053 72),(R u72 Z2053 72)⟩,⟨(R u121 Z2940 121),(R Z6484 u88 88),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4094 u112 112),(R (R Z7607 u21 21) u85 85),(R u91 Z541 91)⟩,⟨(R Z1498 u85 85),(R (R Z4660 u56 56) u112 112),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R (R u108 Z2270 108) u112 112),Z5479,(R (R u108 Z2270 108) u112 112),(R (R u108 Z2270 108) u112 112)⟩,⟨Z3179,(R Z6826 u88 88),Z3179,Z3179⟩⟩,⟨⟨(R u80 Z710 80),Z4244,Z7803,(R u80 Z710 80)⟩,⟨(R u91 Z1590 91),(R Z4992 u36 36),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2458 u16 16) u44 44),(R Z5691 u112 112),(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,⟨Z3301,(R (R (R Z6968 u6 6) u21 21) u85 85),Z3301,Z3301⟩⟩,⟨⟨(R u27 Z945 27),(R Z4394 u112 112),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u108 Z1859 108),Z5136,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2786,(R Z5852 u112 112),Z2786,Z2786⟩,⟨Z3570,(R (R Z7102 u21 21) u85 85),Z3570,Z3570⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3578,(R Z7109 u88 88),(R u1 Z9 1)⟩,⟨(R u27 Z956 27),(R Z4408 u56 56),(R u27 Z956 27),(R u27 Z956 27)⟩,⟨(R u37 Z1883 37),(R Z5148 u36 36),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2793,(R Z5865 u56 56),Z2793,Z2793⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3810,Z7267,(R u101 (R u65 Z227 65) 101)⟩,⟨(R u82 Z1347 82),Z4548,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R u121 Z2096 121),(R Z5296 u112 112),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2946,Z6545,Z2946,Z2946⟩⟩,⟨⟨(R u91 Z554 91),Z4104,(R (R Z7620 u21 21) u85 85),(R u91 Z554 91)⟩,⟨Z1503,(R Z4667 u112 112),Z1503,Z1503⟩,⟨(R (R u108 Z2275 108) u112 112),(R Z5489 u112 112),(R (R u108 Z2275 108) u112 112),(R (R u108 Z2275 108) u112 112)⟩,⟨Z3184,Z6843,Z3184,Z3184⟩⟩,⟨⟨Z715,Z4254,Z7815,Z715⟩,⟨(R u91 Z1598 91),Z5000,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2516 121),(R Z5703 u56 56),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3312,(R (R Z6973 u6 6) u88 88),Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3635,Z7140,(R u65 Z32 65)⟩,⟨(R u82 Z1029 82),(R Z4444 u112 112),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u101 Z1903 101),(R Z5176 u112 112),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z2827 u56 56),(R (R (R Z6052 u6 6) u21 21) u85 85),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3841,(R (R Z7329 u21 21) u85 85),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u91 Z1382 91),(R (R Z4576 u36 36) u56 56),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2143 u44 44),(R Z5379 u36 36),(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u121 Z2977 121),(R (R Z6719 u6 6) u88 88),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z4134,(R Z7657 u88 88),(R u108 (R u80 Z598 80) 108)⟩,⟨Z1519,Z4702,Z1519,Z1519⟩,⟨Z2329,(R Z5549 u36 36),Z2329,Z2329⟩,⟨Z3204,Z6877,Z3204,Z3204⟩⟩,⟨⟨(R u80 Z758 80),Z4292,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u80 Z1651 80),Z5061,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u82 Z2587 82),(R Z5739 u56 56),(R u82 Z2587 82),(R u82 Z2587 82)⟩,⟨Z3352,(R Z6999 u6 6),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3691,(R Z7176 u88 88),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1193,Z4478,Z1193,Z1193⟩,⟨(R u37 Z1961 37),Z5214,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2854,Z6126,Z2854,Z2854⟩⟩,⟨⟨Z459,Z3880,(R (R (R Z7572 u21 21) u85 85) u88 88),Z459⟩,⟨(R u27 Z1399 27),(R Z4608 u56 56),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2168,(R Z5424 u112 112),Z2168,Z2168⟩,⟨(R Z3075 u44 44),Z6748,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z660,Z4168,Z7735,Z660⟩,⟨Z1541,Z4905,Z1541,Z1541⟩,⟨(R Z2381 u112 112),Z5606,(R Z2381 u112 112),(R Z2381 u112 112)⟩,⟨Z3251,(R Z6906 u6 6),Z3251,Z3251⟩⟩,⟨⟨(R (R Z852 u18 18) u21 21),Z4326,(R (R Z852 u18 18) u21 21),(R (R Z852 u18 18) u21 21)⟩,⟨Z1759,Z5089,Z1759,Z1759⟩,⟨Z2646,(R (R Z5772 u36 36) u112 112),Z2646,Z2646⟩,⟨Z3437,(R Z7026 u6 6),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3747,(R Z7232 u88 88),(R u65 Z130 65)⟩,⟨Z1254,(R Z4516 u36 36),Z1254,Z1254⟩,⟨(R u101 Z1999 101),(R Z5251 u112 112),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 Z2918 57),(R (R Z6412 u21 21) u85 85),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z504,Z4072,(R (R Z7592 u21 21) u85 85),Z504⟩,⟨Z1446,Z4642,Z1446,Z1446⟩,⟨Z2222,Z5455,Z2222,Z2222⟩,⟨(R u121 Z3143 121),(R (R Z6808 u21 21) u85 85),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u80 Z698 80),Z4206,Z7770,(R u80 Z698 80)⟩,⟨(R u27 Z1560 27),Z4934,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2427,(R Z5649 u56 56),Z2427,Z2427⟩,⟨Z3277,(R Z6927 u6 6),Z3277,Z3277⟩⟩,⟨⟨(R u82 Z927 82),Z4366,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1812,Z5116,Z1812,Z1812⟩,⟨(R u101 Z2734 101),(R Z5800 u112 112),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3538,(R Z7056 u88 88),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3593,(R Z7116 u88 88),(R u65 Z20 65)⟩,⟨(R u91 Z971 91),Z4416,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1890 101),(R Z5154 u36 36),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2797,(R Z5953 u6 6),Z2797,Z2797⟩⟩,⟨⟨(R u72 Z289 72),Z3816,Z7280,(R u72 Z289 72)⟩,⟨Z1352,(R Z4556 u36 36),Z1352,Z1352⟩,⟨(R u121 Z2109 121),(R Z5333 u112 112),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2950 57),Z6561,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z560,Z4112,(R (R Z7625 u21 21) u85 85),Z560⟩,⟨Z1507,Z4676,Z1507,Z1507⟩,⟨(R u37 Z2290 37),(R Z5493 u112 112),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3192,Z6850,Z3192,Z3192⟩⟩,⟨⟨Z724,Z4264,Z7846,Z724⟩,⟨Z1621,(R (R Z5014 u36 36) u112 112),Z1621,Z1621⟩,⟨Z2541,(R (R Z5713 u36 36) u56 56),Z2541,Z2541⟩,⟨(R Z3316 u112 112),(R (R Z6979 u6 6) u88 88),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3642,Z7146,(R u1 Z37 1)⟩,⟨(R (R (R Z1120 u6 6) u18 18) u21 21),(R Z4454 u56 56),(R (R (R Z1120 u6 6) u18 18) u21 21),(R (R (R Z1120 u6 6) u18 18) u21 21)⟩,⟨(R u101 Z1934 101),Z5180,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2834,(R Z6066 u6 6),Z2834,Z2834⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z3859,(R Z7337 u88 88),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u91 Z1387 91),(R Z4584 u36 36),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2148,Z5388,Z2148,Z2148⟩,⟨(R u121 Z2981 121),(R Z6723 u6 6),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z605,Z4140,(R Z7665 u88 88),Z605⟩,⟨Z1528,(R Z4712 u56 56),Z1528,Z1528⟩,⟨Z2348,(R Z5570 u112 112),Z2348,Z2348⟩,⟨Z3208,(R (R Z6889 u6 6) u88 88),Z3208,Z3208⟩⟩,⟨⟨Z776,(R Z4300 u56 56),Z776,Z776⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5072,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u52 Z2597 52),(R Z5749 u56 56),(R u52 Z2597 52),(R u52 Z2597 52)⟩,⟨Z3382,(R Z7004 u6 6),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3707,Z7187,(R u1 Z92 1)⟩,⟨(R (R Z1197 u85 85) u88 88),(R Z4488 u112 112),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u37 Z1971 37),Z5222,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2858,(R (R Z6181 u21 21) u85 85),Z2858,Z2858⟩⟩,⟨⟨Z475,Z3886,(R (R (R Z7577 u21 21) u85 85) u88 88),Z475⟩,⟨(R u27 Z1403 27),Z4616,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2193 u44 44),(R Z5433 u36 36),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R Z3100 u116 116),Z6755,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z668,(R Z4176 u56 56),Z7740,Z668⟩,⟨Z1545,Z4909,Z1545,Z1545⟩,⟨Z2388,(R Z5615 u36 36),Z2388,Z2388⟩,⟨Z3259,(R Z6911 u6 6),Z3259,Z3259⟩⟩,⟨⟨(R u82 Z911 82),(R Z4342 u112 112),(R u82 Z911 82),(R u82 Z911 82)⟩,⟨Z1763,Z5093,Z1763,Z1763⟩,⟨(R u52 Z2662 52),(R Z5776 u36 36),(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3446,(R Z7034 u6 6),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3754,Z7242,(R (R Z164 u8 8) u36 36)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4524,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R Z5261 u112 112),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R u121 Z2932 121),(R (R Z6425 u21 21) u85 85),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z509,Z4080,(R (R Z7597 u21 21) u85 85),Z509⟩,⟨Z1476,(R Z4650 u112 112),Z1476,Z1476⟩,⟨(R u108 Z2257 108),Z5462,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨Z3155,(R (R Z6813 u21 21) u85 85),Z3155,Z3155⟩⟩,⟨⟨Z702,Z4220,Z7775,Z702⟩,⟨(R u27 Z1570 27),Z4964,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2432 u112 112),Z5661,(R Z2432 u112 112),(R Z2432 u112 112)⟩,⟨(R Z3290 u56 56),(R (R (R (R Z6959 u6 6) u21 21) u85 85) u88 88),(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨(R u82 Z931 82),Z4378,(R u82 Z931 82),(R u82 Z931 82)⟩,⟨Z1817,(R Z5123 u56 56),Z1817,Z1817⟩,⟨Z2762,(R (R Z5819 u56 56) u112 112),Z2762,Z2762⟩,⟨Z3548,Z7066,Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3614,Z7127,(R u65 Z24 65)⟩,⟨Z985,Z4426,Z985,Z985⟩,⟨(R u101 Z1894 101),(R Z5165 u112 112),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2801,Z5998,Z2801,Z2801⟩⟩,⟨⟨(R Z323 u8 8),Z3823,Z7291,(R Z323 u8 8)⟩,⟨(R u27 Z1365 27),(R (R Z4562 u36 36) u112 112),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2126,(R Z5366 u112 112),Z2126,Z2126⟩,⟨(R u57 Z2954 57),Z6580,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4120,(R Z7644 u88 88),(R (R Z587 u16 16) u44 44)⟩,⟨Z1511,Z4684,Z1511,Z1511⟩,⟨(R u101 Z2310 101),Z5506,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3196,Z6858,Z3196,Z3196⟩⟩,⟨⟨(R Z747 u16 16),(R Z4274 u36 36),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1629 u16 16),Z5027,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2558,(R Z5718 u112 112),Z2558,Z2558⟩,⟨Z3326,(R Z6986 u6 6),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3651,Z7160,(R u65 Z63 65)⟩,⟨Z1141,Z4462,Z1141,Z1141⟩,⟨(R u101 Z1938 101),(R Z5187 u56 56),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2841,(R Z6071 u6 6),Z2841,Z2841⟩⟩,⟨⟨(R u1 Z411 1),Z3864,Z7359,(R u1 Z411 1)⟩,⟨(R u91 Z1391 91),Z4592,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2155 108),(R Z5402 u112 112),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z6729 u6 6),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u108 (R u80 Z610 80) 108),(R Z4150 u36 36),(R Z7680 u88 88),(R u108 (R u80 Z610 80) 108)⟩,⟨Z1533,(R Z4720 u56 56),Z1533,Z1533⟩,⟨(R Z2354 u38 38),Z5589,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3219,(R Z6895 u6 6),Z3219,Z3219⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z4308,(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨Z1712,Z5079,Z1712,Z1712⟩,⟨Z2606,(R (R Z5754 u36 36) u112 112),Z2606,Z2606⟩,⟨Z3388,(R Z7010 u6 6),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3718,(R (R Z7218 u21 21) u85 85),(R u65 Z115 65)⟩,⟨Z1202,(R Z4500 u56 56),Z1202,Z1202⟩,⟨(R u101 Z1985 101),(R Z5237 u36 36),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2899,(R Z6246 u88 88),Z2899,Z2899⟩⟩,⟨⟨Z488,Z4050,(R (R Z7582 u21 21) u85 85),Z488⟩,⟨(R u91 Z1423 91),(R Z4624 u112 112),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2198 108),Z5441,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 Z3117 57),Z6761,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z677,Z4184,Z7747,Z677⟩,⟨Z1549,Z4919,Z1549,Z1549⟩,⟨Z2398,(R Z5625 u112 112),Z2398,Z2398⟩,⟨Z3264,(R Z6916 u6 6),Z3264,Z3264⟩⟩,⟨⟨(R u82 Z918 82),Z4350,(R u82 Z918 82),(R u82 Z918 82)⟩,⟨(R Z1788 u36 36),Z5100,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R u52 (R Z2673 u36 36) 52) u56 56),(R Z5782 u36 36),(R (R u52 (R Z2673 u36 36) 52) u56 56),(R (R u52 (R Z2673 u36 36) 52) u56 56)⟩,⟨Z3460,(R Z7041 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3760,Z7252,(R u72 Z174 72)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4532,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R Z5276 u36 36),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u121 Z2937 121),(R (R Z6438 u21 21) u85 85),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4088,(R (R Z7603 u21 21) u85 85),(R u27 Z518 27)⟩,⟨(R Z1494 u85 85),(R (R Z4657 u56 56) u112 112),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u108 Z2264 108),(R Z5472 u36 36),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z3174,(R Z6819 u88 88),Z3174,Z3174⟩⟩,⟨⟨Z707,Z4230,Z7788,Z707⟩,⟨(R u91 Z1584 91),(R Z4984 u112 112),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2438,(R Z5671 u36 36),Z2438,Z2438⟩,⟨Z3295,(R (R (R Z6963 u6 6) u21 21) u85 85),Z3295,Z3295⟩⟩,⟨⟨(R u82 Z935 82),Z4386,(R u82 Z935 82),(R u82 Z935 82)⟩,⟨(R u108 Z1849 108),(R Z5128 u36 36),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R Z5849 u56 56) u112 112),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,⟨Z3564,(R (R Z7098 u21 21) u85 85),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3619,Z7135,(R u65 Z28 65)⟩,⟨(R u52 Z1007 52),Z4434,(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨(R u101 Z1898 101),(R Z5172 u112 112),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2805,(R Z6040 u6 6),Z2805,Z2805⟩⟩,⟨⟨Z352,Z3833,(R (R Z7323 u21 21) u85 85),Z352⟩,⟨(R u91 Z1378 91),(R Z4570 u36 36),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2137,(R (R Z5375 u36 36) u112 112),Z2137,Z2137⟩,⟨(R u121 Z2973 121),(R Z6713 u6 6),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4128,(R Z7650 u88 88),(R (R Z591 u16 16) u44 44)⟩,⟨Z1515,Z4692,Z1515,Z1515⟩,⟨(R u101 Z2317 101),Z5529,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3200,Z6871,Z3200,Z3200⟩⟩,⟨⟨(R u80 Z753 80),Z4282,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u80 Z1635 80),(R Z5040 u112 112),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u82 Z2577 82),(R (R Z5734 u56 56) u112 112),(R u82 Z2577 82),(R u82 Z2577 82)⟩,⟨Z3337,(R Z6993 u6 6),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3666,Z7165,(R u82 (R u65 Z67 65) 82)⟩,⟨Z1156,Z4470,Z1156,Z1156⟩,⟨Z1957,Z5191,Z1957,Z1957⟩,⟨Z2849,(R Z6084 u6 6),Z2849,Z2849⟩⟩,⟨⟨(R u65 Z443 65),Z3874,(R (R (R Z7567 u21 21) u85 85) u88 88),(R u65 Z443 65)⟩,⟨(R u27 Z1395 27),Z4600,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2159 108),(R Z5413 u56 56),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6739,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z643,Z4160,Z7695,Z643⟩,⟨Z1537,Z4728,Z1537,Z1537⟩,⟨(R Z2377 u112 112),Z5595,(R Z2377 u112 112),(R Z2377 u112 112)⟩,⟨Z3239,(R Z6900 u6 6),Z3239,Z3239⟩⟩,⟨⟨(R u80 Z815 80),Z4318,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R Z1737 u38 38),(R Z5084 u56 56),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2641 u116 116),(R Z5767 u36 36),(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3420,(R Z7015 u6 6),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3742,(R (R Z7224 u21 21) u85 85),(R u65 Z125 65)⟩,⟨(R (R Z1224 u8 8) u56 56),Z4508,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u101 Z1995 101),Z5244,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R (R Z2910 u88 88) u116 116),(R (R (R Z6404 u21 21) u85 85) u88 88),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨Z497,Z4058,(R (R Z7587 u21 21) u85 85),Z497⟩,⟨(R u91 Z1427 91),(R Z4634 u56 56),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2205 108),(R Z5447 u112 112),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z3136 121),(R Z6767 u88 88),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R (R Z692 u6 6) u16 16),Z4194,Z7758,(R (R Z692 u6 6) u16 16)⟩,⟨Z1553,Z4925,Z1553,Z1553⟩,⟨Z2406,(R Z5639 u56 56),Z2406,Z2406⟩,⟨Z3270,(R Z6922 u6 6),Z3270,Z3270⟩⟩,⟨⟨(R u82 Z923 82),Z4358,(R u82 Z923 82),(R u82 Z923 82)⟩,⟨Z1800,Z5110,Z1800,Z1800⟩,⟨(R u37 Z2708 37),(R Z5787 u36 36),(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3483,Z7045,Z3483,Z3483⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3783,Z7259,(R u72 Z186 72)⟩,⟨Z1330,(R Z4540 u56 56),Z1330,Z1330⟩,⟨(R u72 Z2056 72),Z5290,(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨(R u121 Z2941 121),Z6494,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4096 u112 112),(R (R Z7609 u21 21) u85 85),(R u91 Z544 91)⟩,⟨(R Z1499 u85 85),(R Z4662 u112 112),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R (R u108 Z2271 108) u112 112),(R Z5481 u112 112),(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,⟨Z3180,(R Z6827 u88 88),Z3180,Z3180⟩⟩,⟨⟨(R u80 Z711 80),Z4246,Z7806,(R u80 Z711 80)⟩,⟨(R u91 Z1591 91),Z4993,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2460 u16 16) u44 44),(R Z5692 u112 112),(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,⟨Z3303,(R (R (R Z6969 u6 6) u21 21) u85 85),Z3303,Z3303⟩⟩,⟨⟨(R u27 Z947 27),(R Z4396 u112 112),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u108 Z1862 108),(R Z5138 u36 36),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2788,(R Z5853 u56 56),Z2788,Z2788⟩,⟨Z3572,(R (R Z7104 u21 21) u85 85),Z3572,Z3572⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38664 ok38664)
