import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s34350 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375425) (lf 57349) (lf 57349)) (node (lf 11342766217) (lf 8412499009715336232988) (lf 11342766217) (lf 11342766217)) (node (lf 14430052487) (lf 96762392371248) (lf 14430052487) (lf 14430052487)) (node (lf 139104127639725) (lf 129752707727386) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1171471) (lf 3539327) (lf 1171471) (lf 1171471)) (node (lf 1369129474381414440) (lf 8265105209906579554348) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1745093) (lf 8190993954647226564616) (lf 1745093) (lf 1745093)) (node (lf 1859763) (lf 129754184122416) (lf 1859763) (lf 1859763))) (node (node (lf 8043618172539944263818) (lf 138554572365948) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953526441) (lf 9127223304) (lf 12953526441) (lf 12953526441)) (node (lf 105785658228184424395685918) (lf 9445372553860781031436) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 17249050875) (lf 1071978764487606352) (lf 17249050875) (lf 17249050875))) (node (node (lf 53330676293663) (lf 138550948364346) (lf 53330676293663) (lf 53330676293663)) (node (lf 8523341883) (lf 792718204798894106) (lf 8523341883) (lf 8523341883)) (node (lf 1892455) (lf 7231817309306648477710) (lf 1892455) (lf 1892455)) (lf 9482770506747171700928))) (node (node (node (lf 89070240874630) (lf 3260753) (lf 89070240874630) (lf 89070240874630)) (node (lf 33538393350157) (lf 8265105201110486532124) (lf 33538393350157) (lf 33538393350157)) (node (lf 1695949) (lf 107764152664132) (lf 1695949) (lf 1695949)) (node (lf 13503584176538449985582) (lf 8707745992987516633114) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1269907) (lf 14227767363) (lf 1269907) (lf 1269907)) (node (lf 434227) (lf 9298023806540972556346) (lf 434227) (lf 434227)) (node (lf 8120868889) (lf 8707583853505326350344) (lf 8120868889) (lf 8120868889)) (node (lf 16980549845) (lf 14898937936) (lf 16980549845) (lf 16980549845))) (node (node (lf 10537361549) (lf 136349911810076) (lf 10537361549) (lf 10537361549)) (node (lf 1126003273486450842) (lf 720652909616037900) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 6510338129) (lf 720652911562194956) (lf 6510338129) (lf 6510338129)) (lf 115457138711704186634747966)) (node (node (lf 123708011454617) (lf 17047289982) (lf 123708011454617) (lf 123708011454617)) (node (lf 35738356162593) (lf 846764698862321696) (lf 35738356162593) (lf 35738356162593)) (node (lf 66527500738601) (lf 103363622961166) (lf 66527500738601) (lf 66527500738601)) (lf 3178765))) (node (node (node (lf 1171591) (lf 3309929) (lf 1171591) (lf 1171591)) (node (lf 1433647) (lf 7895981169550786134046) (lf 1433647) (lf 1433647)) (node (lf 15906480269) (lf 135805658841168) (lf 15906480269) (lf 15906480269)) (node (lf 9372026984762097385646) (lf 140748226822176) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 116560313417880) (lf 1008892087766876188) (lf 116560313417880) (lf 116560313417880)) (node (lf 1548469) (lf 1117018065336205412) (lf 1548469) (lf 1548469)) (node (lf 16846151899) (lf 8191201120230085984264) (lf 16846151899) (lf 16846151899)) (node (lf 113643749955258445950943288) (lf 882802289357127728) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 52229017165851) (lf 105564391079976) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723570745373) (lf 1112516660705427468) (lf 68723570745373) (lf 68723570745373)) (node (lf 6778806307) (lf 792710505600253964) (lf 6778806307) (lf 6778806307)) (lf 70927023841401)) (node (node (lf 12148121769) (lf 16913399932) (lf 12148121769) (lf 12148121769)) (node (lf 106115557171361) (lf 12013928496) (lf 106115557171361) (lf 106115557171361)) (node (lf 136905372803273) (lf 8707709957593427836942) (lf 136905372803273) (lf 136905372803273)) (lf 3211553))) (node (node (node (lf 106507) (lf 3473779) (lf 106507) (lf 106507)) (node (lf 131403384938639) (lf 1135017068535447592) (lf 131403384938639) (lf 131403384938639)) (node (lf 22549241934) (lf 76974940848136) (lf 22549241934) (lf 22549241934)) (node (lf 1153054011597586608) (lf 9445615759235775758368) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 88520954929289) (lf 131953476067380) (lf 88520954929289) (lf 88520954929289)) (node (lf 1368215) (lf 1080990369707769956) (lf 1368215) (lf 1368215)) (node (lf 16980287645) (lf 8707908112678497615880) (lf 16980287645) (lf 16980287645)) (node (lf 16980598971) (lf 8781713131959281877052) (lf 16980598971) (lf 16980598971))) (node (node (lf 105014032031887) (lf 136350985551916) (lf 105014032031887) (lf 105014032031887)) (node (lf 139101174472861) (lf 882783596854009870) (lf 139101174472861) (lf 139101174472861)) (node (lf 128108474425541) (lf 1062926485121794060) (lf 128108474425541) (lf 128108474425541)) (lf 141304359002305)) (node (node (lf 15503532199) (lf 6346436651858344083484) (lf 15503532199) (lf 15503532199)) (node (lf 680003) (lf 15570108467) (lf 680003) (lf 680003)) (node (lf 15906726115) (lf 9445777878926756741134) (lf 15906726115) (lf 15906726115)) (lf 3326257)))) (node (node (node (node (lf 90119) (lf 3178821) (lf 90119) (lf 90119)) (node (lf 12416589993) (lf 8412553052910864777244) (lf 12416589993) (lf 12416589993)) (node (lf 126457663258758) (lf 1062946277069520944) (lf 126457663258758) (lf 126457663258758)) (node (lf 139104396091565) (lf 7231916395095520575514) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9961593105863866925062) (lf 10201686040) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 132503030849705) (lf 1135039059036438572) (lf 132503030849705) (lf 132503030849705)) (node (lf 14967038163) (lf 84671522357256) (lf 14967038163) (lf 14967038163)) (node (lf 8389599349) (lf 12617121852) (lf 8389599349) (lf 8389599349))) (node (node (lf 18143888236557) (lf 13423018008) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711622825) (lf 882803942382665736) (lf 16711622825) (lf 16711622825)) (node (lf 123710025097375) (lf 6936669403027247153164) (lf 123710025097375) (lf 123710025097375)) (node (lf 17249050869) (lf 1153049056546455632) (lf 17249050869) (lf 17249050869))) (node (node (lf 10625612834976808796184) (lf 16107700288) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12953575611) (lf 98416626106394) (lf 12953575611) (lf 12953575611)) (node (lf 131407277777123) (lf 9445426598155821203470) (lf 131407277777123) (lf 131407277777123)) (lf 9482761497348356702400))) (node (node (node (lf 1105927) (lf 3227993) (lf 1105927) (lf 1105927)) (node (lf 1351139265865973805) (lf 9150593952646429409308) (lf 1351139265865973805) (lf 1351139265865973805)) (node (lf 1794255) (lf 1062957271447273523) (lf 1794255) (lf 1794255)) (node (lf 140203907735783) (lf 1071941381092147226) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12147957907) (lf 15301959780) (lf 12147957907) (lf 12147957907)) (node (lf 1482931) (lf 1008916280579457088) (lf 1482931) (lf 1482931)) (node (lf 1549304248956256280) (lf 103363220307976) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 16443416757) (lf 17180917840) (lf 16443416757) (lf 16443416757))) (node (node (lf 1319069) (lf 94568603549726) (lf 1319069) (lf 1319069)) (node (lf 35738222026797) (lf 16577036300) (lf 35738222026797) (lf 35738222026797)) (node (lf 53332689952801) (lf 8781370831999322030092) (lf 53332689952801) (lf 53332689952801)) (lf 141304358985951)) (node (node (lf 1008911880453079196) (lf 136353804124246) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 70922862567457) (lf 135800424103968) (lf 70922862567457) (lf 70922862567457)) (node (lf 1621361843598295080) (lf 127552879132686) (lf 1621361843598295080) (lf 1621361843598295080)) (lf 3293453))) (node (node (node (lf 1188963496369373188) (lf 3260781) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 61026184060943) (lf 9150539910550412492830) (lf 61026184060943) (lf 61026184060943)) (node (lf 5436465167) (lf 140754065293392) (lf 5436465167) (lf 5436465167)) (node (lf 132507192107185) (lf 8560081971703559094304) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10268893319) (lf 1144000076588236828) (lf 10268893319) (lf 10268893319)) (node (lf 93696104730989123072213014) (lf 1135043458961997944) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 15101288661) (lf 882780299124572168) (lf 15101288661) (lf 15101288661)) (node (lf 1153058410315284712) (lf 999895880608383024) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 86441664369572614550765582) (lf 16107503656) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 95509714830349899516968988) (lf 1112519959240359948) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15369789603) (lf 8781442889593360089100) (lf 15369789603) (lf 15369789603)) (lf 70927023808577)) (node (node (lf 98967590600866) (lf 139654889193596) (lf 98967590600866) (lf 98967590600866)) (node (lf 141300197728417) (lf 13153894451) (lf 141300197728417) (lf 141300197728417)) (node (lf 9150666052579048063144) (lf 8560172033800502018062) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3375401))) (node (node (node (lf 1171595) (lf 3375481) (lf 1171595) (lf 1171595)) (node (lf 1071953480082833550) (lf 1117024660258488360) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 6107603027) (lf 630578719991365640) (lf 6107603027) (lf 6107603027)) (node (lf 1007667) (lf 1071944679627030560) (lf 1007667) (lf 1007667))) (node (node (lf 101715631349897) (lf 1144016569262653498) (lf 101715631349897) (lf 101715631349897)) (node (lf 1515577) (lf 1144050660901109880) (lf 1515577) (lf 1515577)) (node (lf 1135030266031079580) (lf 9445795890026731372552) (lf 1135030266031079580) (lf 1135030266031079580)) (node (lf 16846250171) (lf 1071964470836330564) (lf 16846250171) (lf 16846250171))) (node (node (lf 7010483411371519295630) (lf 16107552814) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 7084401006900703232156) (lf 999897533097164814) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15369789637) (lf 8707863078881247084556) (lf 15369789637) (lf 15369789637)) (lf 141304358904001)) (node (node (lf 15503581351) (lf 1080956280014962716) (lf 15503581351) (lf 15503581351)) (node (lf 1459212463387459588) (lf 15838576691) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1126030764565946594) (lf 6936696432321592819738) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3522869)))) (node (node (node (node (lf 548899) (lf 3342661) (lf 548899) (lf 548899)) (node (lf 15637881001) (lf 1026930676673052700) (lf 15637881001) (lf 15637881001)) (node (lf 13490495625) (lf 999902477677985843) (lf 13490495625) (lf 13490495625)) (node (lf 8855504637150434525356) (lf 8781442897289941483546) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 113811198697607) (lf 11275427880) (lf 113811198697607) (lf 113811198697607)) (node (lf 132504104607913) (lf 1117024660661141550) (lf 132504104607913) (lf 132504104607913)) (node (lf 6510272597) (lf 8707556831907562078216) (lf 6510272597) (lf 6510272597)) (node (lf 8389566517) (lf 130854501072956) (lf 8389566517) (lf 8389566517))) (node (node (lf 1279055281669775386) (lf 92369446043676) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 11585104751533025091634) (lf 999897532694511624) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 140202699579551) (lf 8559982881516640485388) (lf 140202699579551) (lf 140202699579551)) (node (lf 16980549869) (lf 8781695136252470034526) (lf 16980549869) (lf 16980549869))) (node (node (lf 10625756967207516209176) (lf 14228717652) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12819325103) (lf 1153006175592538138) (lf 12819325103) (lf 12819325103)) (node (lf 15638257831) (lf 7231844330904412749838) (lf 15638257831) (lf 15638257831)) (lf 3318163))) (node (node (node (lf 1543626759) (lf 3318163) (lf 1543626759) (lf 1543626759)) (node (lf 103915728511117) (lf 1080989265364287516) (lf 103915728511117) (lf 103915728511117)) (node (lf 1794187) (lf 1153029268759904324) (lf 1794187) (lf 1794187)) (node (lf 131407411994799) (lf 96767761055776) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 12147990681) (lf 16644137080) (lf 12147990681) (lf 12147990681)) (node (lf 1482805) (lf 1135039060378615872) (lf 1482805) (lf 1482805)) (node (lf 6107586587) (lf 127552476479496) (lf 6107586587) (lf 6107586587)) (node (lf 974951) (lf 140752387571806) (lf 974951) (lf 974951))) (node (node (lf 12684861581) (lf 123155906297886) (lf 12684861581) (lf 12684861581)) (node (lf 33539064438813) (lf 882782497342382092) (lf 33539064438813) (lf 33539064438813)) (node (lf 8657838113) (lf 107761535320076) (lf 8657838113) (lf 8657838113)) (lf 140204578824415)) (node (node (lf 1859747) (lf 136354475212896) (lf 1859747) (lf 1859747)) (node (lf 96718788228421268288241712) (lf 1062937480237834272) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 132506789404873) (lf 6936768483318561112078) (lf 132506789404873) (lf 132506789404873)) (lf 3244303))) (node (node (node (lf 92919001325703) (lf 3211631) (lf 92919001325703) (lf 92919001325703)) (node (lf 11142328850567662002214) (lf 900815594260381736) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1827023) (lf 1062977062656868403) (lf 1827023) (lf 1827023)) (node (lf 141303419347177) (lf 8191201133424225517600) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10671546503) (lf 1144001176099864606) (lf 10671546503) (lf 10671546503)) (node (lf 1515671) (lf 9150593983432754987092) (lf 1515671) (lf 1515671)) (node (lf 16980336797) (lf 999873890375827464) (lf 16980336797) (lf 16980336797)) (node (lf 1153058410315186360) (lf 8707863098672456384560) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 122606352326811) (lf 98967589650476) (lf 122606352326811) (lf 122606352326811)) (node (lf 139100906021045) (lf 1112477078420455438) (lf 139100906021045) (lf 139100906021045)) (node (lf 1876069) (lf 8781496932788888633356) (lf 1876069) (lf 1876069)) (lf 70926889394241)) (node (node (lf 125356406571176) (lf 8265096191712208519192) (lf 125356406571176) (lf 125356406571176)) (node (lf 141300197630113) (lf 655411) (lf 141300197630113) (lf 141300197630113)) (node (lf 9150666052578913616040) (lf 1062927584633421838) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3359023))) (node (node (node (lf 1206980094170578948) (lf 3375485) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 26941189365801) (lf 9297969755648862617644) (lf 26941189365801) (lf 26941189365801)) (node (lf 981902380739747986) (lf 8781280757807751200776) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 2007267) (lf 8781650066171335786528) (lf 2007267) (lf 2007267))) (node (node (lf 85232590831888008332066826) (lf 1135012668542779456) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362543129) (lf 630578718045208584) (lf 4362543129) (lf 4362543129)) (node (lf 69825498701915) (lf 78074720927756) (lf 69825498701915) (lf 69825498701915)) (node (lf 70926889607277) (lf 8781650085962545086532) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 8191210140627843072142) (lf 16107601972) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 9298010295745849426076) (lf 1071955127135223822) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 134705812644037) (lf 8781695091172493295628) (lf 134705812644037) (lf 134705812644037)) (lf 141304224686305)) (node (node (lf 26940786663433) (lf 7822194192156302082076) (lf 26940786663433) (lf 26940786663433)) (node (lf 125908377215173) (lf 15972810803) (lf 125908377215173) (lf 125908377215173)) (node (lf 68726792478765) (lf 8707583863400931000346) (lf 68726792478765) (lf 68726792478765)) (lf 3473719)))) (node (node (node (node (lf 1335431) (lf 3342667) (lf 1335431) (lf 1335431)) (node (lf 128104984289417) (lf 1135017067730141212) (lf 128104984289417) (lf 128104984289417)) (node (lf 745551) (lf 1071960077420576828) (lf 745551) (lf 745551)) (node (lf 1957999) (lf 8781496940485470027802) (lf 1957999) (lf 1957999))) (node (node (lf 927837191354310794) (lf 12483387450) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1080969475564880044) (lf 1080969475765305396) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 6510272537) (lf 6936696422425988169736) (lf 6510272537) (lf 6510272537)) (node (lf 16712114405) (lf 127556503011396) (lf 16712114405) (lf 16712114405))) (node (node (lf 10537361549) (lf 117658213859356) (lf 10537361549) (lf 10537361549)) (node (lf 138001394393243) (lf 639588116323221516) (lf 138001394393243) (lf 138001394393243)) (node (lf 9371954918371161129118) (lf 87970325725196) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 2089087) (lf 9445804950002544263272) (lf 2089087) (lf 2089087))) (node (node (lf 123705863954585) (lf 15436677222) (lf 123705863954585) (lf 123705863954585)) (node (lf 17114325167) (lf 16577200160) (lf 17114325167) (lf 17114325167)) (node (lf 1908841) (lf 8707583856803861233678) (lf 1908841) (lf 1908841)) (lf 3178761))) (node (node (node (lf 11208302727) (lf 3457381) (lf 11208302727) (lf 11208302727)) (node (lf 15906349229) (lf 9150620974244193681436) (lf 15906349229) (lf 15906349229)) (node (lf 15906480325) (lf 135805256138832) (lf 15906480325) (lf 15906480325)) (node (lf 9372026984762366017742) (lf 122056528871456) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 98966516727954) (lf 774704907143184412) (lf 98966516727954) (lf 98966516727954)) (node (lf 12685090997) (lf 1117015866312949856) (lf 12685090997) (lf 12685090997)) (node (lf 1794259) (lf 7231916385199915925512) (lf 1794259) (lf 1794259)) (node (lf 2023639) (lf 140753327095916) (lf 2023639) (lf 2023639))) (node (node (lf 1302559) (lf 139648580960286) (lf 1302559) (lf 1302559)) (node (lf 68723839311925) (lf 135799081926668) (lf 68723839311925) (lf 68723839311925)) (node (lf 141302345490593) (lf 129751768203276) (lf 141302345490593) (lf 141302345490593)) (lf 9445881521099733975230)) (node (node (lf 15369314467) (lf 136354743648356) (lf 15369314467) (lf 15369314467)) (node (lf 106115691323553) (lf 1153009474127421472) (lf 106115691323553) (lf 106115691323553)) (node (lf 132506789388489) (lf 8707655914397899292686) (lf 132506789388489) (lf 132506789388489)) (lf 3195163))) (node (node (node (lf 109961364447366) (lf 3342703) (lf 109961364447366) (lf 109961364447366)) (node (lf 131403519221927) (lf 1026930677478359080) (lf 131403519221927) (lf 131403519221927)) (node (lf 14966972559) (lf 1153049056546578536) (lf 14966972559) (lf 14966972559)) (node (lf 1153054011731837160) (lf 882793493264105504) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1253401) (lf 1135001673426501676) (lf 1253401) (lf 1253401)) (node (lf 1466519) (lf 1080990369439334496) (lf 1466519) (lf 1466519)) (node (lf 16980385997) (lf 8560289124092278980616) (lf 16980385997) (lf 16980385997)) (node (lf 8523833403) (lf 8560172059089269456956) (lf 8523833403) (lf 8523833403))) (node (node (lf 122606352326799) (lf 117659287601196) (lf 122606352326799) (lf 122606352326799)) (node (lf 106115557138605) (lf 792711603165724686) (lf 106115557138605) (lf 106115557138605)) (node (lf 64328745918533) (lf 8707745985290935238668) (lf 64328745918533) (lf 64328745918533)) (lf 14167680481138641207360)) (node (node (lf 6912548903) (lf 9150593950447406153752) (lf 6912548903) (lf 6912548903)) (node (lf 9445602264933595480224) (lf 14898937907) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 8255283307) (lf 8781650056275731136526) (lf 8255283307) (lf 8255283307)) (lf 3178801))) (node (node (node (lf 94568470126730) (lf 3359103) (lf 94568470126730) (lf 94568470126730)) (node (lf 11215908654132681343016) (lf 9298023798844391161900) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14295916741) (lf 78074452492296) (lf 14295916741) (lf 14295916741)) (node (lf 2056419) (lf 107763951239216) (lf 2056419) (lf 2056419))) (node (node (lf 102815008792731) (lf 1117015862219309152) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953526453) (lf 806222407751811080) (lf 12953526453) (lf 12953526453)) (node (lf 69825364418591) (lf 8190993956846249820172) (lf 69825364418591) (lf 69825364418591)) (node (lf 114852675792889672658419772) (lf 9445795923012080205892) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 35736342749213) (lf 123157785346106) (lf 35736342749213) (lf 35736342749213)) (node (lf 4362592303) (lf 10335182874) (lf 4362592303) (lf 4362592303)) (node (lf 16443613413) (lf 9445804899425009385484) (lf 16443613413) (lf 16443613413)) (lf 141303956250817)) (node (node (lf 57727649128457) (lf 9150359765465805717532) (lf 57727649128457) (lf 57727649128457)) (node (lf 125358554284229) (lf 17180917811) (lf 125358554284229) (lf 125358554284229)) (node (lf 1639378441399517228) (lf 107762474844186) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3195197))))) (node (node (node (node (node (lf 90117) (lf 3408193) (lf 90117) (lf 90117)) (node (lf 15637749927) (lf 900822190524940316) (lf 15637749927) (lf 15637749927)) (node (lf 15503794311) (lf 135801497845808) (lf 15503794311) (lf 15503794311)) (node (lf 139104396091621) (lf 130852219371546) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 43432789794823) (lf 3211649) (lf 43432789794823) (lf 43432789794823)) (node (lf 106114751783085) (lf 9371909854331165917228) (lf 106114751783085) (lf 106114751783085)) (node (lf 2007253) (lf 8707502788712033533960) (lf 2007253) (lf 2007253)) (node (lf 1728691) (lf 130853695766576) (lf 1728691) (lf 1728691))) (node (node (lf 8043618171440365453450) (lf 1135043454868357240) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953526425) (lf 12013600776) (lf 12953526425) (lf 12953526425)) (node (lf 123710025195679) (lf 5903651734897633214476) (lf 123710025195679) (lf 123710025195679)) (node (lf 16980599021) (lf 1153043558988234832) (lf 16980599021) (lf 16980599021))) (node (node (lf 53328528777241) (lf 139650460008506) (lf 53328528777241) (lf 53328528777241)) (node (lf 4228243487) (lf 1112485875318915098) (lf 4228243487) (lf 4228243487)) (node (lf 13208400242012188368994) (lf 8191048001141289992206) (lf 13208400242012188368994) (lf 13208400242012188368994)) (lf 9482770506747171569856))) (node (node (node (lf 872488965) (lf 3293521) (lf 872488965) (lf 872488965)) (node (lf 59927477755949) (lf 9150548916650155622428) (lf 59927477755949) (lf 59927477755949)) (node (lf 1794253) (lf 107760126132292) (lf 1794253) (lf 1794253)) (node (lf 13503584176538181550126) (lf 999883785980477466) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1728659) (lf 14362435670) (lf 1728659) (lf 1728659)) (node (lf 483379) (lf 1035937877941076026) (lf 483379) (lf 483379)) (node (lf 8120967193) (lf 8781370829800298774536) (lf 8120967193) (lf 8120967193)) (node (lf 16980549813) (lf 15570108496) (lf 16980549813) (lf 16980549813))) (node (node (lf 12684861595) (lf 138548935098396) (lf 12684861595) (lf 12684861595)) (node (lf 1126004372998078618) (lf 9395658764) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8657838175) (lf 8191075021639542636556) (lf 8657838175) (lf 8657838175)) (lf 115457138711704186634616894)) (node (node (lf 864779649745649816) (lf 16107864148) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 70922862583841) (lf 87966299349024) (lf 70922862583841) (lf 70922862583841)) (node (lf 1621361843598311524) (lf 107761669537806) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3195149))) (node (node (node (lf 1237127) (lf 3178861) (lf 1237127) (lf 1237127)) (node (lf 26941189316623) (lf 8264916051025648255006) (lf 26941189316623) (lf 26941189316623)) (node (lf 1695823) (lf 140746078945331) (lf 1695823) (lf 1695823)) (node (lf 9372022478413690945710) (lf 7231916398394055458848) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 2080579607) (lf 131951865454620) (lf 2080579607) (lf 2080579607)) (node (lf 2007221) (lf 131956832010342) (lf 2007221) (lf 2007221)) (node (lf 14967070875) (lf 8560136001704948105224) (lf 14967070875) (lf 14967070875)) (node (lf 141303956283625) (lf 8191237171017337569328) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 18144022421519) (lf 13423149096) (lf 18144022421519) (lf 18144022421519)) (node (lf 95507501207548606221221916) (lf 1062947927746248716) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 106993846205060452603936802) (lf 8191147079233580695564) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 70927023841377)) (node (node (lf 15369347241) (lf 17047617662) (lf 15369347241) (lf 15369347241)) (node (lf 141300197728441) (lf 12616958003) (lf 141300197728441) (lf 141300197728441)) (node (lf 136905372803241) (lf 8781496933888400261134) (lf 136905372803241) (lf 136905372803241)) (lf 3244321))) (node (node (node (lf 122891) (lf 3506547) (lf 122891) (lf 122891)) (node (lf 131404458745999) (lf 1144024267790204968) (lf 131404458745999) (lf 131404458745999)) (node (lf 184724396580942) (lf 6493884492663606050824) (lf 184724396580942) (lf 184724396580942)) (node (lf 1007733) (lf 999887084515360800) (lf 1007733) (lf 1007733))) (node (node (lf 10805780617) (lf 864793392365174842) (lf 10805780617) (lf 10805780617)) (node (lf 2023591) (lf 1117024664285020260) (lf 2023591) (lf 2023591)) (node (lf 1135030266031145164) (lf 8781695088973470040072) (lf 1135030266031145164) (lf 1135030266031145164)) (node (lf 17114816747) (lf 999906875724660804) (lf 17114816747) (lf 17114816747))) (node (node (lf 122606218076303) (lf 138550008840236) (lf 122606218076303) (lf 122606218076303)) (node (lf 103915996946589) (lf 882803942785318926) (lf 103915996946589) (lf 103915996946589)) (node (lf 15638241507) (lf 1071933684510752780) (lf 15638241507) (lf 15638241507)) (lf 141304358969569)) (node (node (lf 11745419427) (lf 900812294920142876) (lf 11745419427) (lf 11745419427)) (node (lf 811075) (lf 15570722920) (lf 811075) (lf 811075)) (node (lf 16846266603) (lf 8781713106670514438158) (lf 16846266603) (lf 16846266603)) (lf 3375413)))) (node (node (node (node (lf 155655) (lf 3195205) (lf 155655) (lf 155655)) (node (lf 11879653513) (lf 1080966175619760156) (lf 11879653513) (lf 11879653513)) (node (lf 126458200129670) (lf 1112518862144634928) (lf 126458200129670) (lf 126458200129670)) (node (lf 139104127590573) (lf 8191147086930162090010) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9961593105864873598986) (lf 10470121500) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 132504104607919) (lf 1008916279371497518) (lf 132504104607919) (lf 132504104607919)) (node (lf 14430134423) (lf 6936669400828223897608) (lf 14430134423) (lf 14430134423)) (node (lf 8121131109) (lf 122058407919676) (lf 8121131109) (lf 8121131109))) (node (node (lf 33537319477275) (lf 123155503644696) (lf 33537319477275) (lf 33537319477275)) (node (lf 16711622809) (lf 74772159815688) (lf 16711622809) (lf 16711622809)) (node (lf 140202833862815) (lf 7231817308207136849932) (lf 140202833862815) (lf 140202833862815)) (node (lf 17249050861) (lf 1153051255569743952) (lf 17249050861) (lf 17249050861))) (node (node (lf 10625756950164884652056) (lf 136352327729216) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12953575599) (lf 135800021450778) (lf 12953575599) (lf 12953575599)) (node (lf 15638257891) (lf 87970459942926) (lf 15638257891) (lf 15638257891)) (lf 3162371))) (node (node (node (lf 1006706695) (lf 3490139) (lf 1006706695) (lf 1006706695)) (node (lf 12685025453) (lf 9298167905236374257692) (lf 12685025453) (lf 12685025453)) (node (lf 1925327) (lf 1062957272185798724) (lf 1925327) (lf 1925327)) (node (lf 132507192058031) (lf 8707863086577828479002) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14295441555) (lf 1966091) (lf 14295441555) (lf 14295441555)) (node (lf 1532083) (lf 1080987068756918336) (lf 1532083) (lf 1532083)) (node (lf 1794139) (lf 107761266884616) (lf 1794139) (lf 1794139)) (node (lf 9298276040562678857908) (lf 127558247841886) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 103914654638221) (lf 102265185058846) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723839311931) (lf 1112485874379390988) (lf 68723839311931) (lf 68723839311931)) (node (lf 70925010329633) (lf 9445453618654073847820) (lf 70925010329633) (lf 70925010329633)) (lf 141304358887647)) (node (node (lf 1008911880453079192) (lf 139652339056726) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 35737953509409) (lf 999887084515123232) (lf 35737953509409) (lf 35737953509409)) (node (lf 132506789404901) (lf 129751902421006) (lf 132506789404901) (lf 132506789404901)) (lf 3326221))) (node (node (node (lf 1188972292462395396) (lf 3309933) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 61026049777679) (lf 9150548917749667250206) (lf 61026049777679) (lf 61026049777679)) (node (lf 7449862223) (lf 1112516666208354398) (lf 7449862223) (lf 7449862223)) (node (lf 141303419363561) (lf 8707655924293503942688) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14429659287) (lf 837756401438113822) (lf 14429659287) (lf 14429659287)) (node (lf 1515699) (lf 1144050658216755320) (lf 1515699) (lf 1515699)) (node (lf 16980386011) (lf 8191237149027105013768) (lf 16980386011) (lf 16980386011)) (node (lf 9445854497302812360888) (lf 1044931877553176624) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 88521357615255) (lf 136350717116456) (lf 88521357615255) (lf 88521357615255)) (node (lf 106115557187765) (lf 1153019920293822476) (lf 106115557187765) (lf 106115557187765)) (node (lf 15772475619) (lf 7231970430594467725324) (lf 15772475619) (lf 15772475619)) (lf 70927023611969)) (node (node (lf 125355869667490) (lf 1080949682676662296) (lf 125355869667490) (lf 125355869667490)) (node (lf 106115288670369) (lf 13154803780) (lf 106115288670369) (lf 106115288670369)) (node (lf 8855486620552901755048) (lf 8781532962685419290638) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3408169))) (node (node (node (lf 1269899) (lf 3449251) (lf 1269899) (lf 1269899)) (node (lf 1071961176731410574) (lf 1144046258022760488) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14430150867) (lf 8190984947447971807240) (lf 14430150867) (lf 14430150867)) (node (lf 111830139851395718072385586) (lf 1153009474127659040) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 828750302635278472) (lf 1008911878976176192) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4362543157) (lf 1144052859924365436) (lf 4362543157) (lf 4362543157)) (node (lf 1135026967093543068) (lf 9445804897225986129928) (lf 1135026967093543068) (lf 1135026967093543068)) (node (lf 16846119099) (lf 1153029265336959044) (lf 16846119099) (lf 16846119099))) (node (node (lf 8191075032088930599054) (lf 102266661453876) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 9298023808194401697964) (lf 1112511163281424398) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 134706081112293) (lf 8781650055176219508748) (lf 134706081112293) (lf 134706081112293)) (lf 141304358772929)) (node (node (lf 15503515783) (lf 9150341751067296202780) (lf 15503515783) (lf 15503515783)) (node (lf 1459221259480481796) (lf 15839158380) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1941613) (lf 7231844337501482516506) (lf 1941613) (lf 1941613)) (lf 3359031)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162443) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637749897) (lf 1035937875927810076) (lf 15637749897) (lf 15637749897)) (node (lf 15638012041) (lf 1112516663926652988) (lf 15638012041) (lf 15638012041)) (node (lf 9298240007368015970476) (lf 7231970438291049119770) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 783713206178758790) (lf 11543863340) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 864788446912544936) (lf 7084387492795500675124) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 8120885333) (lf 8781343808202534502408) (lf 8120885333) (lf 8120885333)) (node (lf 7852564565) (lf 140750105870396) (lf 7852564565) (lf 7852564565))) (node (node (lf 10805813403) (lf 94568469331996) (lf 10805813403) (lf 10805813403)) (node (lf 11585104751532957909018) (lf 1112511162878771208) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9371954918371161194702) (lf 8707556834106585333772) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 16980549821) (lf 8781713150650979549278) (lf 16980549821) (lf 16980549821))) (node (node (lf 88521357631641) (lf 14362935382) (lf 88521357631641) (lf 88521357631641)) (node (lf 12819325087) (lf 10737836064) (lf 12819325087) (lf 12819325087)) (node (lf 16040911075) (lf 720654011073822734) (lf 16040911075) (lf 16040911075)) (lf 3326211))) (node (node (node (lf 2617368583) (lf 3514795) (lf 2617368583) (lf 2617368583)) (node (lf 130304812916909) (lf 9150611967044938924060) (lf 130304812916909) (lf 130304812916909)) (node (lf 1925259) (lf 122057803939920) (lf 1925259) (lf 1925259)) (node (lf 140203773485231) (lf 103364830920736) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14295474329) (lf 16912572540) (lf 14295474329) (lf 14295474329)) (node (lf 11363716799950966136882) (lf 1144046259633373248) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 8255135771) (lf 129751499767816) (lf 8255135771) (lf 8255135771)) (node (lf 2040055) (lf 129757942218856) (lf 2040055) (lf 2040055))) (node (node (lf 1286285) (lf 16107421726) (lf 1286285) (lf 1286285)) (node (lf 68723570860077) (lf 882803942651101196) (lf 68723570860077) (lf 68723570860077)) (node (lf 70925010214945) (lf 9395896332) (lf 70925010214945) (lf 70925010214945)) (lf 140203773386943)) (node (node (lf 15235080355) (lf 138553498501216) (lf 15235080355) (lf 15235080355)) (node (lf 96718788228421268288241696) (lf 1062937480976498720) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 132506789404841) (lf 7231916388498450808846) (lf 132506789404841) (lf 132506789404841)) (lf 3293455))) (node (node (node (lf 110511187370119) (lf 3260783) (lf 110511187370119) (lf 110511187370119)) (node (lf 91277957943850287122137102) (lf 900822191330246696) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1958095) (lf 1062977063395098728) (lf 1958095) (lf 1958095)) (node (lf 132507057856689) (lf 8560136014899087638560) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14429708439) (lf 837764098019508268) (lf 14429708439) (lf 14429708439)) (node (lf 2023609) (lf 1080990368634028116) (lf 2023609) (lf 2023609)) (node (lf 15101239501) (lf 1044909887320621064) (lf 15101239501) (lf 15101239501)) (node (lf 8523849851) (lf 8781650074967428808752) (lf 8523849851) (lf 8523849851))) (node (node (lf 88521357582479) (lf 102266124582956) (lf 88521357582479) (lf 88521357582479)) (node (lf 103916399599773) (lf 9529876494) (lf 103916399599773) (lf 103916399599773)) (node (lf 59930162520133) (lf 882782498147827724) (lf 59930162520133) (lf 59930162520133)) (lf 70926620958785)) (node (node (lf 2751782947) (lf 9150539907251877609496) (lf 2751782947) (lf 2751782947)) (node (lf 7121298999747529801888) (lf 1466448) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1925227) (lf 1152999578523009038) (lf 1925227) (lf 1925227)) (lf 3408175))) (node (node (node (lf 1206988890263601156) (lf 3391869) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 35737416622125) (lf 7084387488397454164012) (lf 35737416622125) (lf 35737416622125)) (node (lf 1744981) (lf 9445363544462503018504) (lf 1744981) (lf 1744981)) (node (lf 2007251) (lf 8707908125872637149216) (lf 2007251) (lf 2007251))) (node (node (lf 85232590957988797898440714) (lf 1144019867797536832) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 8120705081) (lf 806221308240166920) (lf 8120705081) (lf 8120705081)) (node (lf 69825498701911) (lf 6493893502061884063756) (lf 69825498701911) (lf 69825498701911)) (node (lf 68727732019261) (lf 9445732872617296904260) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 8191210140077751713934) (lf 138550545711156) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9298023808193998979228) (lf 1153019920428040206) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16443580645) (lf 9445777877827245113356) (lf 16443580645) (lf 16443580645)) (lf 141304224686273)) (node (node (lf 57727112241161) (lf 8264916049926136627228) (lf 57727112241161) (lf 57727112241161)) (node (lf 1026937276964864197) (lf 15973376110) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 68726792429613) (lf 8781370839695903424538) (lf 68726792429613) (lf 68726792429613)) (lf 3522871)))) (node (node (node (node (lf 1204363) (lf 3178833) (lf 1204363) (lf 1204363)) (node (lf 128105521160329) (lf 8412670146501176623132) (lf 128105521160329) (lf 128105521160329)) (node (lf 876623) (lf 1071960073394044988) (lf 876623) (lf 876623)) (node (lf 69826438291503) (lf 882790194729222170) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7600842271574514024582) (lf 12886040640) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1080969475564880040) (lf 9298023803242437673012) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 8120885273) (lf 720650712538939400) (lf 8120885273) (lf 8120885273)) (node (lf 16712114389) (lf 129755526299716) (lf 16712114389) (lf 16712114389))) (node (node (lf 12684861595) (lf 123155772080156) (lf 12684861595) (lf 12684861595)) (node (lf 855787295844221082) (lf 806222408020246540) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9371954918370892693662) (lf 6493974566855176880140) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70927023825007) (lf 9445804952201567518828) (lf 70927023825007) (lf 70927023825007))) (node (node (lf 123708011454623) (lf 1966280) (lf 123708011454623) (lf 123708011454623)) (node (lf 17114325151) (lf 792721498770374688) (lf 17114325151) (lf 17114325151)) (node (lf 66527500755045) (lf 8781370833098833657870) (lf 66527500755045) (lf 66527500755045)) (lf 3211529))) (node (node (node (lf 1122439) (lf 3359079) (lf 1122439) (lf 1122439)) (node (lf 15906218125) (lf 1117024659453181980) (lf 15906218125) (lf 15906218125)) (node (lf 13758931085) (lf 129754385449040) (lf 13758931085) (lf 13758931085)) (node (lf 9372026984762366017710) (lf 127554087092256) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 116558702772370) (lf 837755301926486044) (lf 116558702772370) (lf 116558702772370)) (node (lf 1515701) (lf 1144037464077221984) (lf 1515701) (lf 1515701)) (node (lf 2056411) (lf 792708306576998408) (lf 2056411) (lf 2056411)) (node (lf 8121131113) (lf 140753461313646) (lf 8121131113) (lf 8121131113))) (node (node (lf 18144022454295) (lf 94569274638376) (lf 18144022454295) (lf 18144022454295)) (node (lf 35738221912093) (lf 999897532962947084) (lf 35738221912093) (lf 35738221912093)) (node (lf 17248821409) (lf 130851279847436) (lf 17248821409) (lf 17248821409)) (lf 9445881518900173848766)) (node (node (lf 12148121763) (lf 139653278580836) (lf 12148121763) (lf 12148121763)) (node (lf 141300197744817) (lf 1153019921635999776) (lf 141300197744817) (lf 141300197744817)) (node (lf 132506789388457) (lf 8781442890692871716878) (lf 132506789388457) (lf 132506789388457)) (lf 3391773))) (node (node (node (lf 109962438189190) (lf 3482023) (lf 109962438189190) (lf 109962438189190)) (node (lf 105015240155279) (lf 1035937876733116456) (lf 105015240155279) (lf 105015240155279)) (node (lf 16040714383) (lf 5239505895649074839560) (lf 16040714383) (lf 16040714383)) (node (lf 1085498367919587504) (lf 8191237162221244547104) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 2214797321) (lf 1144008872681259052) (lf 2214797321) (lf 2214797321)) (node (lf 1564839) (lf 1117024664016584800) (lf 1564839) (lf 1564839)) (node (lf 16980385949) (lf 8707863076682223829000) (lf 16980385949) (lf 16980385949)) (node (lf 17114833147) (lf 8707746011679214305340) (lf 17114833147) (lf 17114833147))) (node (node (lf 122608365609119) (lf 123156845821996) (lf 122608365609119) (lf 122608365609119)) (node (lf 139101174472885) (lf 1112485874513608718) (lf 139101174472885) (lf 139101174472885)) (node (lf 13134604257418583777378) (lf 8781532961585907662860) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 141304359002361)) (node (node (lf 11342766243) (lf 7895918118056491204636) (lf 11342766243) (lf 11342766243)) (node (lf 9445602264933327044768) (lf 14899634270) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 7449960547) (lf 9445732842930482954254) (lf 7449960547) (lf 7449960547)) (lf 3211569))) (node (node (node (lf 112160656171146) (lf 3383707) (lf 112160656171146) (lf 112160656171146)) (node (lf 1369121227842879528) (lf 1035937877001551916) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1745107) (lf 6493893499862860808200) (lf 1745107) (lf 1745107)) (node (lf 2056403) (lf 11811815472) (lf 2056403) (lf 2056403))) (node (node (lf 102815008776339) (lf 1144037459983581280) (lf 102815008776339) (lf 102815008776339)) (node (lf 12416622761) (lf 1112467182413004808) (lf 12416622761) (lf 12416622761)) (node (lf 105785658228184424664186958) (lf 8559928838321111941132) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 14020102025499227619388) (lf 9445804930211334963268) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 53328528793629) (lf 125356808634426) (lf 53328528793629) (lf 53328528793629)) (node (lf 4362592287) (lf 12013748250) (lf 4362592287) (lf 4362592287)) (node (lf 15906676933) (lf 84671925010446) (lf 15906676933) (lf 15906676933)) (lf 141303956119745)) (node (node (lf 10920940896786848227366) (lf 9297933718055750565916) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 125358554316997) (lf 17181892736) (lf 125358554316997) (lf 125358554316997)) (node (lf 1639378441399468076) (lf 10335420442) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3277117))))) (node (node (node (node (node (lf 155653) (lf 3522881) (lf 155653) (lf 155653)) (node (lf 97318121824393) (lf 7822257242551085383708) (lf 97318121824393) (lf 97318121824393)) (node (lf 126458200178888) (lf 999895880608145456) (lf 126458200178888) (lf 126458200178888)) (node (lf 132507057823949) (lf 140747824168986) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 9961448981879698046982) (lf 3277185) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 132503030849709) (lf 1080987067414741036) (lf 132503030849709) (lf 132503030849709)) (node (lf 1761367) (lf 8781289765007005958152) (lf 1761367) (lf 1761367)) (node (lf 9224480056518695862450) (lf 140749300564016) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 8043618172539877081226) (lf 1144050654123114616) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16711688377) (lf 16577003528) (lf 16711688377) (lf 16711688377)) (node (lf 140202833862871) (lf 84671790792716) (lf 140202833862871) (lf 140202833862871)) (node (lf 16980598973) (lf 1062977062656868432) (lf 16980598973) (lf 16980598973))) (node (node (lf 53330676293661) (lf 13423345728) (lf 53330676293661) (lf 53330676293661)) (node (lf 8523341871) (lf 846761396367941658) (lf 8523341871) (lf 8523341871)) (node (lf 108203214782563847118798886) (lf 8707556835206096961550) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 9482770506746634698944))) (node (node (node (lf 4630585349) (lf 3342673) (lf 4630585349) (lf 4630585349)) (node (lf 59926672416781) (lf 9371909845535072895004) (lf 59926672416781) (lf 59926672416781)) (node (lf 1925325) (lf 1112511166905303108) (lf 1925325) (lf 1925325)) (node (lf 140203907735787) (lf 1044919782925271066) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10403111059) (lf 14362001475) (lf 10403111059) (lf 10403111059)) (node (lf 417827) (lf 131954818629690) (lf 417827) (lf 417827)) (node (lf 1549291054145634328) (lf 9445453616455050592264) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 16443547861) (lf 15838576720) (lf 16443547861) (lf 16443547861))) (node (node (lf 10805813389) (lf 139648446742556) (lf 10805813389) (lf 10805813389)) (node (lf 1548349) (lf 12013633548) (lf 1548349) (lf 1548349)) (node (lf 6510338081) (lf 8560009903114404757516) (lf 6510338081) (lf 6510338081)) (lf 115457138711701987074490430)) (node (node (lf 1008894837821505688) (lf 123159664394326) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 35738221944865) (lf 98417028759584) (lf 35738221944865) (lf 35738221944865)) (node (lf 1621353597059760168) (lf 9530114062) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3244301))) (node (node (node (lf 1368199) (lf 3195245) (lf 1368199) (lf 1368199)) (node (lf 34637904994319) (lf 9371720695450234617886) (lf 34637904994319) (lf 34637904994319)) (node (lf 6376005711) (lf 140749501890640) (lf 6376005711) (lf 6376005711)) (node (lf 132507192107241) (lf 792721500716531744) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10268893331) (lf 1116978478823964700) (lf 10268893331) (lf 10268893331)) (node (lf 516147) (lf 1117019164847833190) (lf 516147) (lf 516147)) (node (lf 14698569883) (lf 8707709954294892953608) (lf 14698569883) (lf 14698569883)) (node (lf 136905641238713) (lf 8707746005082144538672) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 52229017165839) (lf 123156577386536) (lf 52229017165839) (lf 52229017165839)) (node (lf 95509714830349899919687724) (lf 1112518859728715788) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 15504023779) (lf 8560081960708442816524) (lf 15504023779) (lf 15504023779)) (lf 70927023841345)) (node (node (lf 15369412777) (lf 138555109113976) (lf 15369412777) (lf 15369412777)) (node (lf 106115557105825) (lf 12617932860) (lf 106115557105825) (lf 106115557105825)) (node (lf 132506789159081) (lf 882783597659455502) (lf 132506789159081) (lf 132506789159081)) (lf 3277089))) (node (node (node (lf 221195) (lf 3539315) (lf 221195) (lf 221195)) (node (lf 855780697969049742) (lf 1080989266169593896) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 184724396580942) (lf 6936606350433440595976) (lf 184724396580942) (lf 184724396580942)) (node (lf 958515) (lf 1044923081460154400) (lf 958515) (lf 958515))) (node (node (lf 12416458905) (lf 109963646165050) (lf 12416458905) (lf 12416458905)) (node (lf 2023575) (lf 1117024664419237990) (lf 2023575) (lf 2023575)) (node (lf 1008926177527169180) (lf 9445777875628221857800) (lf 1008926177527169180) (lf 1008926177527169180)) (node (lf 17114816731) (lf 1044942872669454404) (lf 17114816731) (lf 17114816731))) (node (node (lf 122606218043535) (lf 13423198254) (lf 122606218043535) (lf 122606218043535)) (node (lf 139100905971885) (lf 882783600276701198) (lf 139100905971885) (lf 139100905971885)) (node (lf 130307497681093) (lf 1152998479011381260) (lf 130307497681093) (lf 130307497681093)) (lf 141304358969537)) (node (node (lf 15503515811) (lf 8412471988117571960860) (lf 15503515811) (lf 15503515811)) (node (lf 1613893) (lf 15570231400) (lf 1613893) (lf 1613893)) (node (lf 16040943843) (lf 9445804900524521013262) (lf 16040943843) (lf 16040943843)) (lf 3391797)))) (node (node (node (node (lf 548871) (lf 3227973) (lf 548871) (lf 548871)) (node (lf 15637815465) (lf 9150422815860589019164) (lf 15637815465) (lf 15637815465)) (node (lf 126458200178822) (lf 882808885621522483) (lf 126458200178822) (lf 126458200178822)) (node (lf 9298240007368016167116) (lf 8560081968405024210970) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 81605370723245044522893318) (lf 10604339230) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 106114751766697) (lf 1117002670428586030) (lf 106114751766697) (lf 106114751766697)) (node (lf 14967038103) (lf 7231817306008113594376) (lf 14967038103) (lf 14967038103)) (node (lf 8389566565) (lf 127555966140476) (lf 8389566565) (lf 8389566565))) (node (node (lf 33537051025421) (lf 16107372568) (lf 33537051025421) (lf 33537051025421)) (node (lf 9150449853405299277976) (lf 98415418146824) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 140202699612375) (lf 693631313797922828) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304224653501) (lf 1153052355081388112) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10625756967207516225564) (lf 138551351017536) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12953575583) (lf 999883785980239898) (lf 12953575583) (lf 12953575583)) (node (lf 16040927463) (lf 6493974567954688507918) (lf 16040927463) (lf 16040927463)) (lf 3227907))) (node (node (node (lf 1543577607) (lf 3162463) (lf 1543577607) (lf 1543577607)) (node (lf 11879686285) (lf 9371954881531346681884) (lf 11879686285) (lf 11879686285)) (node (lf 1695883) (lf 1112518863486812228) (lf 1695883) (lf 1695883)) (node (lf 140203907735759) (lf 8781713113267584204826) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 12147990675) (lf 1966219) (lf 12147990675) (lf 12147990675)) (node (lf 1466531) (lf 9371954901322555981888) (lf 1466531) (lf 1466531)) (node (lf 8255168603) (lf 9127460872) (lf 8255168603) (lf 8255168603)) (node (lf 991351) (lf 129757271130206) (lf 991351) (lf 991351))) (node (node (lf 10805813389) (lf 105563719991326) (lf 10805813389) (lf 10805813389)) (node (lf 33539064504365) (lf 846775145632071692) (lf 33539064504365) (lf 33539064504365)) (node (lf 8657838161) (lf 96766418878476) (lf 8657838161) (lf 8657838161)) (lf 141304358887615)) (node (node (lf 1008911880453062808) (lf 125359358771296) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 70922862534689) (lf 1044923081459916832) (lf 70922862534689) (lf 70922862534689)) (node (lf 128108608659657) (lf 130851414065166) (lf 128108608659657) (lf 128108608659657)) (lf 3162383))) (node (node (node (lf 1188972293469052934) (lf 3342701) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 61027123585039) (lf 9371954882630858309662) (lf 61027123585039) (lf 61027123585039)) (node (lf 6375989263) (lf 1112519964743286878) (lf 6375989263) (lf 6375989263)) (node (lf 132507192074417) (lf 8781442900588476366880) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10671546515) (lf 1116979578335592478) (lf 10671546515) (lf 10671546515)) (node (lf 1564857) (lf 8265105231896812109908) (lf 1564857) (lf 1564857)) (node (lf 16980336853) (lf 8781532959386884407304) (lf 16980336853) (lf 16980336853)) (node (lf 1153058410315284664) (lf 1062946276331094064) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 88521357615247) (lf 138549740404776) (lf 88521357615247) (lf 88521357615247)) (node (lf 139101174472891) (lf 806229005224329230) (lf 139101174472891) (lf 139101174472891)) (node (lf 15504007331) (lf 8191201122429109239820) (lf 15504007331) (lf 15504007331)) (lf 70926889590881)) (node (node (lf 125356406538402) (lf 1008916277895102488) (lf 125356406538402) (lf 125356406538402)) (node (lf 141300197695665) (lf 13154312260) (lf 141300197695665) (lf 141300197695665)) (node (lf 9150634525732254580904) (lf 9445615749340171108366) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3457321))) (node (node (node (lf 1155085) (lf 3187075) (lf 1155085) (lf 1155085)) (node (lf 1071961176664227982) (lf 6862999537914772619308) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14698602707) (lf 8559919828922833928200) (lf 14698602707) (lf 14698602707)) (node (lf 2023669) (lf 8560289137286418513952) (lf 2023669) (lf 2023669))) (node (node (lf 32437673631771) (lf 131954281373760) (lf 32437673631771) (lf 32437673631771)) (node (lf 3825639465) (lf 135800021213210) (lf 3825639465) (lf 3825639465)) (node (lf 1135030265628426396) (lf 5682236762817187397644) (lf 1135030265628426396) (lf 1135030265628426396)) (node (lf 9372081034554964132026) (lf 8560289157077627813956) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 8191210140627843104918) (lf 105565196386356) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9298023808194401697948) (lf 1062947927880466446) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 130307766132933) (lf 9445732841830971326476) (lf 130307766132933) (lf 130307766132933)) (lf 141304224751841)) (node (node (lf 8486285992611741450374) (lf 6862963500321660567580) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11953940565910645915652) (lf 15838666860) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 68726792478821) (lf 720660608143589402) (lf 68726792478821) (lf 68726792478821)) (lf 3408183)))) (node (node (node (node (lf 1138823) (lf 3195211) (lf 1138823) (lf 1138823)) (node (lf 101716705222793) (lf 131954818383900) (lf 101716705222793) (lf 101716705222793)) (node (lf 128106595131529) (lf 1062952878165819452) (lf 128106595131529) (lf 128106595131529)) (node (lf 9298226494919463764140) (lf 8560136011600552755226) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 927828394254614662) (lf 11678081070) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 8855301943827497320616) (lf 1080966177230372916) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 5839167513) (lf 87970057289736) (lf 5839167513) (lf 5839167513)) (node (lf 7852564533) (lf 13153992772) (lf 7852564533) (lf 7852564533))) (node (node (lf 103914654638235) (lf 13423050780) (lf 103914654638235) (lf 103914654638235)) (node (lf 105016045559963) (lf 1062947927477813256) (lf 105016045559963) (lf 105016045559963)) (node (lf 8265145767599913156766) (lf 8781343810401557757964) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 16980484285) (lf 9445795937305731367006) (lf 16980484285) (lf 16980484285))) (node (node (lf 106113677910173) (lf 15034024032) (lf 106113677910173) (lf 106113677910173)) (node (lf 17114325179) (lf 12013797408) (lf 17114325179) (lf 17114325179)) (node (lf 16040911015) (lf 8191075022739054264334) (lf 16040911015) (lf 16040911015)) (lf 3547567))) (node (node (node (lf 9597689991) (lf 3195235) (lf 9597689991) (lf 9597689991)) (node (lf 130304007577741) (lf 9298185919634883772444) (lf 130304007577741) (lf 130304007577741)) (node (lf 1053962173398220938) (lf 135804584968272) (lf 1053962173398220938) (lf 1053962173398220938)) (node (lf 140203773452463) (lf 107762877497376) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14295670937) (lf 17046790270) (lf 14295670937) (lf 14295670937)) (node (lf 1387172460663054386) (lf 1117009269243183188) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 12765696389844703002650) (lf 130851011411976) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2089207) (lf 130857453863016) (lf 2089207) (lf 2089207))) (node (node (lf 1548445) (lf 136350046027806) (lf 1548445) (lf 1548445)) (node (lf 68723570860061) (lf 882782500765073420) (lf 68723570860061) (lf 68723570860061)) (node (lf 17248821471) (lf 122055186694156) (lf 17248821471) (lf 17248821471)) (lf 9445881521099734106334)) (node (node (lf 11611218083) (lf 139653010145376) (lf 11611218083) (lf 11611218083)) (node (lf 106115691421873) (lf 1071955128343183392) (lf 106115691421873) (lf 106115691421873)) (node (lf 136904835915977) (lf 8191147080333092323342) (lf 136904835915977) (lf 136904835915977)) (lf 3326223))) (node (node (node (lf 110512261243017) (lf 3285391) (lf 110512261243017) (lf 110512261243017)) (node (lf 11142328850567594819598) (lf 1080969474959999016) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1695887) (lf 1071984262649856104) (lf 1695887) (lf 1695887)) (node (lf 141303419347121) (lf 8707709967489032486944) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 14429642887) (lf 109962706640940) (lf 14429642887) (lf 14429642887)) (node (lf 1564851) (lf 9150593984532266614870) (lf 1564851) (lf 1564851)) (node (lf 16980386005) (lf 1062924286098538504) (lf 16980386005) (lf 16980386005)) (node (lf 8389615675) (lf 8781695110963702595632) (lf 8389615675) (lf 8389615675))) (node (node (lf 122606352326807) (lf 105564659515436) (lf 122606352326807) (lf 122606352326807)) (node (lf 139100906021037) (lf 12013649934) (lf 139100906021037) (lf 139100906021037)) (node (lf 64328745951333) (lf 8191237151226128269324) (lf 64328745951333) (lf 64328745951333)) (lf 14167680482238421467232)) (node (node (lf 3154452519) (lf 8265105198911463276568) (lf 3154452519) (lf 3154452519)) (node (lf 9445602264933595545776) (lf 974928) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7449976939) (lf 8560289127390813863950) (lf 7449976939) (lf 7449976939)) (lf 3440943))) (node (node (node (lf 1206988891270258698) (lf 3416479) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 35737416622121) (lf 9297996777246626889772) (lf 35737416622121) (lf 35737416622121)) (node (lf 5704933445) (lf 5682236760618164142088) (lf 5704933445) (lf 5704933445)) (node (lf 2007219) (lf 9445804910420125663264) (lf 2007219) (lf 2007219))) (node (node (lf 85232590957989897410068490) (lf 16107765899) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 3825541145) (lf 630578722608611336) (lf 3825541145) (lf 3825541145)) (node (lf 53332690001951) (lf 6936615359831718608908) (lf 53332690001951) (lf 53332690001951)) (node (lf 70926889492541) (lf 8781695121958818873412) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1318945) (lf 105565599039546) (lf 1318945) (lf 1318945)) (node (lf 1564735) (lf 1153057303823384590) (lf 1564735) (lf 1564735)) (node (lf 15638241477) (lf 8781713105571002810380) (lf 15638241477) (lf 15638241477)) (lf 141304224555201)) (node (node (lf 31339370061833) (lf 8412490002516081475612) (lf 31339370061833) (lf 31339370061833)) (node (lf 116561924391109) (lf 15972884590) (lf 116561924391109) (lf 116561924391109)) (node (lf 1639378441399517284) (lf 96767358402586) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3359035)))) (node (node (node (node (lf 1335435) (lf 3211601) (lf 1335435) (lf 1335435)) (node (lf 8560118009301034123400) (lf 9150539909450900865052) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 876635) (lf 1112519962461585468) (lf 876635) (lf 876635)) (node (lf 13503584176538450182222) (lf 8191237158922709663770) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1204243) (lf 1638539) (lf 1204243) (lf 1204243)) (node (lf 1080969475564863656) (lf 1135039059573309492) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 8120967253) (lf 8191075019440519381000) (lf 8120967253) (lf 8120967253)) (node (lf 16712114357) (lf 130855037943876) (lf 16712114357) (lf 16712114357))) (node (node (lf 1286299) (lf 125354795368476) (lf 1286299) (lf 1286299)) (node (lf 1126004373065261234) (lf 639588120886624268) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9371950412022486253726) (lf 6936696424625011425292) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 70927023726687)) (node (node (lf 106113677893785) (lf 16644636792) (lf 106113677893785) (lf 106113677893785)) (node (lf 1581121) (lf 792721503333777440) (lf 1581121) (lf 1581121)) (node (lf 57731273498665) (lf 9445453619753585475598) (lf 57731273498665) (lf 57731273498665)) (lf 3227913))) (node (node (node (lf 10134610055) (lf 3408231) (lf 10134610055) (lf 10134610055)) (node (lf 130304812884109) (lf 1135039057962696732) (lf 130304812884109) (lf 130304812884109)) (node (lf 1941709) (lf 135805524607056) (lf 1941709) (lf 1941709)) (node (lf 8855513644349823500462) (lf 129753110380576) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 116560313385106) (lf 109961632899100) (lf 116560313385106) (lf 116560313385106)) (node (lf 16443187381) (lf 1035953272043389028) (lf 16443187381) (lf 16443187381)) (node (lf 1794203) (lf 8707655911099364409352) (lf 1794203) (lf 1794203)) (node (lf 8658034793) (lf 7231970450385677025328) (lf 8658034793) (lf 8658034793))) (node (node (lf 18144022454287) (lf 98967321215016) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723839311917) (lf 1112511163147206668) (lf 68723839311917) (lf 68723839311917)) (node (lf 140752589668512) (lf 140746884644876) (lf 140752589668512) (lf 140752589668512)) (lf 9408965512754617893054)) (node (node (lf 15369347235) (lf 16108011622) (lf 15369347235) (lf 15369347235)) (node (lf 141300197744801) (lf 1153057305031344160) (lf 141300197744801) (lf 141300197744801)) (node (lf 136904835899593) (lf 7231970431693979353102) (lf 136904835899593) (lf 136904835899593)) (lf 3359007))) (node (node (node (lf 900812294652502150) (lf 3359091) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 131404458762415) (lf 131954818482216) (lf 131404458762415) (lf 131404458762415)) (node (lf 184724396580942) (lf 5682227753418909384712) (lf 184724396580942) (lf 184724396580942)) (node (lf 1153054011731837104) (lf 8707745996286051516448) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10805780631) (lf 131953073414190) (lf 10805780631) (lf 10805780631)) (node (lf 1564823) (lf 1135039062526099552) (lf 1564823) (lf 1564823)) (node (lf 16980287693) (lf 8781650052977196253192) (lf 16980287693) (lf 16980287693)) (node (lf 16980599019) (lf 8781532987974186729532) (lf 16980599019) (lf 16980599019))) (node (node (lf 87421577519247) (lf 125355869110316) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115557073053) (lf 846775145766289422) (lf 106115557073053) (lf 106115557073053)) (node (lf 13134604255219359170628) (lf 999876089399083020) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 141304359002353)) (node (node (lf 11745435815) (lf 8264852999531353325596) (lf 11745435815) (lf 11745435815)) (node (lf 9445602263833815416992) (lf 14899142750) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 8255299691) (lf 8707908115977032499214) (lf 8255299691) (lf 8255299691)) (lf 3244337))) (node (node (node (lf 112161729912970) (lf 3408255) (lf 112161729912970) (lf 112161729912970)) (node (lf 1369129474381430828) (lf 131954818514988) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14295916741) (lf 6936615357632695353352) (lf 14295916741) (lf 14295916741)) (node (lf 2056371) (lf 122057602613296) (lf 2056371) (lf 2056371))) (node (node (lf 6862900449933387776138) (lf 136355549110392) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12416622745) (lf 806229004821676040) (lf 12416622745) (lf 12416622745)) (node (lf 105784551419033653416149022) (lf 8707502790911056789516) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 14020102025499227553852) (lf 1044957166320730192) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 35736342749209) (lf 16107651130) (lf 35736342749209) (lf 35736342749209)) (node (lf 8523358271) (lf 16577151002) (lf 8523358271) (lf 8523358271)) (node (lf 16443547845) (lf 6493947546356924235790) (lf 16443547845) (lf 16443547845)) (lf 141303419248833)) (node (node (lf 10920940896786378440712) (lf 9371720694350722990108) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 15503843529) (lf 846773490995847216) (lf 15503843529) (lf 15503843529)) (node (lf 139104396091627) (lf 122056126218266) (lf 139104396091627) (lf 139104396091627)) (lf 3309885))))) (node (node (node (node (node (lf 548869) (lf 3547567) (lf 548869) (lf 548869)) (node (lf 128104984289447) (lf 8264979100320919928860) (lf 128104984289447) (lf 128104984289447)) (node (lf 117661570236550) (lf 1112511165563125808) (lf 117661570236550) (lf 117661570236550)) (node (lf 132507057823917) (lf 6936768489915630878746) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9961593097067773902854) (lf 3309953) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 106114751783081) (lf 9371954890327439704108) (lf 106114751783081) (lf 106114751783081)) (node (lf 6376054807) (lf 9445372551661757775880) (lf 6376054807) (lf 6376054807)) (node (lf 2007157) (lf 107764756545596) (lf 2007157) (lf 2007157))) (node (node (lf 1286173) (lf 1144052853146370172) (lf 1286173) (lf 1286173)) (node (lf 12416524441) (lf 846775145363636232) (lf 12416524441) (lf 12416524441)) (node (lf 123710025162911) (lf 6493947545257412608012) (lf 123710025162911) (lf 123710025162911)) (node (lf 141304224719085) (lf 1071984262045827152) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 53330676293657) (lf 123158187999296) (lf 53330676293657) (lf 53330676293657)) (node (lf 8523341855) (lf 882803943590625306) (lf 8523341855) (lf 8523341855)) (node (lf 13208400238713586335782) (lf 8781343811501069385742) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 9482770504547611443392))) (node (node (node (lf 4630618117) (lf 3211609) (lf 4630618117) (lf 4630618117)) (node (lf 59927477723149) (lf 1080987066340999196) (lf 59927477723149) (lf 59927477723149)) (node (lf 1679499) (lf 1044942877702815812) (lf 1679499) (lf 1679499)) (node (lf 132507192090799) (lf 1062934181703188506) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14161240211) (lf 15033524320) (lf 14161240211) (lf 14161240211)) (node (lf 417811) (lf 1135039059975962682) (lf 417811) (lf 417811)) (node (lf 1549304248956272664) (lf 96766150443016) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 16443547829) (lf 15972810832) (lf 16443547829) (lf 16443547829))) (node (node (lf 12684894365) (lf 92369580261406) (lf 12684894365) (lf 12684894365)) (node (lf 35738222026805) (lf 9396215820) (lf 35738222026805) (lf 35738222026805)) (node (lf 70925010329681) (lf 8707583855704349605900) (lf 70925010329681) (lf 70925010329681)) (lf 141304358985967)) (node (node (lf 8265006124671624773784) (lf 16107880534) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 70922862567473) (lf 87968916832288) (lf 70922862567473) (lf 70922862567473)) (node (lf 1621361843598311464) (lf 122055320911886) (lf 1621361843598311464) (lf 1621361843598311464)) (lf 3260685))) (node (node (node (lf 1122313) (lf 3244397) (lf 1122313) (lf 1122313)) (node (lf 61027123601455) (lf 131954818400286) (lf 61027123601455) (lf 61027123601455)) (node (lf 7449747535) (lf 140746079264848) (lf 7449747535) (lf 7449747535)) (node (lf 141303419363565) (lf 8191147090228696973344) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10671562903) (lf 1134992877333479452) (lf 10671562903) (lf 10671562903)) (node (lf 417815) (lf 136355549610104) (lf 417815) (lf 417815)) (node (lf 16846119067) (lf 8781496930589865377800) (lf 16846119067) (lf 16846119067)) (node (lf 141303956185273) (lf 8781532981377116962864) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 52228882915343) (lf 126455112319016) (lf 52228882915343) (lf 52228882915343)) (node (lf 95509714816837451367415836) (lf 1071955127001006092) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 15772459235) (lf 8707655913298387664908) (lf 15772459235) (lf 15772459235)) (lf 70927023808609)) (node (node (lf 15369412781) (lf 139654620758136) (lf 15369412781) (lf 15369412781)) (node (lf 141300197728433) (lf 16577429564) (lf 141300197728433) (lf 141300197728433)) (node (lf 136904835670185) (lf 8191237152325639897102) (lf 136904835670185) (lf 136904835670185)) (lf 3326241))) (node (node (node (lf 1155211) (lf 3252619) (lf 1155211) (lf 1155211)) (node (lf 1071961176731410598) (lf 1080990365681238056) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 22549364817) (lf 7231754255613330292744) (lf 22549364817) (lf 22549364817)) (node (lf 974947) (lf 1062937480238071840) (lf 974947) (lf 974947))) (node (node (lf 12416393353) (lf 1135009370007896122) (lf 12416393353) (lf 12416393353)) (node (lf 9076653869361316282518) (lf 1135043461646352504) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1135030266031145116) (lf 8781713103371979554824) (lf 1135030266031145116) (lf 1135030266031145116)) (node (lf 17114816699) (lf 1062957271447371844) (lf 17114816699) (lf 17114816699))) (node (node (lf 122608365592719) (lf 123156980039726) (lf 122608365592719) (lf 122608365592719)) (node (lf 139100905971869) (lf 1112496869630050318) (lf 139100905971869) (lf 139100905971869)) (node (lf 15906676963) (lf 8560289126291302236172) (lf 15906676963) (lf 15906676963)) (lf 141304358904033)) (node (node (lf 11745419399) (lf 8486258964412544385052) (lf 11745419399) (lf 11745419399)) (node (lf 1459221260487139394) (lf 16577790056) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16846282987) (lf 87971265249306) (lf 16846282987) (lf 16846282987)) (lf 3473717)))) (node (node (node (node (lf 548883) (lf 3293509) (lf 548883) (lf 548883)) (node (lf 12416524425) (lf 1080969474154692636) (lf 12416524425) (lf 12416524425)) (node (lf 15638012101) (lf 882808889044140092) (lf 15638012101) (lf 15638012101)) (node (lf 9298240007368016167084) (lf 8707655920994969059354) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 96217938911367) (lf 10603749406) (lf 96217938911367) (lf 96217938911367)) (node (lf 132504104607917) (lf 1080987067548958766) (lf 132504104607917) (lf 132504104607917)) (node (lf 1108007568553951382) (lf 693629114774667272) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389566549) (lf 129754989428796) (lf 8389566549) (lf 8389566549))) (node (node (lf 33537319477261) (lf 136349643374616) (lf 33537319477261) (lf 33537319477261)) (node (lf 67624059232283) (lf 74774777298952) (lf 67624059232283) (lf 67624059232283)) (node (lf 122610245099679) (lf 8191048000041778364428) (lf 122610245099679) (lf 122610245099679)) (node (lf 17249050813) (lf 8707908159957497610334) (lf 17249050813) (lf 17249050813))) (node (node (lf 10625756967207516225560) (lf 139650862661696) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 17114341567) (lf 1112516661644951578) (lf 17114341567) (lf 17114341567)) (node (lf 131407277777063) (lf 6936696425724523053070) (lf 131407277777063) (lf 131407277777063)) (lf 3252619))) (node (node (node (lf 2617319431) (lf 3277151) (lf 2617319431) (lf 2617319431)) (node (lf 15906250925) (lf 8486529180390187106332) (lf 15906250925) (lf 15906250925)) (node (lf 1925339) (lf 1071964475467087940) (lf 1925339) (lf 1925339)) (node (lf 140203907735727) (lf 9445795899922336022554) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14295670931) (lf 1966147) (lf 14295670931) (lf 14295670931)) (node (lf 1466515) (lf 1117024661869101120) (lf 1466515) (lf 1466515)) (node (lf 6376087579) (lf 122054918258696) (lf 6376087579) (lf 6376087579)) (node (lf 1040503) (lf 130856782774366) (lf 1040503) (lf 1040503))) (node (node (lf 12684894365) (lf 117658348077086) (lf 12684894365) (lf 12684894365)) (node (lf 68723570860085) (lf 1112492471449255948) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510223393) (lf 103363488743436) (lf 6510223393) (lf 6510223393)) (lf 141304358756543)) (node (node (lf 1368227) (lf 16107962464) (lf 1368227) (lf 1368227)) (node (lf 70922862469153) (lf 1044923082466983968) (lf 70922862469153) (lf 70922862469153)) (node (lf 128108608659625) (lf 140747018862606) (lf 128108608659625) (lf 128108608659625)) (lf 3211535))) (node (node (node (lf 1188972293469052932) (lf 3162479) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 11142112670088899641358) (lf 900814494748737576) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 7449731087) (lf 1153057309192093790) (lf 7449731087) (lf 7449731087)) (node (lf 141303419363505) (lf 7231970441589584003104) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14429642899) (lf 1134993976845107230) (lf 14429642899) (lf 14429642899)) (node (lf 1515687) (lf 9150548947436481200212) (lf 1515687) (lf 1515687)) (node (lf 14698586269) (lf 9445615746041636225032) (lf 14698586269) (lf 14698586269)) (node (lf 1121531563521933496) (lf 1071953475720052784) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 105014166282395) (lf 95669054717996) (lf 105014166282395) (lf 105014166282395)) (node (lf 103916399665325) (lf 806232303759261710) (lf 103916399665325) (lf 103916399665325)) (node (lf 1053968771944571042) (lf 8560136003903971360780) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 70926889590849)) (node (node (lf 125356406571170) (lf 7896161310237346398232) (lf 125356406571170) (lf 125356406571170)) (node (lf 141300197695649) (lf 16577495108) (lf 141300197695649) (lf 141300197695649)) (node (lf 9150666052579047833768) (lf 1044913185855504398) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3440941))) (node (node (node (lf 24740957888517) (lf 3219847) (lf 24740957888517) (lf 24740957888517)) (node (lf 1450033) (lf 7084360466799689891884) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 8707493781512778776584) (lf 14430134419) (lf 14430134419)) (node (lf 2056437) (lf 8707863089876363362336) (lf 2056437) (lf 2056437))) (node (node (lf 85231410240267290920763402) (lf 1116998270033264704) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362543145) (lf 2023475) (lf 4362543145) (lf 4362543145)) (node (lf 1826911) (lf 5903597691702104670220) (lf 1826911) (lf 1826911)) (node (lf 2072701) (lf 8707863109667572662340) (lf 2072701) (lf 2072701))) (node (node (lf 8191210140627843104910) (lf 13423247412) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 9298023808194401632412) (lf 1112518859862933518) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15906709733) (lf 8707908114877520871436) (lf 15906709733) (lf 15906709733)) (lf 141304224751809)) (node (node (lf 1384489) (lf 900814493943431196) (lf 1384489) (lf 1384489)) (node (lf 125907840344261) (lf 16577822828) (lf 125907840344261) (lf 125907840344261)) (node (lf 59930565189677) (lf 8560009910810986151962) (lf 59930565189677) (lf 59930565189677)) (lf 3424567)))) (node (node (node (node (lf 1204359) (lf 3293515) (lf 1204359) (lf 1204359)) (node (lf 128105521225897) (lf 1117002669220626460) (lf 128105521225897) (lf 128105521225897)) (node (lf 127556839309448) (lf 1112518862949941308) (lf 127556839309448) (lf 127556839309448)) (node (lf 9298240007367613317292) (lf 8707709964190497603610) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 927837190347636870) (lf 12080734260) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1080961229026328744) (lf 9297996781644673400884) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 8120967255) (lf 6493974564656153624584) (lf 8120967255) (lf 8120967255)) (node (lf 16980582645) (lf 122058944790596) (lf 16980582645) (lf 16980582645))) (node (node (lf 10805813403) (lf 116558702215196) (lf 10805813403) (lf 10805813403)) (node (lf 138001528627387) (lf 1112518859460280328) (lf 138001528627387) (lf 138001528627387)) (node (lf 9371954918371161194654) (lf 9445426597056309575692) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 9445872513900345131196) (lf 9445804944504986124382) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 106113677910169) (lf 15302459492) (lf 106113677910169) (lf 106113677910169)) (node (lf 12819226783) (lf 10738393120) (lf 12819226783) (lf 12819226783)) (node (lf 9076870068535266394278) (lf 8560009904213916385294) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3383707))) (node (node (node (lf 10134560903) (lf 3391845) (lf 10134560903) (lf 10134560903)) (node (lf 12684992653) (lf 1080990364875931676) (lf 12684992653) (lf 12684992653)) (node (lf 1679557) (lf 127555362160720) (lf 1679557) (lf 1679557)) (node (lf 140203773255855) (lf 10738073632) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 14295670941) (lf 756690508633669660) (lf 14295670941) (lf 14295670941)) (node (lf 12685090997) (lf 131956429357152) (lf 12685090997) (lf 12685090997)) (node (lf 1827035) (lf 140746616209416) (lf 1827035) (lf 1827035)) (node (lf 2023655) (lf 130857722298476) (lf 2023655) (lf 2023655))) (node (node (lf 12684861581) (lf 138549069316126) (lf 12684861581) (lf 12684861581)) (node (lf 35738221977645) (lf 98415686582284) (lf 35738221977645) (lf 35738221977645)) (node (lf 15101321377) (lf 127552744914956) (lf 15101321377) (lf 15101321377)) (lf 9445881521099734106302)) (node (node (lf 12148088995) (lf 16107995236) (lf 12148088995) (lf 12148088995)) (node (lf 106115691421857) (lf 1112519960582537248) (lf 106115691421857) (lf 106115691421857)) (node (lf 136905372803301) (lf 8560081961807954444302) (lf 136905372803301) (lf 136905372803301)) (lf 3162395))) (node (node (node (lf 92369178402950) (lf 3309935) (lf 92369178402950) (lf 92369178402950)) (node (lf 97318524477583) (lf 1008916278968844328) (lf 97318524477583) (lf 97318524477583)) (node (lf 16040845519) (lf 1153049056546455603) (lf 16040845519) (lf 16040845519)) (node (lf 141303419314353) (lf 8781496943784004911136) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 7895918115861830975622) (lf 131952939196460) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466535) (lf 1080989269927690336) (lf 1466535) (lf 1466535)) (node (lf 15101239453) (lf 1152996279988125704) (lf 15101239453) (lf 15101239453)) (node (lf 8523833435) (lf 8781713125362212110384) (lf 8523833435) (lf 8523833435))) (node (node (lf 105014166282383) (lf 13423181868) (lf 105014166282383) (lf 105014166282383)) (node (lf 139100906021021) (lf 16577052686) (lf 139100906021021) (lf 139100906021021)) (node (lf 59930430971973) (lf 8560172032700990390284) (lf 59930430971973) (lf 59930430971973)) (lf 14167680482238421270592)) (node (node (lf 2751782919) (lf 9150548914451132366872) (lf 2751782919) (lf 2751782919)) (node (lf 9445602264933595545760) (lf 2023504) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7315742819) (lf 8707863079980758712334) (lf 7315742819) (lf 7315742819)) (lf 3457327))) (node (node (node (lf 9887652997285959254020) (lf 3539325) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 35737416605737) (lf 1080969475228434476) (lf 35737416605737) (lf 35737416605737)) (node (lf 7852433477) (lf 5903597689503081414664) (lf 7852433477) (lf 7852433477)) (node (lf 2056439) (lf 103365904662576) (lf 2056439) (lf 2056439))) (node (node (lf 87421711769747) (lf 136352864755832) (lf 87421711769747) (lf 87421711769747)) (node (lf 8120639529) (lf 1112466082901360648) (lf 8120639529) (lf 8120639529)) (node (lf 69825498701855) (lf 639588118269378572) (lf 69825498701855) (lf 69825498701855)) (node (lf 14020102025499227619436) (lf 9445777908613570691140) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 18144022470681) (lf 13423296570) (lf 18144022470681) (lf 18144022470681)) (node (lf 4362592315) (lf 720660606197432346) (lf 4362592315) (lf 4362592315)) (node (lf 134706081079493) (lf 9445795892225754628108) (lf 134706081079493) (lf 134706081079493)) (lf 141303956250849)) (node (node (lf 57728186064937) (lf 1080958479038251036) (lf 57728186064937) (lf 57728186064937)) (node (lf 125358017413317) (lf 16577839214) (lf 125358017413317) (lf 125358017413317)) (node (lf 1639370194860933164) (lf 103364428267546) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3522875)))) (node (node (node (node (lf 1335443) (lf 3244369) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 9298113862040845713436) (lf 1417261) (lf 1417261)) (node (lf 12175328519692063621130) (lf 107757508788275) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 13503516619794991923246) (lf 8560172040397571784730) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1237139) (lf 14228217940) (lf 1237139) (lf 1237139)) (node (lf 1466419) (lf 1080969476167958586) (lf 1466419) (lf 1466419)) (node (lf 6510256153) (lf 8560009900915381501960) (lf 6510256153) (lf 6510256153)) (node (lf 16980549861) (lf 140750642741316) (lf 16980549861) (lf 16980549861))) (node (node (lf 103914386186381) (lf 16107405340) (lf 103914386186381) (lf 103914386186381)) (node (lf 9224227824150620029082) (lf 1112467182681440268) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843297) (lf 7231844329804901122060) (lf 1843297) (lf 1843297)) (lf 70927023595583)) (node (node (lf 123708011454621) (lf 16913072252) (lf 123708011454621) (lf 123708011454621)) (node (lf 35738356260897) (lf 846764694902824992) (lf 35738356260897) (lf 35738356260897)) (node (lf 66527500754985) (lf 96766553096206) (lf 66527500754985) (lf 66527500754985)) (lf 3326217))) (node (node (node (lf 11208351879) (lf 3457383) (lf 11208351879) (lf 11208351879)) (node (lf 1062952877965025420) (lf 9298275991627431346204) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1679501) (lf 130853897093200) (lf 1679501) (lf 1679501)) (node (lf 9372026984762365821102) (lf 130852622024736) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 116560313417874) (lf 954848892238331932) (lf 116560313417874) (lf 116560313417874)) (node (lf 16443187381) (lf 131956697792612) (lf 16443187381) (lf 16443187381)) (node (lf 14967070931) (lf 7231970428395444469768) (lf 14967070931) (lf 14967070931)) (node (lf 8121032761) (lf 8191201142220318539824) (lf 8121032761) (lf 8121032761))) (node (node (lf 34636831121435) (lf 102265856147496) (lf 34636831121435) (lf 34636831121435)) (node (lf 68723570810925) (lf 1044912086343639052) (lf 68723570810925) (lf 68723570810925)) (node (lf 6913040483) (lf 7231916387398939181068) (lf 6913040483) (lf 6913040483)) (lf 2105473)) (node (node (lf 15369412771) (lf 16644964472) (lf 15369412771) (lf 15369412771)) (node (lf 106115557171377) (lf 11811577904) (lf 106115557171377) (lf 106115557171377)) (node (lf 136904835899561) (lf 8560136005003482988558) (lf 136904835899561) (lf 136904835899561)) (lf 3178785))) (node (node (node (lf 109962438312073) (lf 3391859) (lf 109962438312073) (lf 109962438312073)) (node (lf 131403519221903) (lf 1117002670025932840) (lf 131403519221903) (lf 131403519221903)) (node (lf 184724396580942) (lf 5903588682303826657288) (lf 184724396580942) (lf 184724396580942)) (node (lf 1153054011731804336) (lf 8781532972581023940640) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 10268893321) (lf 837768496066019380) (lf 10268893321) (lf 10268893321)) (node (lf 2023615) (lf 1144046261780856928) (lf 2023615) (lf 2023615)) (node (lf 14295867549) (lf 9445732839631948070920) (lf 14295867549) (lf 14295867549)) (node (lf 16980599003) (lf 8707863105269526151228) (lf 16980599003) (lf 16980599003))) (node (node (lf 122606218076311) (lf 16107536428) (lf 122606218076311) (lf 122606218076311)) (node (lf 139101174472877) (lf 1112492471583473678) (lf 139101174472877) (lf 139101174472877)) (node (lf 130307766132963) (lf 1044912086343876620) (lf 130307766132963) (lf 130307766132963)) (lf 141304359002337)) (node (node (lf 11342766215) (lf 9371657643955939688476) (lf 11342766215) (lf 11342766215)) (node (lf 565315) (lf 16577708126) (lf 565315) (lf 565315)) (node (lf 16040960235) (lf 8781695092272004923406) (lf 16040960235) (lf 16040960235)) (lf 3309873))) (node (node (node (lf 918828892453707914) (lf 3473791) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1369129474381430824) (lf 1117002670294368300) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 16443416773) (lf 639585919246123016) (lf 16443416773) (lf 16443416773)) (node (lf 1859795) (lf 127555160834096) (lf 1859795) (lf 1859795))) (node (node (lf 8043492070650799079562) (lf 136355548954691) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16711622837) (lf 1112477078017802248) (lf 16711622837) (lf 16711622837)) (node (lf 105785658228184424664121374) (lf 8781289767206029213708) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 14020102025498824900668) (lf 1062971565098647632) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 53328528793625) (lf 136351925076026) (lf 53328528793625) (lf 53328528793625)) (node (lf 4228341807) (lf 792718200235491354) (lf 4228341807) (lf 4228341807)) (node (lf 9003074085041039229124) (lf 6936669404126758780942) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 9482770506747171700960)) (node (node (lf 11879653543) (lf 900815593455075356) (lf 11879653543) (lf 11879653543)) (node (lf 15503909065) (lf 882803945067020336) (lf 15503909065) (lf 15503909065)) (node (lf 139104127639781) (lf 127553684439066) (lf 139104127639781) (lf 139104127639781)) (lf 3350935))))))
set_option maxRecDepth 524288 in
private def p34350 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdd60be80b302ea006c7e18375111605ec45988a70a6a13541ec835b017d0dd67e1817d01660dd40ba818711660d843b083d886eb02cc26d88b2830f10c421685191f82144a0bec0b302fa22ca0c2c86f108905f6285817502fa3ecc46688d102ea01ac034843102d610b428980d302d20e4c1ba84ef114e226c45a8899030a061c35786d91116222439188811f263c82468c73f119e23aa466c0b3116623340be806b02ea01a40b585071f66142c4688e850eda22c47e5888891a31cfc7d188cf8d663cf2466c50b02fa05d40358069018e05a405988b305be05ac46685351d09233639f8fcd1f4505f628589d311363a140598431085a23347e1851d116a1d2435c817d11623f3445948cd91a2233c3a488cd0d663f340be49d38a1610c42168fc90a6a3f12285c0b302ea274c2858f9f11653f361858f3c9f9314647e24fc180d601a41c68fa581a605a24e9c9d3113521e61c7876907b502ce7e088a710f202cc7e6888881673f240598fa49f8b05d4035806902d63f127e6c06902ea01ac0bf888d071a05a4069849911453f267e086ef1f8f10c421384e89f4b3f043778431084e138a43ccfc102ea229c44d875113a63e940c38185111221e44454fc19f8e3f0444d4fc788623f240ba8fc707b60e3c16f8e850dde109c7e6810709d6120c36688b10e8222d27e6cfc902ea0f6409a888a9f8f3f24742830506063f1c7e188b111121d0445a85051f97126c4514fc79f8e22327e4cfc111361df44564fc79f8205d4035806902d6141c7e388a311360e343bd81691162031c24d88889f8f05d47e088cb11353ece035806905a20b340b448cb80d601a47d947e986ee0df446587e911a121e60358069018e05a41ba816b09de22d479086af0da61c8c400887b10f13f067e08fc70a6a3a140be87450e9e22b445a88b10d6a3d742e0889c9f8f3f047e2c88d1f8701ac0348fc31c1604f46da4fc380d601a40a081451af93f060ba806b00d2142c0b585351d0a1d1445a4fbf8d660c243654fbd895e051c0784fbb85ba0f6a7dcc19f07b13ede7d380729e4301ac03480c7016205a444b8393071a2264790889a901721bc4054fb59ede0faa7d9c38d07b60b440b44fb18f6e1e827d7c3df1f53009c7d480709f5b128c4444fab87be01cc7d4c3e91f4f1eac3ff8810900b2014403887693a705d4035801d002a10b40348fa502d614441cd816913a6229c0c388889f4b22340c088a682fb22340be88888feb21ec3fa4f9f89b6222c7cf888c9a0701ac03480671a46340c0a38cee84e709cc44a4fa3913622c43a488b4850f0e2c1434f9b8abe1a1246dc6b30612236a143c1dd050e09922dfc6b30b7e1b2a79cc6b311b523e61cc863c82df1a7c0b748eb91d623e247dc1fb05923ce43e448eb91d623ea3f4c3951f351e563ca87e885670a841594fa18d6a1b6c39a4f9f82f2226a480c9010e9e23b27cec8b30e9e226a3e6c85b0f99142e03580690a1605aa7cdc06b05561b9c1914f9980ce0a3c11f801d0c0e073247dc8f30ea623ea475c7470e9223aa42ec06b055621720b7c6030e2d05ae0b582dd02dd3e5e0c58f958f4621bc3e04f938f2a20127c8c5450afd21761c4831a907f216c41f48038d661a7417f86ca8f2f1e5c42e866a8fcb200c43a87e491d31b9c39c47eb8f2e1fac164483b90f620ea46dc6970d95232603588c911a2236c47480ed066237da482c67d05cd240e15586b50dce1a12477c903120a1d144774f8f844e39da188c2a3062109ae36d873684d309a416d826a9f1b06bc0f64f8b897a03fa7c4c14f0296040c155831d0cee0b9a7c3c2ab0dc20c827c2c6b9019611ac2474f8185560c6a4eac6b31f01153635989d487bb1adc0f2854d0b2d0f661ee82cd07b13e0e385878909c63e06184869b0d9d2b9e5578ae70e8a2ba27bfc1291efb1204272407b825a01ea7bdc6a50afd1dae3b5838f0e713de6183821c9eef04947bac06700f52106181819701d50f361e683bb05cd16967a58557101e16943c8c79110813dce033823b088201f27b8cf491e963dbe423880d90ce20327b6c301043a3dae16d83d49ed310fc099807a9ecf0c143684f65901621bc4134f638faa21ac3f74f5f8d663d7a7b0c067087601f27afc3090da123e648288f90e9623ba43fc301060e06aa312c6b90c4a10d4236850d0dca123c16e87388faf08b403e42538d5e0e14392825310fe216c3eb49d9819603aa4ebc3090d9d274e06380c50a2a10c401049d193a2274c4eb849113b13d7618586d093ab0c2c36749d1939e275424989d0939f125c24e89ce9eb701a404b4f5983d215142cb4f578d321b227aac0d30a220e6c247867b0e713d4e0398f5184f63d3e3d1886f0fb53d360348095012e016c02c80d3072e0c1c0f04f4b87be155c01283ea8f1f01cc3d2878f101a0faa7a4c5570bed3d1e2ef84349e8b038c05c4f43897e1a127a0c7110d093cfe124808880e701840394f3d8d2e1b32044c06301113cee43a885e9e7321ec3f54f37871609b279ac20b00b53cce3d08f3190da1eb2797c0e105cd1ede43687b69e5b212c41887a89e571a3c37d41e18d6e07841734f29872a1b9c18f4f2788b6026a792c1b900412b96572859d14d12b660f0859695af2b5c2cd8ad89e47032c2474207842e081c1734f2185d60c9c1d84f1f8a7e161278ec1b50041) (ReplayFast.packedGroup 6 0xc8239ec6b50e791cde35a873681ff01ac07f407f80ce01fa03cc06700f11b3e35986ce8d971acc36546c98d661b2239dc6b50e752b6635b8ad88b2f1adc2cb409580d2025203ec06700f91fa635c8f22891f1ae4247409788b6025a1bdc37b0fd1214e23984e4905f188427f885310aa20ba860c6bd0b5142fe17380e5217b0aec05c50bb90161e6a85cc43708fe15f41fd50b788a610d2844c4bb211142d635e89be9feb01a47fa50b3884210a427250b184ae3e3242bc25705cd15c641888568ac315842b88684a15f1c743104f3d88b212dc29b8f3ca15b14ec1e890ab8252038c0d650a98482187a84ec0e32139429e1e58036a14b018c3cd87af0092021c01cc0d90272069201bc0370071428e1dc825d053500e601c82e6a13b427405d50a18baa188284fcfd900920bd447d509d802e015a84dcf6f0bed01ee033843f00f5426624a80488f3f1ffc3cf50978d7a2ae284ac4371eed1eae3d587ff104a1182849c21900bd424634f87169e770b243358f3b0fd9423e10882e6a11b08fc0e8409780d200fc1308096a1170574173508989721a123c7c0270f1d37b681d86389a1b37b40878d0c9bdb34840868dec8fe70b2440387f28f7321bc3dc5087803e02f2842c6c30f1141d603484c302c641d2841c2251a5d42060fc804ca0ff1e6c3d1c86f0f4541f61d78e92a0f708947474f2985563ca283cc4b709c941de37a8ff0a0eb03fc00b80949feb05347fa50738dca0d52838c02303f201cc7a78280a0df3d3c13e506d806a015a835d01f09d141861c6906102e140ce1d29032a0d31e8c437879b20cf036c0245065874a2622831c98f130e1d1c4c5431f85560c7a830c2d107a53e961cb8fa4a0bf0e9413e47e18ffe1f8282ec1a9034a0c0c1ea505b8576072282cc46b0d09217e42f866aa0af046405080bea0ab00640e5505380320722686c10b1a1940e609c80989ec71bbc81c425585923d8c12a5051804e155c3c7504f81b60132826c1410a4a412e06d818a908b2114437881ca09311cc2755045804e3fac039479d886e4112027c8670f3a0136027800100991f763ce88670fb93ed67a485571f69411682284e2a08f11fc23c903a9083031c420504588fe11e481f504383ba099a18ec2ab0639234e25b88d29ed3019c7b45041904a1f1e3ff87c6a07f40ec21a503d9f021bb281dc5e70bca1a1281cc13309d102660348098a06f0e940c650359f920b9c3638788a06708fc4aa5031839a40be15d82e6a05b01ac21a502b82521392814c1f90095409e06c80ba9fab14e47ea47338e661462812c6270869408e395863ea04314dc7bfc4371efd407e370831ca03b149480dc0db03211fe643787f8a0330c0c1e95017890202ea80ac0e705cd404e0718058a02308fc4af47fb90aa1fea807c7ff0f55403607180baa01700d47ad50098c961c9c31f47c590aa1f12803c81d200b14bc2334fe3908a21bc7f15003896e14627ffc4b70e563ffa800c4b71fff14d428c4ffd8a66119a7fdc6a10e2d3fb60338fec9ff310ec2ba83f69fef01ac7fac0a11f153fce0348fec9fe3008c7f04fef8a5a119a7f6c03501293fae3d587ff104a119a7f4c43f00d201ea7f3c2230bf13f9601180729fc720742334fe188363f3a7efc6b90d6a14727eec6b90d6a144a7edc42508421634326863c9f3f10dc2968f9f1d3d1b1636286849fb3008c0254f9f886e11246d18f9f088e147c21184211fb214643958e9c9fb33e7c0ac852f1c693f5e2978d1e9fab1cac28c4fd38d3615340d64fd1884a1084325858d0c713f3e7e180729f3f10dc7cf4fcb84560a4a7e4c3bd079e0b9a7e3c4271f8b0abc15680209f873cb42fc4fc19e3e3c9a7a9c02303f23d4a7d9c58d081e10227d6c6ef0bf13e7e2228e968fbf20c43ef4f3d82b2145210dc21b01ce0172790c43709020fd278fc15302ae0b9a75fc1d91e3d212e418884a920f10ec03f451b860e03aa28bc51b0852145a480c42b085e1452474c0cf091d1ce635a839511d10d5635a8738869f0d54370871686370aac1a7831b037623ce050802091e3051c6a148ef91de2404478874111e524063a4874f120d23f648088fc9b6301243d6c7ad10da1e624e9c2d1059a05ca475cf9d1161234e29b84e891a300ac466c0730f4621bc3cd80489033206420f48cb87be009c22f83e91177202c40e48b9804e1c8e03986cd88be0dd63d587ff10490d8635986cc82fb05f44598375033e06840cd8361111a222c0358723113203b46fa4723803622e21bac8b306ea3a140be8431084e229c3918743060a22d41c783d5025e13a245cc34b01711d36433879c8e4722c43a688a68da31acc368450b8a1622ec19988b88a170cd41a088d286eb05f41e4885d0866109c03388b311320d847e38195111a1c8c1978333112e224c11f81c70c1a1de4458850b06e91c8e44683c906c210c4035842d00d2381c6d8850b028e22c475f87650a31142e1e48361114e217444c80ed111606747d64375916610cc213806b00ce381c1978333112e224c11f81c1038e224430688a90ca21684706436190ba2264035819f0336222c446833501da381a0c3c47309c505f671880b3816622cc1ba817d02ea0d840c383d886eb0dd40be81751196142c0c3c72302fa05d43b081871f89232e7e38723816622cc1ba817d02ea1dd4285c8cb1119)) (q (ReplayFast.packedGroup 6 0x1242399026a3af202c1f551d59fda0e5c80551d388a640fa8e8c2490115473e081918301fd18b622a803b081218b42034f3f889e3cfa8e6c43f02423dd28e5c2e104cd1a8627484e50d421b7434243958dce0e5439b51c98726040a11ac23500f9471e2b285770d09471609e90caa38715d40e651c188223c828dfc03510ae0814073906ca37b17542fb4f6587d23d942524857812a215c7ad51bb84c2098c17351b988f645828dbc495031546d604d91b382ca46c60b382e690af0e5c42b51af84823d6a8d6c11d2357028408151a9817e05748be51a7886a040c374831ca34b04e404d51a3814646862448470a33f06fc010519d828212bc078519b88b602528ccc03d007e0b9a8cbc57d07f5422e0b0908aa32b458421a519381ce00da8c8c0190399463e09c8086a03f047480f518d808a0b9a8c5c44d028a021a8c4c3930639461e21e8711090613aa8c2c4eb0206460e1c98854a303451c342517f8822120405d80bf018e45f617e80eaa2f7036c8705179804e155c8bbd16300e13ece2298fb29eef11047bb5175888208ec03f51738bbe42da8b8c441046a01fa8a4c69d229145be274814f10a945b62268147011545ae03580a1017206dc0104ff382b211647f9516988b6025c78f8ff2a2cf14ec27450d588b643528b2c07322c73e9c1f551618bc6457e2f08684a2a710f48a9515d81c6437a8adc6550e16184a8acc20b0396006486c45a98f2216a27a0c43d086a13a42f18f40a2af422434285e30869450e32285df0ade450a2b6c56d21ad45562a883eaa2a7184430a870b0cbd45462cb867f091d453e35e8754a29b07bc02550cd8bbe114c32290cca2631134898514b8362162c2a7514985fe0d828a3c0a308e1451600f81caa287427c89e507f9fca41fc7ec45ff887215942bb83f1211213ac2ff8434a28341d412f809702ae054c78f820707960a6a89fc83d106a156a89ec43d0c1a44ee3889089086944e60a690f4a26f08bc10691358396007c05d51338722215288ac5df045e4452898c147010d44be2bd90d6a25b116c7f6512b840a015a383c7070d0944a621e91278e161832892c439082215ec1fb512381c6442a864c22f219144862bd83faa23f1e243c386db0e7944761ca86e70e793e6e2b58f9a907315142cb48138ab620e4409483f884210ac30842c9907e0b2288dc095007a0b9a88cc46b091d445e2ef91158c92184287cc44f21f14326324820b052e428c14e825921923cbe0748f2ea227194c2b78610a223185427083faa21f1cac7e8510d845a01e2885c41100760162884c72b0a25441e1739105819a034401051039e62021a880c39d034d43fe2c68404a1fb42ec1f550fb806e015a87cc02b1e7d427e0d8909ea1ef213c41e50f582264372879c219053543c622a80410482026a877c1af004143b623e8684a1d71fdc44050e98b26153a873c113203d15f62b4857d0d0921962618864a1cb1cac3c250e38076104402d50e18056012286fc20b00ad437605080fea14f0ee485350db804601c286cc0e300ad435e21b848107f5435612f8f5aa1a7009c1f450d1881e3c82867c453219b163431e50cb8056021a864d0a700ad431e1128fe4a18b037407282e6a187114c203509f8ac616242a7507584be116c04c506b80560222828c4550131407e05080baa01312e425d85690d093ffe0398ff5800202227f8c6e7072a0c72431c14710c63f5600580869f9b007c05c4fc18baa09243104fbd8a6e12dc22b85189f6716342044faf8082201a102c205042a0b9a7d4c455008202527c4c02b0f423cc40444f83886e0fda7a6c83d106e1bea75fc023213d273e155906a910f10f47c1488580d63e2243dc0691f8118b601a8f4c8c4b18b4312487580c23ea2439c223210521be1ef905090db08947f8486b80c23eba433c5e72011219622b8fd48e67115c399486380ca3ef2430c6b11d7d1f5e03387d68d83128c4e745878d62161a2c1c6b10b051616358858487d30f7c1f443ed87be0fb21f3c3df07cd0fae1ef83ea86270a8c18946ad8d5a1b02392c6af0e491c86357872081eb019407a40ef80ca03ba079c06501e5217e2cd8ac681e30194078408b80c6022a15ac2a1056902160318084811b018c046408780c6021a038c06100e101d6030807480ef018403b485b82263fd242ac2ab203d20ce22c9074900f114c7d947ff88ae3ffa3fbc8070fed1fb643587ec80271ffc00947b58ffe1ed22a1c86f0a85107e437841e896b20cc25a483990b620e2427c87510bd20de43a8872906b21d441b47bb90ea1eea3e8c87b0fa11ef643d87bc906320c444347fd90621ff2416c85511091e36433878c9053219c41447ef90da1fba3c5c86d0f1520ae436884e902f21b4416466b90ca19aa40ac8630cd5204e430866a8a8720d42a144b5905612d220fc815083d1fc640b841e8fdf204c20f42c98fe20b223f6c7ef05911e4e3f682c880271e4c009478d8f1a004a3c5c78b00253e2e035806902d5241e3598fcc91d3019c48345bf88de23a2135c6b504d50c2618485be8ed71ad43b54f6780d63e2a7aac6b51ea93d763598f5c9eaf1acc7ab4f598d663d9a4ebc6b313ad3c9e35b8f58820301ac08040fd80d603f2081c06b020504160358104812701a40494f2380d23c9a04dc06901351cd635a873486470aac19143218556) (ReplayFast.packedGroup 6 0x41c03a531f84be297a0a1c0310286021a3ccc79900914c76015802308c2207440d881f0f463cc43a690db010e0124083813901b2069a98dc2c106e54c663d985710c414c5e00c83dd08114c5601d8408a627112401584612402012a988c46124023f62987cf5100e9052e052814b01fd4c360958078a6170b040e4530980823eca983c11b10654c1609383c906e54c0e10081af03914c0604f80df01794bfe105829ca5fb15e42b38684905f02547ad8139048220ba97dc4551046206c2b8881709fe13ec09c84850136103412085810c453e7e2308f9f08cd4be61e483c50cbd3bc622384451de148ce2119232a5ef076497852f58582073400f82ad25e706bc85f52f18a7e161a977c44708c54bb629780db244117762ea85dd102549b6936927a8883110411e807ea5d70e9414052e9821e01da973c02507d14b9621e842f0bfa13aa971c6ef0be94b8611280728f9b0ebc3e64853820e214a96fc2251fc14b76069848ea5b715bc30752d9814e11c295ec52f01b64af423352d782b23ea296acfb100e14b4e1df820905394b4625b853523fd4b3e20783f6a31b008c910404380864632917c121245d11962968464a59b043443152cb805e1faa964d087039d4b1e29885231cdd1f362988190856b1f3415a52c582c20c72961c38d02da0b441eb52c18056112486587ad25194afe084924aa57b480402652bb8082115420350ff88a643fa95cc30307ad4ade16e82cd01d52466490891709262462910c02b0892488402448cd8056008c46652b59242127448d52b383124ac609c8f22a313040c8c480fea55f14bc22f52ad817a4aae00f81cca55314a422f52a7865225b2952c43707f54a8e28f92a18892117a94fc14721954a760f7804ca53704d406040ab8156008294cc97113120c9c4be5297845e48f294ac02b0f32012a949ceb324ff089c74650859a0a089c7004a798a42117a53ac2211f1e3a02539c2ab055249fa538c709210929be097836e94db29b453c8a71064e29d2536ca6d14e60cbc5374a6d86560ce453650fd804a43f494640c58192031401052918252120405f528f9176117a946c02500914a2e0138072a51311240445287889236c60158db101114a1615482af017d4a0e09792818e1e139a93fc12f07921c3c1b6527d83821aaa431c7b71e621134431527b8aae0faa93cc647247949de2af9088a2ef009c8bb40cf819e00822c4c5890c7949d62c9840c92b31adc35a8642892f256c4ac849712c1296e066802090fb1c2435284e6810b00ac04248378da6296c37d883710f949ce2909271888a1192937c44908c149b645d8460a4d71e5443b4fab8b3e28da6d9c7f510e12b560138faa95a310bc2148acf8d6e1ad431c4acd8056012a552c10d00e9291e0218408942b00ac91f49d19b6e33cc4378db281db2a9450a80ed148d1b064e886c1159a126424a8ad0959b2b3c24f8ad48d831284360849b1599479606080bb05524792934ca5d157e168456352678baa111c3f751038056440c3d04501827212142805209a412118a932c2250bf13f567ea80f0a4c7207423052618f4a1e8c406881d07d2117c239851f09cd13b622490ca89cf139c21184eca4bf0e5c133525d8212089403a525b8f463cc49278070a4b303440638058846304dc118807e9f873f0c03b5257822e3d9a316c4110c59495607283cb0359494e011802b20d6021c7ec80490706030c13881d51d7d0ae607382b9017149463d487b300e6493e0008086a49b22ec1f4524b804e01c230bc45b1eb508d622082348b8f171c4eb460f8c1e109430b524983d2165a3b5c5050ed619ec3f4524780423f140f182e68dbb1b7436f84348c0b18142dc83ef0afd491600c81cea487098c0ab8098a483104c01d8fb2958b10dc21a4ac1887e04b42724abd8f0e1e1434b89d68f1f0f7c3c74a5f808211547ad4a5b8da61c823aec75d073218bc1354a59957a297c52d859b14b12af656085a10b3e2af2560cac50b3a2b027b8cf4b1ee2203420d881f08c148fe22484612416022291ec5df0c2548ee36d8354a3cf018c0a384af23ce021a91cc4b708ae10d291bc64908b618f291ac4612393106c2fb4901888e118239ec39b0e791f9e37784e28a2710ac480851307361cda3e6c7cd0fcd1f2e8e490dc8ab707ec3e5855aa28319348a05233885e1842918c117245f12f427247cb906a1f2a916c42f09c948ae29a9108a453482c22f52278986489608c90dca44714bc8339221a402117a8b8c12d22e1487e25e8102a213115c8844799a2061e6290ec11302a2437289bc56f226d486e35985c8a2bf185c30886dd22bd4866106822f05391e363c687a4a42f1c2c29d84e9242b10bc30652138cfe17a2908c5e30bc243b623f90eca41f440c40d520d827a481e224920708bd482e3da8824a4131fbc40d520790363cc48655205827a021a901c81b08b948063cf8824a3ff1c2c27151fd86ea01c28fdd147207547e6425882308c13cb601185f71e5a01ca8fbc37500e547d683a825f1e3e0f2c1048292a3e705e413e47d99e621f628f8c53509d147be2c882e6a3db14d41ec4fb587be3ed28f5c4c302e147a62ef863ea3cf1ed440c51e5813e0b9a8f1c00b20cd47862078ff8a34b09048d251df83de0a5a8eec79f0095476e42b91d982ca02528e3c4c1097e471a813c02507d2))) (q (q (ReplayFast.packedGroup 6 0x315a9f6d3e927994fae15382a3004e042496a80eea7bb0adc0e85351884210ac30a5347a7d64d1c14b829906024d44210842b107e184c0e293dd071221529eec2a3054225aa9a8c29f01323d6c1c680d1007e2bbc1735347a7d64d4414f825704b62e4c9ee829d07964fb442a9346a7db0a8c4be53dda7da4f729a3d34706394fb615081c512e14f769f593dd0c1d4d1e33b86e91e3e0b9c309803d268d446e78f911aa6a34fac9a8855122ee043c5e153518c1e4fac0ba843d0e16184421593dd052e0a6404c820926a14f7615193dca227097c22d85df2226435431f829705320264068839b060207828d7c029235d4fae14f93eb27d24f429f5c25f08b6177c88990d5052e0a6404c80d106020ed40f053e98aa24f3e01393cea7cf14f427453e58d72034c17340f986d603e41b9521b8d6e486a9eec25b27b94f8e22380270f5601c2857c43d0e2a04bc4694a5b889642ba102c03500d2296c10253e181be41b29efc71d13854f7642a897ca09310f4013904927ba1852824c43d085e41229eec551279d4f6e0418b52a7b3044c7fb51e7889a479a8bfd17f1e410dbe7d0836e9fff11247ff48058e9e201290bc43d242d4d160129066a3ff08bc8ff512b9eae44aa974c539268948de01192e8954b089c5524a75864a29d27c7c2251f1d48663299218a227097c91b4543845e444a1f1c3e30a851c861c68720a5ef167497b527588a649d2941c53b250508c621f8230a487116c921486582a22192430c59d10c1426e84d83eaa7af11640b3839901354f5621f807ca65f10fc997476d8eda241a84fc43b07f51a662f2909e8b7f1ae42df43098d320c229e9c42b0c254f4638a860e8107020c11c93d10aa2009c9e48bd0a7a3020c38a843d0c2a177c5f8842f01061c5421e904997a2240440e87a31016492c869810720914f3e5f893b117a14f3616081d0a797147c27453c988924f1a576c29f15da4bf24c7c9c7131e1d3c4e453c7a78a11829a4c43d26912c061e2829c81072c045e18027044201cc21e808316f201ac25e917317e21e8c40e93c696032c045df5117874e0d12580d117087a020c01383df00c60a9c1528b0116f200ac03584bd0f1645cc40d93c717e1445e1179116a64312f485b5117887a2f0c041829f04164c845f885df0c92114c94b9117159e1c442b3908922e601ac5bc5321889e4c849e3c90117a14c86577829f103a206c3d18f312496043c9908b92a78b22ec1f548f380d623ca8ffc2190ca615bc0e5860f0e16104c00c91fea77745242e451ffa77601727d8c0c702e1020e041810d17851e36224852d1195020e7d883df00c60a9c151878d24961e843d287a30f6e218c406881d01de03cc04184ab17b210f429b8bd121a6119423991ff17f13ec615382a327862e4c09e924b1f6203ba9e1c109021a2e7a9e0c21f0aa218529dfc70b087a13a29dec4bd022e13a29ddc9070ba14ee61d7827ca76f20749dac52f25414ece38a939aa7630fac9d7c8bb12014eb640b84fea73b08849ce53ab81c6439a3c6c2a7054a009c3c6924a91f323e431c45af8a8a16bc56c53a9896e4e9e29b84e4a74b431405c53a38aea0fe2429d0d310a6492a009c44907be018c15382a500560094230801310491f5e21d87d6a74304747fb539f88220fda9cec2a30542043c1d28342a73712f409184eaa733111c957539788a210d2852c02b21494e56024838303aa030c75f5393887a13929c8c0a900414e3e2658434a71b036489a538b88e62b52954c445255140be31b902ea713121425353878056462a9c2d1490ba14e0e0149066a70308944375327a64e1e92877c1f921de3d2a912d1cb02d9461621f8133014212f48c29224a6ff04640509026a6fb08ec30a537b8d361b229bcc479099240fa8efc24123bd4876261921ca6ef10e41fd5121887244829bac41107e948be21f922ea3bb113404350efa3ba2042875c03521a939462a890d68e43065c95c464187021b6418890eb0e4118ee320842b0c7537a605080fc8c6f0114877436f8e761ce41c7836e8c6718cc31b84348d5b37a40a38e5085ef0bdc356537381a605ca6d9c6f91b660c429b8c2c1039d4dbe34d85c6900b0bcc344832b0daa0ecc40286f8a6db1dbc18288cea6d701a46c55369825e4d5a9b3c01d26cb082c0e5534b80d64d2a9b1c3990e754d861c883228fcb0acc3f283b2a6bf0e4431f512b803a45247af81cca20705540ad912a91c7112488190da91bf238c46f833911cd4c662279318a6bb14dc0d3535b89d64d662a8847307d94d5e38784e8a02f006c80b52978c924a5a9aac55122ed0bfe34e82fea6a700c401987eca6a30e341eb42ff85fe1b3a1b2c36509d51fee3fd87a6a69f10cc213822f0c254d36120829aa6970e447c053498e2a184a9a3c4210129153634d854ca68b1cbc0ad8518a6870adc10781c89db709ec177827c9ab33b6c1108d58a683112401581f926214cfe101933d8b223e3299dc07326731e8c99bc81d12011c4e3898684a66b042403852cb805a4b2a999c04100414c163879304a53f113494f47d98fb209ea998d03b24714cbe11b807ca65b058405091a6a6570e940c85329903e4012993c74d209d4c963b981aca5f7010441192fb0ae2107430e5319a6320222991c03b00b54c8607180570052022404382410272429c14981a3043e) (ReplayFast.packedGroup 6 0x17c469c502f82721e5a2f8c5f11046401468c45f1a272115401a85710be240bc2098213080e102402e85810b22032c82d821b05ce34ec0b384470baa42a4828505b88aa00d48178413080e084c02e85f122720f7c7c28d351a3234ec22292a90baa206c16381611a0940be42585f11a6e155c817420f841e416a878c13921e140be69d91bd043e088c69782c1260647da2f8c5f1205e34642ab852f08ce2074412880b0f8e0f9c23993ed22721c7c6828a5f04c23ea409c81650f2e0b9c69780e7056e4a6a9f7c2c125354fb689c8160a05f490469b4797821640da38fc16704c641422f8d2410c3244e469a8d190be2206c95445f1902e1edc418884b07be34d468c8b27164634dc22292a90a52155c936881d0006001440583e708e611d423b81611a0a05048ce810b0e3e12bc1a284fd09fe03d42f884930c820ebc3ac471f8aae205c3db8f490bf610742eb85d90f2e19ac43887f709fe03d4795871f06210586034811d2742028405f815d02c240ba5dcc455177146162df8020a0af090452f4365a0ae046421f84bd27aa0d948c253eb85820daa052c0c7014a3d9a9f0c3af0a560632847d2671035080e101908ea7bb029408253d382424f0e25e84eaa73b163c7c6532d828212bc27e40f9878603e2990c0a1023602e294ec13309cd0b1e03282c6a4bf1a8421a51f79f52497c52f51d98246139a8dfc43f264146b6087818ca2af12f48d6514d8752063289cc069006a3f1288bc2a9055a073a889c2090576074285dc029229a41527d3c03d23b139d60b18f23002e0412608c2c1024e30161e283729803108c217861297872f0c0e89245039e07fc1048b79055a446a5e1c2a905762efa42bc03f10ad2efe0208fa902a6215a5dcc6b70d7201042064099845e194c2b7820d243607441548098972710f430792e50c292e36223846496ff01dc7d383e896f3096c0ab8092813320fc04c825704b6446c5bbc3cb042e0a7204ccf5b01320a5c01e8157040d2d4e071906c8cfb097c9f792430bbe116c324863f22260a6433e83d106a92bb611993d08ff7009c3ded1f708c11bde21e871515da1992334ce750a4e39c2102c20514be096c12b8fa908aa00d403493e120da3f1407391bf27ca085635b840c840b085410c8a5f04b6095c7d4845521d600d40348fc527ca103435b83dd04091996119934886c710f48ab435d887a183421784e286a710849e94347a78a4aa21a2c445058f12bc3f742c585824b240e880d925390a9e0e8924505123d6a152c65325b50a8e10493dc85430aa4155837083030abc15581028293033406380b881df07440e781ef003e02e405f80d908e6013485d92e68107020c5a98181054a2f4414f821f004e01cc3d487fd01de2f0c38586ef05460a849ce8b77068a0e9c42d8bb881df0a7c10f802700e60a9c3d087b70f521ff404182c70cd20b1433282a3054217ac3fd817506a62f0c1a38343074e1bdc43887bd10b62de407980ef095e05221a9c7fb004e0a7c10f8073087a041c4698bc3021a216c1a98b8c854b0a7c5df802707be018415282a7043e01cc3d0878b005243545e8829f043e009c03987a3103a2dfa0c0c1810e2a0a7c21e821f004e01cc09788d317a22f641a9c44524c1060638a829f087a087c01380730f421edc15382a305422f445c98c0116f204249f580f308321e8c40e926108be0d8c1a9835d03022a4a600d38b27351fee5c987fb17852ff60a68095085244e23fdc0270ff50a7e041829f16a52eae08b814d1ece005c04a4b91841e015a5c2c4bd2659260e050811b1305273e0508983858202fa14fc9cf13060a7a4e7cbd1139e0a7c2a88027087a1c5409788d3278e11145ec4aed885e13a24e7c29f139e260e2a88983004e0fac408900f17f9273e14f8bd10aa2009c4e79163004e01c408385510e2a10f41f5880d103e119c28f84e9097212dc25d8aed021211842228baa939f154438a843d004e048c25e939b09d211cc28f8bf907d90a7e5e88983053e2efc21e8027139e2f0c11080730f521e8c3fe881d16ee18542ef8b7f92022fc25bbc22105460a84377870b068e0d1408683a71721273e42d829f1306009c4e78c011d121fec5d149cf93060a9c151802716fe273c5c2822100e61ea43d087a30ffa1edc40e939d16ee4f0c079841908c12e1615382a3004e2e7c5c293c327e1273e25e898316fe10f401380a1023a4e84081883302c2301411080730f521e8c3fe881d273a2eac22284630a3e273a602c983004e2e7c60892a9103a1e8c5fed3ed00e52dfe15382a3004e2ff45cd810f00e21e843d187b7103a301488b8b7e980b2e6c01380710f4620749548c0527ef058c9d053f587d22fe645d846695df11cc060429f97f210f438a86150bc2178c217813525ca0a7c8c3847b15de1a129f9c423085e18529f8c0710f421e8c3db881d222f03cc20c92ae97f34f4430786ef13060a8c15080270e164fb403987a90ffa2efc5e1911717f14fb65df822117854cb603493a1023a4cb23fdc221273a1fec03953e9829e18dc85f53db8d7a12a24c1d3db1306297a9e7c1af03954d1e3668070a093105c2044983a7da4d1c32a86490ca60a2412d828b27d2074440193cf20920a8c3ae8855130541268248bf0a7df11640ac8098a7db297c9a3864905124fb24c1c93f12ea25fc4c185a10e92)) (q (ReplayFast.packedGroup 6 0x3da4001508d874e39aa7d6c6ef09cd3e9e09c93a09ec711ac3f480b8902b16b4206469f8efa0f62183c30727dd17c61c7873a860f0c1c0754003800634ca1b2c02507d6154422d8fa70092013401481ef23620aec183908c800717c4a1080030d3e0d942238e8286cb11847b180030d3e329c40a83df103a206c0c2880b25ce11cc1b285d524c6048621f8121097a01fc7d684eaa4c717540c2932b0956499c0328df486cb207440592e708e6206c1ef8ed306ca3844a0682c6902b329c25b88151c9a1754931818510164b9c239932a902b329c95784b7087e1164034881d030a202c9738473286512d625a88148d3f000c34f8e30a0f30094936469fa0f21a7c020802508b60f9473a848501b614bc7b284730266276294ec70926611a7e83c80031c62010422d83e51cea12242468485008201a47e28bb9087e12dc8e9852f004a036c7b28473253a1a7ca16529d82660b0c05f80c1003e146c0e650798006329a817c6e906413d8e0018e809ceb101c206858d082d395e2ca840c8d8711149364003a82639d4001902f08ce147c23084450836240421f932f0d8639c472b84b7044641e4973880f10963d8c2fc5079887e11cca1b46c3a65e10fc233851f08c2111420d804100d23f145dc9079101e212ca058e3b1c6638e41118fef0bf2390494e864b0d854a76377929ca8173dc41118e32a0f3147c22a804125ce11cc83c858d081a10fc099943b09c941e697384731e9610fc736813320f140be0018e752826502c40e880b25ce11cc0c2881b07be38fc2ea8365265640bc6f3540b903a202c9738473030a11540208069281550ee25b89d8a81710fc7a58e3b0b1a103409989d9096e502c91c5439814205b2a09ce751c791b0e02084550b1a10342358069096e1c7c395848d23a618ec10185730d86504aa1bc13309c950d625085a69ceb2ee473a49d98b7e02fc05d82fd13b150ce21a940b8ba64cae9ea942d1f5b087c7d64e759cea4012958c1b10a9d39d673a92b1000600941ef881d1036207c412818510161d343e392e708e64cac2ea93d5043e17e4377942d0956499c0049066a65701040348fc5265e05847018e910216036c297932a9ceb4ac40019005265e009440e88231036202c3ef881725ce3d2c239940b1cea116c7458e8d06ca14bc22280410b1a37dc20684852659502e41287c710461f7c40e8185265e01a4a058e75874a39d482f540b896e10fca1986ef27aa502c85b5433896e10fc27584e3020e147c29a80db20fa0642959c2412565502e10f940aa8631604204540192023ada975c47325594ac60019005265e2074412880b0f8e4b9c2398e8f074a0d9406d852f0322042c70051f18216064273ac241104a1f1c40f874d01b614bc833818f00524ac2001cb0500063252649c4b723e104c62c6840c800732cc098800320091fe62ea85f8800720943e388230fbe4cbc0018447088a331c66e905f0482414409c81632802324a001d32f087e206c40e818507be4bac00187f9044639d42fc841f0dde1bd42558cb7026613a429a8caf058e3224a14c45517094bae21f881d1016061440d83df07d211cc3fc82231cea32d42fc813306ca1bbc2758c89205f12ac03292669ceb175465a47f9a65e32a2098d0051966208c41287df0f8e04c42228caf0e3e01a421f932f096e48e465485e720be0c741208e750a5e41448178c888bdb32bc4198c88826304c4581800510461f7c40e880b07be01a421f932f27aa32a410f83a520be4bac12081ef0ff2174c2f6847309060f9c2ab8cb10d32219e84490b68bdb4f5410f932f195220743dc81850bda0d942fd8c890dde042ca16919d096e32ba3fcd3d5043e4cbc6548b03103a061422d83df0bee17e47a485ed0dea32c4241847b196e219c34c86848ddb1cc4376413190461f7c40e880b07be0fa41f584730aa204c46548223074a417c975824103de17b62a88131195220743fc836502663224032810b285217b41a482b1285f50ac0e65429904a1f1c40e81850bf2107c37784ab285150b621f813309d550ae00f80bea853116c21f84e30a3e40e40c654278c6a1032098c23702620b048d5c0bf003e073a89fc1192355161629f913f0b095086a108d2ca847141c29e54219a32508c69c85f1284e297c1208025239634ec480881d1046202c3ef92e707d6417c23985511a5e47dc16781dd01d65082a13c5f118c150960328344a84734642f8809708b634e40348a5f0482098c63080411f524014012881d1016208c3ef905f1e963f1469b8d2f0b1a103418393e4a8430b04956541f903a11cca0ec80b25cd0c1e09a82c107d20fac239855127de02fc18392aa8be32ee47b485f0a837175475354198e32190aa0bc3a502161e5c24f8188a17b039c85e539d8b7e02fa8d8d1bb1e464e748d845f18be234ca8e5c2dd2395505642585faa82710d431886270b91504639585350f0d503e15482ad039950362ea8e82a817174c2fc540985520ab433a86810afe0732a03c0df013e02eaa02c2db02d9500e9d08d12a80314bc3cb53ffa742341a9fec55321ed4fee2418684a7f3046c0814aef95de0f9a82fc22320bd4fc60e681cb058208fa9f6c1410f2d4ca684593a0a53740ec32151ef8baa426a2f8cf690be142a623983e68437104c10d91ef081117c62f88d2ca0b749ec40693288be3) (q (ReplayFast.packedGroup 6 0x75c9328e89047e043c1d2905f0de6074412082470cd60ac415d87f706864ca4189945b282e116481c426b80061b14112826b0f1d28de112878e84d7059471b86c50006089456a8473004e4b843d387c50f521f7c2ab8551006a05940368ea3146e3a241d2905f04d6090424f8f23027246b251bc21303ad1b160b28ea4860f10bc238903a84d7043c1d292b320bd027e1608307026a027c05f41d7858204d4a1593f082cf1c3c8ec416582ce059400186c5043e088411281d7004e09aca22881d103e202c3a683eb21a61544239942119660b14747426b8082500401387a3101601c4869810708e6056422c84b70a6e139c28c93d704d61d769418e8e8d8b000c0b2816703ae009c03987a3103a240456a847328ca1ef4822851f0a5a127436285a725bd1b162218f131e36056490e812909ce4a0c80090511c5a3b843ae875b021a28ea0ebc0271776075a2c2c2c12609075e22d83e5176a1b140eb82211d5a3a3c2228521025e232c020847305824e7473a41d7804e18642cc80730f7a2b5482287a5088a11cc23b852d093e1d344068f1519b61634946804d07d6216c094864b2506075c7158edf0b0a043451b46c588b60f940ac905100822ee438f82611cea2fac362416782ce196c0b283e528422fbe20b899a82cf0594001802702ce2eee11287bd15aa411496f84730a3e169e377945682cf000c0b2816708b60f940208bbb082e10242c085a7043e08847478cb31d5a512493945a7804e01cc3de8ad5208a1ea4222849d0f223c3c66d81f90b4d2eee5dc8bb7808203a489c9168976b00d40748bee82cf05941f28ff3082e056422d804120a2102431a853720050596001802728ba4b843d1881d0f4a1d343d087b7044a517c3de8ad51202119c20c8443088a4b7c239851f0dde14bc24f8bbb176e2ed473884e702c2041c6f98fa900822ed45db813902ca059c078821b00164a346514bbb800651741128ad5004e4b843d1881d08ce127c296852f0f7a4b7c377851f08e6110c3d2880d0e9a517c1f28041248239d47d48a5f01a60e5c5dd816d28d304742734bbb9f5214442879241177201b42718fd1194a2eec1b25467a21e138aa32c4450a4222e2a30c02700e6401e3d19006a8bf000ca2e802725c21e94406927b0f4620748028e3aa8bb000ca329461103a1e8c405802700e2434c239945d0442517aa32c003004e01cc3d1881d28c1518e08681091ca951868028e3ca50304d4940545f9c02260c747545d821238f2a2dcea1287637eaa2cc1171bd150e604f9438869b0e241a68854a8af04a42735455a116414296ac10925aa513aa29c1b10041514625e8104a89f04248ce4f519ea24b82a26c44725e9512e22387fa8bbb009c93645db8bb61772a00c81d28015126013881d103e202c3a690d307d611cc2a882c4a88f0be417345b38b66196a5f7cbeb17de45a2a22c90108c2510e2228f12a88315443c7543f80821154204861794be07a48fb400380063fa430b543b88960b1a399c537096e1cca362c58d0d3214dc25b848d09121464398862f0d0a15cc36246178c2e34caa1bc45902b2026a378c6f10cd550ce31786350b914bd62ea861ea48704e47d452039f9206b2850c2bb0181185e0018fe90c2d3f9e22392029f8f025c9218f2f26553eb615d830c968f1ae435a85169687088c7a44b3b8382030230bcd2d2866000c30b8443088e11145a1841b00d201045dc8b3b1ad62d1c0ac8f3d0a6e12dc244848d20a2146412093d71f8e1f6c40e8fef1af21ca47f3880f109604a47d684830d0a06c405581a7073a0f2413e82231aa13eb69418fad09cd3f9e8288b47177200949738f4b07d611cc6b8855110b604a494182031a2a139c18f875b0eba50f40764fc7968e00940c2880b25ce3d2c1f584731ae21544094820309ce4bd47d6c6ef1fce354259dc0030c2e111459d880d103e3fbc69a81590ffe34f259dc0032866011c30b8443088a0f940208e751772009403492e707d611cc2a88b3a968735d46b481590e3e41440ac80250a6e1ffc6bb852d1fde4fd44118473106204a47d68b428c2f34e4a1980031f8e185c020846107be206c411857109de115452f82411a761754163861f0b0210342df94371a09185e230943b08b613bc230881d10164b9c239804707ca2ee473a85bf0c2e098c1308129164a431405d4fc79a7250cc0128461103a202c1f5855125ce11cc411857124da000ca1d8fc71a6a2ee422a81591e7a14dc25b848d20a2146412083990e3242845a38d7110b604a41018d1525ea139c794875d04d603b43ad943d87fe1722a1dc81d10164b9c239881f0e9a005c014928d01b204a405d4fc788b6000ca198461004a207440583eb0aa24b9c239804707ca01a45dc8e7516773f1c59d91018b7e04a405d863710f70394862826310f53f1e1f2804708b639d45dc800300d2056429b84b70e3e122424690510a3218cc13087310c5e18d420484170d323f1c362c2e704061b142e44b438252056422c8537096e146438c8b43168a1ffc1308d77218a14b48808756a86750cc6305437829a495aa19c0032843038c9955413832e3ea2a06c6a309cd502e29089ae9e3f01a422a8a5f1f52055c78f924703d24cc62df840ca65700d4074805708aa2ee47d482012272055c88d40e981d22e42931c8450bf546c61c583d48007) (ReplayFast.packedGroup 6 0x3f9475f878f15aa3c342a884730b1a4ab69dd92aca69b4c8c6d250f5825201ac25e90f501424fa27e1c6f5021a3f0a991cad5264611cc9a6535d8a5a4112880c3c522014d3601387fb28ae1bbc7f053238a3e41128b2c55122c94c862c885c8a5d700ec79a47878d661ad43c3458f8b1e31560718c54a2d33a24789c22b2799315601d90de8b1f45a462a858f25d63a8c65680270aae0fac408879f201e2024798802b1fca01248bc821f044e03640838e890056193c1e88f130ee23042789c1a702723c4c0434ebf889e00ac3d087a51e621d3404380891d7e0122964d2c903594bae2c78c5522d23a8c2ab802707d620443cf88091e620f44437821f25d614e465680270056012c0f7829504820224982c44d1d414bae6568557004e0fac408879f10123cc4015804922f2012c06c810703de069c81c8294a593031c0d452b38dde1e228b4cc551b49417e1158c109b7f18dc1734c559b7e163c82f9169044e009c224926d18aa330c926d26f103a202c92683e898ab009c224926d24de004c40e88231036207c40585711e621d341f592530bde0d9462a51698b1e36fc82f8027089249b41379168a36f0ce44a8516980e61e943a687a11e62112499d8bf119c63154015906b010e4e54025505f804e112493683d10c9e428c82f8cb09bbf1e8c40e926e9b7f163c0138dbf0a76163c1e880270c9e46dc408900f2516089c6d48da124da1c3c22287850e56369a6dfcddf044e45a493d83e91b7e49362399282a36f163c013927b1b5145a69d78daca027207c4804ddf90de009c99d8dde9f67104c01d90128e5b195c229858d1f66291c39682069f67195c7d9458f841a195c1e891690b1d43de36b90f6a15b11cc373d24d08c1163e85686e70b1e46dc656802724cb4cec65a51b7841a195c1e8829b048232b4013844900e651943d08f31011604e43ff8caea2d3087c14e50f388264c8a851c0271e3711243de458f8dce195c1e891b70a761b9c1e8858f1e3642ac63f4f1b8a760f443738027215645a22c7cda50d3214ec10686e70cae0f443c78ad528ca1544239921b0b1e43cc85182591e361b1c071812923c9163e29d865707a229c457c8c81211204a43ff941108ae442497484e50d8e4f94212858f04b218f28dbc21f25fe31e28b4d33b19094406115829ca06b41ac789c44f1d4d15ce2b986a303a11b9e78990350dcd417e10f8027142a090414a81ef262540d6113821f0cae0f44106829504822854744870f18211b9e7898227043e417c29d865707a229c434c820d1b422d5c5aa8295025e1c3c537908904b209743c286e70646052c81a505f9e26089c0138da51b5a240440e880b07d211cc9418da09f67114c2c68fb30b9e291c02286c705ce1cb612e872d0c753c4e78983d10cae14ec01380730f423cc43d2874d0056012406c804b03de06ac14d9039827209040424f658272069a75fc0c30706092c75f4f1f893e4a82789cedf0cae0f4410690a3053609647894f1ba8661e1a789c78f0aa2486c023858d0b921b1c6d28ee188a60f945aa804305ce519473a848d1b4d3b7e01380730f4620746d289011b5938ae3d1880b10a537ce015879b0f5e3f6483581ef26992ed60f3924690f7010420347f7821205049f043c1804e138c2748473020e2dfa1b2c6af0d621872162c4bd024613a2135c2c12641098608e93c282cb04249aa400382ca000c74041d786ea436a001c1d700061fdc023816507ca01a41b2826b008211545dc8fc5058a3a0c73a8f8f0582049c13085bf0c6e21ec05c4261824e2ee40208159286e123413091bb10f60f049ae426b86ca075c00187f7008e05941f28f7115aa1e3ca3284730aa2010422a8df31cea39f403480411f8a2ee41358e7e86cb075c00187f7008e059401383e506ca010422a8fa914be0e5c1628e831cea3e3c718848501a614bc06d8f6508e6260c5da816d021204d4283891a858b087c0138901103a207c405874d07d6434c2a88473058a3e3a1b2c7f7000601b40eb8165004e01a47b8807328ca1e943a6880d1be601045dc8fc51c6239f473f80db06c937ce00181d7004e4cec0b28e829777009c1f590d30aa24baa3fbc1650fee508465347f783ae059400180270fee38c42978467103a1e8c405807121a604242398bb59f1e260c6fa47f78006075ca308003004e075c99d886f02ca325c72492411c99075e73d816582ca075c752426b80821c7c24694372376080c15d80e52559075e5da87f708b6000c112826b03ae0f940348ad508e601045dc8e751f8a44025dac00304d61fdc1128ad508e61e3c2a881d702b2116c03683e500d201045dc871f1cea41442468fc504c246ec86282bb25920304093823e8fef0594753800303ae059401383df0baa1fdc97087a110b6516a3fbc5d5000608940eb802725c22b543d4847310964994379c6ef06851b1623983438a6e515a189c03501d23fcc5dc91391e3d09aea1081d782ca3a94001802702ca075c97087a70f8a1e94406822506262b542398fa902720d0c087826a8687027c744431382ca38da158c491236d09ae1d28189093e40da0ebc0030d8a08943c781651c6e000c362822515aa000c01386c525c21e9c3e287a90ffa1f7c42587a10aa615642ab8551044a09ac0b2806d07be11cc23a8ea304264fc415681af1d4e2f5c5e88bd50baa))))) (q (q (q (ReplayFast.packedGroup 6 0xfac4048f312069032e01380cb188731fc6438c788e3749bc40e880b07d6154467140cb841a0a24120871b04ba09642c680cb0f1e15442e4914903a20a0c41584491be520ae9ae8dae8197114c25a83e5043e089c50a8d8b16ae36845aa80db25a6243402182e7019639d238dc0270b824cec56a80730f4620749ae8de51e3e4a1a2e0c20d142a36bc1138027278a4c8a144c59904de009c326828505120a2c2dc85c11056310c6e98bf70e35310e6568bf7188625543a7896097ef089c8b4482b8482009c5fb8fad044e20ac9ca4fad9e36306a5fbc02717ee338c63fcf1b18fd338e113939497ef009c5fb87fb12aa25843a78fe097ef0904415c227142a4c8a361c71920c61d243a589b0896b12d498f882b0d8612d496b882b22362fdca328eae905712d452f882b19c612d2415c20d096a096c88d882b08aa4b5c5dc8fa922820f4432b8fad177e512c5e94fad8d8e447c0cc8faca283512c754511ba8be087c4158ebb07a243ac361cea7096a009c36150eb841a195c14e4ce38baa009c1ef92d71f520534671855728b5338e7518eab28ba37fa661c113275d20ae25a94211056330c67190eb096a3a8c6568557012e3d2c407884b17ae2f4c2fd938523e943ae6618ea71056330c671802723de3ed62ab8ea299c7330c25a821f19c6025c5eb8bd323e9338e66182271d120f1410f882b0e7e12d42f5865905320a7412b825b17a62f5c104845522351b0e96b8a5f04be3ad43618eae9987330ca1084b4998712d44158fb521d6330c98f83e5082e1cfc2f5865919c6155c35e8abf1eae2b1a875c02707ca011c3fd9141082e3f840398957051e1e8c4c2881d0ea2119a7dac4b51056330c39f85eb043e3ed4875865926553ed67da8cb5012e2c1458191f49f6b1cfc1f29141263e1962661c73f105617ac30c86590baa12d401383e52282504c7da94210e7e17ac30c8659082e29f45c6822b103a330c0c2941b8dea1fe2a09c73f105617ac30c8659096a087ca0d932ba5fe504c995541b8e7e20ac2f586190cb20f945f75141808e2fba151c22b0545426ea268fc38ae2208c4804bf7a2823a9a415c4b5263e2fdc25a802710560fac8f7909b101e203420d884b103e4b5ca0d946b1d4d2f0e40e8b8c90572fdc25a92d7105651bca328ea69057083425a8bc32202154496b8bf7004e1754a258e890dea17e47e188431056415c52d4bc38aa22f0a7e5c3c51f953f0e42d8f131c463f0c7444bc3896a11545dc8a5f050a2f0a8a0cbd717a64502a0dcf010a5a506aa37d35d1e012fde25a821f041a2fdca36c25f0c9a0a5a5fbc4b5043e0834113802728be3a9c7488bf317ee14b41e293f5052611cc12b825b218a4fbaa2fc21f28bd51ae293845ca8bf175425a802707be115496b8bab28be1544a2dc3eb10122034809945aa8bf2ee422a8bc2a8bb12bca0854498b1a43fc523863911f2123c33d8354a82b08ac14a527fa82a1ea2205c03b08153016021848d081912d625a8c0524fe21bc9a6c0271e363a8a93fd34d180b12d401382272892301493f855707d6203440f926f1d1140e685390de980b512410f8027078a049c1608c050aae0fac4048811101a3cc43cf881f24de40e465680e30416414c86f4c05a89212d40138c0507d6203440f926f1d450e461c8826c980b0f1410f812705820da41558c050aa207440e781ff17ce007c05c80bf218a13541c981a8a893089c6d08027096a36a42ab83eb101e212c10f81270582301437785f5083617746d254458baa17d281cc02b21c23f6406c81ef034640e4149479980561e62a1bc6b50c75506e2fb841b08b95046030908fa11e24029e2c551278a3fbaa00c81b103e4fc6798874d24a53f361608fcca7d31e6c3d79252a7c320749c6c80b07d615447894c87841a089c10f802724de207440f87a310161d3403883eb07d2041c2a88473272a4e348704c7f98fe4d7464353d7a74238a29e1ce2b0f5d4eee3d1880b00e20fa4083847321393dbe7b785f89be73f943d18df2a55b163495653af814242fa7e6cfcd26154e96094909ca73b089c6d0509381c6424a60dd33b1bc912d625a8bbb843243ca442c885274112d625a8227043e08345dd8c1b1d120f14149812705824c2c5e98bd706d2007c0d783912749306e1068227004e306c937881d10160fac2a893959e2632a260dc449044e087c2cc8027142a090414b82930c9a0f149378013103a208c40d881f101615c4798874d07d6494c2f7836518352eee25a8da5004e089c10693230aa20fac406881f12022eec3268daca6473c4c6d04bbb841a089c8808da08b1f127c87044b5804e4c8c9a69395269a4c8c25a85990b1e09bc0138bbb0c9a1c6c6568c4312ae4e1637a822b1d112eee25a820d0b1e009c7db83eb177615449c244b58b1e009c991934d096a4e5606c88d1195943d61208292896b08342cc826f004e12d42dc864d1e263a2438d86f5188632b2623c4bd029643d2621cfe50f52212ca0d85f88e37335c6218c471e1a187675f8fe4896b0834137802700c20f7c8808e89272a1bd49ce85810b6a16341ff93af0baa113c2fc909b1f86210c423884d0ab2154c41587ef101a403c1b2861d07d23f9438d871d08d22c2c25a53af95aa11cc87381291c52043448c539d841a4ab63c78ad50aa211cc95653958b32009c66b8c43188e) (ReplayFast.packedGroup 6 0x21bc3c7855121763c8c889911717ce3aac5d191b2974f512c4378eb4974701040ff859521611c6e042809f004e21bc30e817f1b51187643784b51c7517be042809f10de512c1208a151b52097c75a417f80e61e8c40e87a11e62112446890cb02fe4a8204fc0850bd6009c1f2821f044e027c30e87650e3617bc2ab8f4b22f20d1c408880d020e04243cf881f08ce060c02681ef172e3a2c4198df6972f0b04789930b003e06c47bd80be8bdf087c113861d0eca1c6c828821f044e1d9438d80270bde45dc1a3810702123aac4198dfe8bdf17ac94982c117ce2f8c10f806107be15442f782a31e2603bc0ff8107023646cc86d8dff1d560d143d04765804e4bb230ec4b50bd6009c1f28e3b1c66155c7a5926d22f24ec4407880d0836112422281071c7e212c40f8d8b1c72414438f85f508ce058c377851f09ce0b0407783711ef619e4191409f896a09bc0138241142a187438d825f004e027c2ab917927620d1c08381091d5e20cc701409f9d6a240404f881d02721e8c9d090db021237fa38dc0271b4236a42ab8f4b24da45e4407880d0836041c425881f0bea3ff416086ef1b5e0f1c1b9461d9c76362c2ab825f276238fa1cfc53521c90c3e224926c82cb08ac09191451ecd03ce23d84830ac60c64342408581e632b4042830f02ca03cc7d4878f0aa204e42cc826f0e363a2401380730f4e1f143d2874d17a22f54144c10f01b64d148278189005a00bc177839f11f5059610680f3044e3a2410f830f010a0a24a3681648b8304246fd42899e2615448bb8109274237ea0b2c16514be02120b2c08501e60c3c1138e89096a096c75382891d520594750873b0a561c7429e89b482cb2f4c5eb825702c646cc6fd8165054510667ca8070861f03cc142424fa8823c4a079c0f3010a010412790d5004e4994106802719c615448bb8347020e04242f6424f81e612d464a40f3849e1e3c2a8808507ca11545dc80410b820834079933d20a20c3c326858d1cea18ec2e480d3073614447aa86c7091e1a0c173430f81e6414409c80270f1e154499d871b004e01cc3d387c515aa11cc02080691f8a2ee406d852f0316043c08481611c3103ce10680270f1e154c2ac85512676097c013807317721e9c3e287a50e9a1e843db8ad508e62fcc5fa8bf101b614bc9a2904f08ea22e4005802d005e3c4c20c81611d22380c08780f1032203cc09f82ef061e3cea2e0c085049e009c99d84b50b82187238dc20d1e251876828804108aa0f9471f864d0b1a39d431d94650a2238e22e0c027267612d412f8e3e849f0834113821f010a0f9422a8bb900821704127933d20a21874326858d052a39d431d8f5501a60f1c5e283cc8c3b09bc2cc8081049e414409c809f044e3a4413785990102093c8288139013e0834013861c849f0834113802704be093c748861da00e436c08381091c063c4c4198551068e3aba127c0810b3209bc12745c1810a089c10f84b507ca18742e08e3320a2010422a820d1c7e19342c682951cea18ec1e38f548b83083425a80270b81187610684b5004e097c71f85c19c664f84480424f9f5204e404fc02712022074411881f104a202c2b8874d0f8e0fac833802f01b6413c297818f05de07ec3e4883b0fa24bc4a268379049d021604f8cad013e12d40428da50b82009c0158fe50f4a1d3402581ef0f1e15442cc826f0e36187406d88d08c3b2e8c5d3861d1cd11c6e326858d052e0a6c31d85c904561d941c7830507ad17062cc821f044e3a2410682970c9a009c5e88bd51d4e113c9c693e8813f009c04f85c11e36009c106871a8b8331e404fc027013e11242e088d115aa20ae24f88b88b83027c22484b50b32009c93780131036207c0bb8f310e9a2e5c92941778892207440d881f0f463cc43a690db219605dc870409f810a009c04f80730f4e1f143c78551267612d410685c10cae0a5c14d822b073a1d946cd8bf71b851d962c6863b0eca17222e0c09f041a009c03987a3103a1e9c3e284b50b8220ac14b829b04560e747fe8e9317ef043c297901a905701cc3d1881d0c9a119c2998c1a8b833fbc6ce409f844e087c25a8027041a0a5c32b864d0b8236bc6d08dad0a6624049fa881d08e6202c04f4285896a38da065c52f117102161428cad050a032c1208da5005620ac7f287a10f4a3cc43a6906b010a113c2268139096a009c6c987ff1d4120ae06582850513087c11390eb078e3a22142c0cb096a0a141448449105622e42978c9495f314bc651482b843e089c87583c719510a2625a8657004e31dc57d8af9041a0a2499d878f00e632142a887a304ba09642c6881d0b921b1c22992a905ce30146404289843e089c87583c718f90a16065820d0482285432b82850f1e154490d828904ba09642c685c90d8e3b82144ca151dbd0a1610f822721d60f1c6d040cb851232b414480cb0482083463f864d050a2fdc4ab42898512009c62142898482285414445c1896a362a144c82b04821702065c289019632b463fc20d048212d40138c7f190e00ac4688fe501b21e843d28f310e9a41ac22792ad1b27419c7344c87896a009c6c98dd30f1e01cc29880db0aa21e9c78987c51d120ea4087819098ff083412084b5004e087c113829d1d120e2c9698da517ee0964229858d17a62f5c71b80db05ce36c4602930497ef36940138bf70aa2)) (q (ReplayFast.packedGroup 6 0x36b45c68dae8433005c1929293002e021401383670432043c77080710f464edc7524219810a087c1c882190ae63a9471e84490ded15ce042857322b238f22b9c085004e15442dc83eb212620347d68e66872308646cc8b6d16de038c84991590b720e421b3c3671dc2021401380710f421e94798874d1d4a32cc5f48bed1f950d9e00b8085021a36ac0428cb3010a01b40158ea5210a11249d08f7b24dd0a1608393548437028408980b88307202c621401783060a1445d80171d1a40d4751802706ce087c013904f0aa24f2200bc085004e005c744821b06ce194c10f802707be10f42b98df7021221d48bb807108e615443d19233103a4a8c2724573887a194c10f84bd2742455c1c985730aa20fac406881f2542147c2998bad09d115ce42a860e8437009c10d8367820e2fe210dc02704362fd470b421b982a305c22481752742455c1c9852f119611cca03901f02e2039c01b821a802f086410f83df175e194c2b9810710ea45dc23985510c1e1c341b38c53017a005c628c41300b915ce2b98c5098a7241c20985d098a3194c10f861d0e2a10f4332855f0ad60a846008353086613ac23d8bd706c52fe612780708ae7009c10f857297ef0d4405f4baf826a02147528027175e2fd60848bf4975f11240ba93b5010a009c40e881b10163cc41f48473280e380405093a122ae02fc09c831506a2021c0b884e70a12141c0148ba18826101a45dc28503062eec74688bb1d452e7e071803b00ad22ee81a8e3b043e009c09380e3078a06b428f92a1103a202c1f58551209d1bde01380e3052e015c120802901124eec3d745738ca6187437b85510a3e0fac45d92a0850b0a146d485731b410a160c182851b512c065fc83ea850b087c0428219050a363c5af8dc116ba038c329839180ae429c14e4285810a087c10c8dab0ca62c046c5418383060e441428ea317ee2e7c65842859b52060e1c881831d12087c0138da1050a194c5d0917700e215443d1860f103a4a842998bad8e163a4a5d0cca9173f1124013817702f6117a142ce89010a1d946624183843e0214013820d18fa3c4c2a8856f07d6203440f818322ee041c1428cd519d214cc9504183804e0834789855107d6203440f8811201e15bc16081c9003a006400f808519062dbc6e890db1bc6041c08492d3053a0a5c05c8d85076a0294923417b82f6060c3cc4573843e02146d5857322ee154430e45738ca6087c0848b5516ae35ec30e8715087a19942b591b927350e461c88e8d07223a2410f8085004e08342b98d8f1caa32645cf8ba10892194c9f48297175a1e8c12083e900e24a1c239810701b244da2b9c20d043e2ec42b78653054a3c7c094821f0ade072c0d8801d0ae648cc8a281d118fe486c5d74bb1810a3a3a5d7d21706c6452423d8471287a17425d6c80910223cc43cf8fe08723087c01382c107222ec46cb8e65193e2ebc5d6844927d21e8c405807107d6041c2a880ee97630b0410f8085024e304438a8bb09767009c14281ef15992ec610f802719c231446298f051bba03bc224855123ae4fa21c8c2c1043e0214013820d03a215442b783eb101220444068f310f3e207c8318391176632847338bb11f9711249294391858208340e481af024e44047e583c506d219341c85063841a02146cc8dd11bc644027b2d0e108924a8404380d90a3e3d92827c715087a40c4079842f08e64f2c9fa5035810a3aca818c715087a18527f0cacd23be41aa7dac80d1f5b207c9374de38c9a24046f14f7b8272483a78fc653107d3b860428daa9ceb3cc48354bf19f4e380230ec65327a103ce38a8b92810b02141028e7517e203cc013861d1dc23a2408780770f4a20347da83ea9dc3187473a802700e61e8c40e8bf110de3b7e9da8da880bf016c8c9805e8c3b39d45f8861c9ceb03cc04282271d1208141138bf101e6009c76f88bb1ce93b7e113926f1b4139d693d8e8c9cd331fc14b829d07160f3495c4df3a83621145c6429b85ce096414d8ddf871e18fa621c3eb07d21544239913484b30964621421b88a2086a6e9c13901f9364e0138073049f1e8c9db40f3810a082c079824e99c7046c86e4c878d6e1acc2e74c7f85520ab40e44c7d878e43aa079c085040a03ca60dc0df21f503ce042820b043e17ac1f28f130aa2306c8bb80f3020e2e5a079c0850416087c98580271e2615441f5880d103e0ab400f82c126060c948bb8107021202e415c80f301be4ed45eb8dfb05ce0c548ab4c4384ba0b9a60dc027010a082c789855107d6203440f84b51b1649bc71b4bf7804e2fd66ef807097e32eec0424bd5844e32a25e8c14901d52e9e1f583e90aa211cc4e7c22b058204d48d5471b814e1a122f7c8cf06c21a6c275403da81e006401e90308bdb4e848ab918304c10a261549446850b009c78982c12616154400f83eb0172204406c879f21c103ce1068b5716aa36846bd932322ae03cc4e7409fa0d201c2042c09f195a0a247a588110f3e027c04285eb07ca45e44378107043e089c744828502122e5c0f7804d01b209ac6fd4289813e0214751409f810a027c25a80271962155c93d880d103e49bc64a834722f2041c08485ed18f1027e042809f0bde1c6c5d3886f004e01cc3d3861d17a21f143d2874d045609bc5f28be11d1a414409c828897a3009c03987a3103a187495487a50e9a) (ReplayFast.packedGroup 6 0xb046e0856308f61c4c1b983bf19bd05965dc826b13063e140b245c18046170481c5069a3660252831cfa90272412a827c00d20cd170603480411f8a2ee410284811dbe1702717c5f70bea089c3778e2f1d11327e25b853509c61c2464f45c1a09e213480785c100e1413e86b8551086e12042ea94450bee1bbc1138e89026a13ac25c84bb232d40e60428e94a06b1e243c286c70e5e0b9a815c8391e4e008416d943920a13f8611593ea9f5b3eb45624fcb8b02167c9c4840c9f5b123c33d92129f074bbc41188250f8e15c40c590f128993dee88c84ea9ecb152c2cb4f1f8aea3e0a0b2c04108aa08ac43d840d0b5a0592770c08519913b7e05093a1023a46a480f4e7380464cea72ac119221938be09a84ea9c2f15448544df18ad649da6f1c5d51202504440e84ab030a4b8c2754ddda43645826e0c22b041a0b046e04dd1885213aa6e0c0bf003e4c2a6c9c20d0aea3c4a410c759105a20825fac4592226072c82a9145035e2fd48da4d858e9a4d120b2c4bd041a45140e890550246059408190b104ae0d2c2d8829499c3058c04d41658546422c0b24cdf88b2476a662c655190532c638a8b928fcf10dc85c92a50aa215a42fa90890fcd0b1621e82c4994b15449714c9f8dba1a12641c70b0c1d31f61028c6098a745848184c47821201c4621c7a3103a4aa260bc8430bed3056215842122b5304633d87168ae71e8c2b94bf9908a46f25fac06904b6491a5f6cb29164a0b9a5e8c447088a35aa5d9cd4f021634925c9c0270f46202c03883eb07d2041c5c942c58e2a0b12563c507091d1c4e3828712920b19dc4824ac3824e0b041b44a5d88f6028c05d478d85821e324e7cac71586167c52e4811887a40aa37bcf311036118214fc3dd039503be0778ee1053e021456a847310221bdc0138f1b1ccd204610593a49013518c70b810f1be10a7e0778ee1010a0a7c659479f8252311a3b2d1eb0205074e10481ff05cd060e0a7831528b103be0778ee1002e166404280270306074c03887a3103a2fd475241d3843e082c63f83e5020e2fb4a31879f182e385c8ab93a107260c7433786790afe444c9b29055035e0b9c06f90de830703bc7708183010a32cc01380710f4a1d34042802b20ce38f20c1c0170b32087c77080ef03a602140c18ca1021e33120c1c08501de518c0838ee1043e060c3b2479f821e38f23b2ce89021e399a0c1c02b004e11243b28df1274204e494a8799010e07bc06c81830f5d1e361f583e90aa211cc8d541d38582021401383e5026a2e9c5cb881103de0824807879f159a01c4650810919224e845e8826a81df315400b8ee101de021475240ef825216641f28417122a16641f28417010a32cc0948449043e1e340428027005603bc2a883eb101220340e98f31103e0f44043846502723a4c9d0810d1c5d03be094821f0b3203bc17f899d132e1684989478d8b320f940938bed0f1a049c0428027174e20443cf8bb319a91e361f28599024e2fb4608870f08920f140938085004e1e342a883eb101a074c40f846519d11e3616080ef139e33a4239878c97eb0214950852f1c792fb61058b9697d3203440f8fee975f0fac1f48b938aa211cc5c941e7a48e079c1734bad8e1614ec1ae4b6f852a17be16785ee92af10f43078c01050a13a22a0c957051e26120e9c02b101220444068f310f3e207c7b2401783a6005c9a68540920f08cc07941d39776074a468c90726da06b22f7c2cd04d9074e2a081d3002e009c2f7916516de32b401388d101b638da5b7c653089222e456a851f08e60d74385844911720864297852d194917be00b802722ca005c0e98b6f0ca6009c45d8bad1d122ebc3d2880d07d211cc10685ee975f009c7f28077021a323a2f7c653243604a42f785c90ba2162c1ff83fd17a62ebc218842f22792ebe21e918709d61c0c8c04bad83a6194c0949217002e150421e8ad508e6243c22488b915aa009ca32849f0a5a234466f4b6f887a194c11981350e2a30049c584ea96d30b8c13645418a8236a2487c4b702524e9a45dc43d22ae4e841c98aed063a21542f1860c8a8336942a0801728c115066c5801703a615046d245ef8ca604a490b843d226e039448392150bdd1506106854090eb10bc2754541804e01cc3d2880d07d615443298129242e519456a847310ea03942a085371b4d150690d843d0a8121d60948ad508e644da3c5c4471bb115061ae90b309ca233c218842f096e17245b4858b2279074e00b81d30a822eec042878b1e0920ae07190388f172eec042844928ca364c45c8ad51e1e39cc28f849f093a11cc1a180e3121e4db485546f79b263a922a0c1d3010a2eec6ee41d3802e3b840e98391810a32ca0e9c085004e0f7c030826f11a23f9401580d90f421e9456a874d101a11cc56683eb05ea1a4c0e9878b013a02ec06d81291c79074e0e985410ab50a7e0138fe50f46207456a88d1093e4a84752421995aa009c46884491055005e00b839104320a7c10f802722ee01c42a887a322b220747518edf1c750a7e087820b173e38ea10cc6f70722086400b829f021e21d214fc21f053e009c03887a10f4a3cc43a68cb11d462f947e548758722005c0868e3b020e2f9c5f18c471bfd1bde1c88da88ae720749574391843e0864329820d0ade31fc90c82971e3e486c0e5838b003a06bc8a1826c86cf))) (q (q (ReplayFast.packedGroup 6 0x17ac54a832506d6170439f870d0c8e0aac154897d12e225a44e0837f0daa1a446d945c1820a09bc16a82cb0b812fd6820818c8b830f6c54a82ab05521c542e0436b952a1c541b582d705aa19d45fa436b952a2c5415582a906d601d4083823906e10dae54a810504822c5415582a90f521f7c13e839d04720daa646c2392691322e013917700e6041c9304a95820a09bc16a82cb07a62e546458bc5074a2a5430489889917041458a8b9504de0b5416583d3178a0e944aa4b158cea041458a8b31982e08845e24b158cea0b5c16a82cb05b22fb4082826f043e2c5408382ad05522cc45e5802724961e944068c8c966308e466b467598fe19d258ac2d505960aac154836906e21c341ed46758cea2f2c7b98b03004a04141378003172a4bb45aa4a9585560aa44b6c96d12ea0cbc4c647d786720cac54a46818476335a33ac4811661093e3408675055a0aa411687d7162a15fc0e74105966a2e54127810498ff019c55b4105820a2d5258ac22d18fd2c1e01187bc820b11246458105027a04249da8afd903a496c40d48e38892060408380750f423cc4043813919bd04166458cbf020a330457e4105997e322c0c08b070f423cc4082417f804605fa082c10716060aac157802b11c6462c09c8104960f041c86d8075162a046c1138b069a17043c03a4cdf85560abca284cbf99be2dea082c10509862f6a645cf69182d093e5ca8b3517820b5c16a82cb05b232fc6858bed16aa04246c98c8b043e093c03a42a1826a0a826c9c109027a238c581418185aa0b6415582af01fa47ac0c04d4d845e322a685c2ab22ae2dea66fc06b156d335e15682a90af6073a660c02325d932fe11a8bc0993f04f40c54c7f841a31fa647c2ad0552470a646c3eb0aa2073a645c20b18fd0a8638a82a098fb10f48b94c1785ae0b545fac2cb05b22fb204fc02325aa0424005809e966b01a415682af26652cc60999284956f00ec7e2487b82461172424c5b50819170609a836c8ad714bc4c3445d897a06021f7c0bb05fa02fa09fc43d22be1c44307413b8ad60d8a055c13f18fa01a402083ef0276117409f80ab1f8a11545dc84470baa17ac30c848121ae10dc25b90852346154456284610a8e207464f81850cb217d48de86ef043e138c2e0840d28463ea22e0cf270b5e20e414a82cf05b60f5a055c04108aa111c2f58619040a01a49fb841710f6102498b858108c22074411880b0ae2513412090510a0e21242e0852f01b63e0c55b89090216196405592811a9521266858f4b1a2104fe22e83ef027e01a40208fc508aa2ee422385d5040a120486b8437096e42142a88461103a1e8c0c291bd0bea089c37784eb020e436c654413f827e08140428caa83af118408481d6827f021422393f7027e118222ec13b07de111c2ea8205166a2cc4297884908ba206c6358619090240ac76f8c6518ba042c81c484982760fbc59a8b31040a2122177c04108aa01a417748498c3212048158edf0baa14bc977881d030a435c2a885f50dde46f421b8481104a1f1c40d806900823f145dc90b90ad2422427581071a0a40e46a680db10912cd61028b31166a18649cc881d030a206c2ea848121ae40ac76f8551237a089c6608c8b021240e259acb3516612e1e24780d31f512cd601184470902435c21b855108c2207440f87a30e9a436c083904f1bc52cc630c8205068b010422a8069082e0bbe43d9317230905963f4840c827f20743d190db021237e209dd0d107de05941a28c7d088e4fdc2e08b3516622ccc685852f01b6117c40e881f104a06143a687c7009a2fd409d810b170d04ee0c581911f0604fc09d82ef25ee07641644bf58a5e4fdc6858b330baa46f42fa8849170f337c6a5484982160cf40c845c1a7ee111c0128461103a209440587c70a5e036c5d38d051f5204e40c5810b1a5d0d161f7816518fa0fbc0b28344801300240069266868b2404698881d101601045dc806925ce11cc7e281611a0a0f7c40d85d500ca0d1469a416582ca170410293f7273220743d18849010a2c2466f48499092043c0848c8a8b8317049838085120220743d190db02122e1c66f45c1810a1702416c2270f7917069fb8901103a1e8c86d810f0212384a0b2c5c117ea4e6440d806100820814034882d000e009c9338fc5199612bc0b28c8c905b4e6440e87a300e20424042882c97eb17049cc881d0f460814424810f010a32fa424d24b00ea089c65f45c1888e02142e08461103a1e8c86d8109105b01040348fc502ca37e22e0c085088e118440e87a321b6043c74343ef8c3208142e08c69161a20b442480851992364c11583ee909320b430c820517ea364c815482d88aa2ee42ea820500d23a2460b80851992323c6698b0d0902435c21b84b7234615445628e2f0a8e212464f882d19ae14c41d486f50d7a1d62647c205010a43446644c17844e043c2ea820519a22fd424090d70aa23b7c6479039182d2fd61028ee087df010422a906926164c5c1ee840d20d24c2c160845517720814034848d09122fd42be84c107e20fbc84386dd086a03ac37483bf1fc141a60208455177207fc1049068a10b120486b8437026a12dc8d18ac509d6151c389502b80821154034848121ae04d44ec840d07ba40aa81cc7b72876003c8ce431981420c649fc45c18b8234ca66fc13500822ee41068f130456) (ReplayFast.packedGroup 6 0x109c2168599016a0bf415482c314121394275877525721c5c16d86790536165a504c0e3082d22de46285a1116d27ae55f885f90be26622ceca390b3a27aa3b2c76501f9251e51a8a09066627d20f2c1e5128d277e5328ae515c5252e17e82a900864e424a3c1eb27210e164a389990b3e285c5468acb156a29fc56483850c361a3c4ef49479296251c52889e314c2298c52783850c361a244efc341106d131e42e82fd07120c7448280b1098e3e0407d8636898f0e2426390dd1f01131e21484c693bb0e2418e49db93b6277451084f91459277627b84f51449276e4ee89db09e6277a8d5c03f04ae024a6accd59044608946a541df83be08841138ed083bf350c1118d6883b70bf415482e703be076c9c8519383be464a7f0c147240d016e7f0805a82ef008c0bb51a98bce10d25fccbf9120123a622884b7087e019c09990d7090223a4272942d0a6a1b7484851a7827a493a573c14715cd131e21184c6a34750e48bf519d802e353a8b1c02522c63f928cac145226d464e0ed80208a93152401046e38dc61cd28c5c13501e52efe21e84b70e1638bc2748473177d3d1e034845b1e8d2b860428e8694cf10949164a6595c229942cd8a6695c316842cf8ae08d5b1ab46c744c79f020c7405084c7231d43be01290eea2e7471c8ca4fe7830a17ea623c5fd08692efe083886a95d710e49ba4ae78a42481a3fac1090fe92a5e000926c9527009c6234a87a4ce3f9a3fac8630f424afa188c7f506212a0e1c683d495032fe49774a45a0762efa37fd28f25cd1bf60ea827103f5198e37e86630dfd0bee15482fb05cd0cfe19f83331525290e3a48a68948329045408a4309f22a1a520ca83148213cc5224a8389ea13dc541432986520cf419b8a9693a72bac57389d31565442e16782e101d5016e01d84112216016c7c285af081545be8c5920b25510176208803b00b929d653a916e95d71c64575504f887a413a30ec2330c392cb603591be900b2ee4596437786ee20127e0c44f1f81306629b91728f97159c60c45b7860a16da1c0c0a10f95093e7b9824e86230e041884733897e468a316d1390c59056e0ad8732854b08bc1524ba5820a2e9261dc285187520be225882e89a7134c9bc518f80d6469a443c787110d461622592fa8d4310bc35051838dc610d28c0cf95249545e611693d49f2f3e5c86d4bfd806a2ff2873c4bd09024e847bf81998332439a8b9c4b715811fbe22680631e621fbc006918a9c0f381c1028d7ea2df3e3c7475169842643ca8b3cf731629157e0fc92bc8277157c09d4c198362164c60c515f8caa1c2c600904ea2b7092491f50e188c24804870472d881e1cb28acc2251e35450e215860ca2833d5c9bd83faa26f113c8e851359f4e1e6288dd18f2741444e35e8e92a203291c88c50f1a74245bc8ab50eb889249b4000923ea1cb0b3413250b18aae34da854c20501dd429e00c805a9b0b1b6413341ab87160e5c0d54aeb95ce2bac4e9c74913a52bae3a08ab093a71d3c575468385b21a0c247487f93a621fa3ecc7d901111ec66c287b0a12718c40f48f648633131c18c506b814245fa5fbcbf72735413e385916691d3427c474860b09d5411e60084e8a0830094976503988ae190c31e872b0cc106261d28188a057130c0359396a04312dc8104fffa4222b127f0c451007610242d7805a9d7f1e8479890f91d7d3e0e0a892569dc314e48724edfa08e2efa386c70d24f1143628694269c5f10f49684bf7826a02845fb91569bc7081400b45b78ef216dc3654dd383424ae41ec838b052d36ce2db8f568193031c06480949b271d044c64c198bc2153a5dfc43724711b667ad839701290c4636c831096f715ec0e54b5d887a1c2c93c4b2d88aa2efa54ac02b23b919f634d83608ceb1044975411396aa49bc40e881b1e62112408282ab055e19d45bd806b1f8a00a40898dd3010d19d63d18285020a2a945e2812715291106020845508110a16142867517950da6224906a850b2fac2208369178a2fac2208285165a009c0828b5d00e21e8c21e881d120244545f94369820a049c1b4428597d6110433e8285165919f65f58441045e04145f5844106d215445968027020a0fac8bb880d103e19f45aec10d197e2dea33ec10512023064937867d16b90da615582a9078a08cc1b44b4f88ae408a596cb2522e204122b9c22f041a15bc0e84441969e2fac2b984410ade2f8a2b9d40f03de2c0c01293130ae5110616b82cb0b320874a078b3505ae0b2c2cc821d055a0aac15484410392087c11c86070c1625c44be89c1065e2cb48518b5c99bf07e49894441855a0aa411d81c886d708e41b5412b8256110266bc901241643e265fc11708b92db62ef843d24712d3e0828b4d85520abc071812901712c561028002952b0aac15483c504560da2471c2a9055e4a4233acbeb11c615b416b82cb19ae19d4117821c929f041c7a248e38822227455b4675855a0aa42bd81cc8ae72cd45aa436b85560aa438a812f06e1041659a867505ae0b5416582d917da0dac0828573169e2db411288e3103a1e8c03a925d020e06045a648e38ae640145a7457388922e542b98105172a0dac5f5822500e6497400088e316f5170640e881b0f463cc47ff437fa47e000478d436b820a2c5454a836b06fe170465f8239129d32fe5f9824916a917061b58a5e86ff)) (q (ReplayFast.packedGroup 6 0x2d42a086a702dd1506024816500be02d43b292a51411059628e8107016a0bf42a086530cae02a40b281a10772139c35187170c6e24120b2c107051e1504106805f0b72195c39086530b6202d495c838f0eda139c85986a30e2e415433d84bb0a3205923b6c20d05fa43cc03745cd821e04346f5454185fa08343b681bf0d4e231c2a08677015215bc28e810700be02d4273871707a217348cf492990122992463c20d0eda06fc147851d052e0e2c4a5476d851e0aa490d876d0b92072c8a481af07991db6463828f820e017c05a828d051e1db40d083b9038e139c86b8a0926da486c99082888edb147402f82fd03764e442e6c05301d5150628e805f05fa25849c8451d820e017c02484c7016a01a400d842d00ce01ac21384310a82070414785cd034203f43b284eb0eda1dd40e392b90a7a17241c783ff0a3917362188427020e02d427245418862109c08380b509d60bf405a805f0862109c0358067009215040d0806f0eea1d9402a93670b72374a2a0c10709c9017e263805f016217341ce89150a820cc44bb48e792520cc449548d992b60cc44bc487597ce0a222e6c5cd03420f447498e890a5a26522e6c5cd098e017c14580b1221a0a440248e8910ea195c329864d0aea1c847498e8f1bd2236468e8d091aa214cc0558cf5241a43cc63248d995c23a3a43ad10d1e423b6452f919c8b9b017c14782910092072c0d790a70b9a26e414445cd8d661adc2e68c1290bf109443a45cf93e228141998a1e81db3434744405f8586017c1e891490b9e068402480b5055203b4117945710221c0c25c923317ce4bf2076c2fd00be0f448a485cf098e02c40cb8de9221a06841dc8049016a515c7908717120a46ac07685d1802e3a62076c0ed1a21017e17e805f01d5173e10685d10b9e071c463450b936a269427c893080bf0124058910d016a017c790850b1d31017e17e885f0416017c2e788c783fe0a5a42fc36126da1dec273405f8416321c15481c700be17441dd83608ecb1d945d98d108ecb1d9470a810f1bdd1d9608681091ca519b670f8ed9021a355a302c6b30d6a1dfa285cde31a6d0e161138e9a860f0c1c31f40498b320bfc024429b9432280c19989ee842b16542ef8453128618fa0f2ca3b1f5627a207ec38d0cd9012605a885f01fa1a9c058829b009207940b7c4e702de19e425d860509c907ae28588d911ce0cc446341e581620a6c05a821510bd012605884c70eca217c147804903ca02d44bd871903d6257439f8773070926e61dc92b683d702d414d80fd03d602a405889b892f70a6c07e80b10152131c42f828f0092079405a897b03d626e68cf89ad884e10c427241eb8d6e07ac14483b900764ada4bdc9a10ed225764bd89ad12ba278c2cf8a12935b2a8c2cf8a5292f7293c2cf8a7a92bb0cc4889429b81fa0bf442f895d05352586029806e92bb068401d80ea85371df40d092b9071e1c8417e80a90162166405a80eb1e6a14f425b8451233e1474213843307fe13ac301829a81fb131c42f828f0092079407e8599016a0aa44549055228a02c416181cb28a606bc4a189bb12ba06843be92b90e4209b479a92b692bb26b44bd874712ba127450d495d851e0854749833112b9250e35a838f0511217e3b281e5052e03f40e389b68ecb01240f2828b03fe25242cf89bc83ff0e2c35b81e905110126263897f03fe01244b0466d8eca05a2024c0fd137202a4336804900a62672336c8b1233d01264ce80b100922482037c1a101d5012617e80fd016226e405481bf221a03641988bc71a5e32a403788b1233e00a4024879b10160fac7438a210772252a0ffc1e501fa06ec0e3828f1152289493441e5838a0a444db80fd898e02d417e82a90aa203f4148828d041607fc0f281a10772065c0ce83d103c20bec4828b4706aa217c35c866d1286166c56b849d15a5250e2cc841714a2448438b41e581fa082c8be40fd85fa07944a180fd14431044075429b85160e3c1dd8a2081fb250c14d855101fa06ec1478a2593be100c9c840fd8aa2451482a894303ca0a6c2cc80b50552514c07e82c3144a1df495c838f0e4209b2512c1cb035e277c35b8e6884db0a2c3be92b90a7a0b7c844873308a20d8c28e865907fe4a6a07ec551039606bc4a181e50536131c136872125720b7c1c7838b1cd202c42a8905501264514a2981cb016a0aa488680fd145a50345124a2d8b320f741ff8649145a298469885571d1e2996689810b1a4d298628b80ef101229845208a63844e3a1a530ce8b021e396a516c51713b628b40778e96945b35542ab8d68944b16648598a672112139421e8a218c861962136c551016a0aa41e686b713be02c410ac77309cd079614d8551077207941478a2083cb289421081970772154417e82a920aa025410a81e5279e241210ac9df052e1adc0f4825904d907962a8905507720a6c14582150d720a240f28f8c842b2894210855120aa4514211829b016a0aa423882c328a608543424a25853615445168a2494a32714528897f1362271c19a87431d25294628b89db13f228341998e8a928726742d089429473278c2d08a16946b1ae410a4a2d851e415405a83fb077216640719391082e06bc14486b714b128961dc829b0aa228864ef86b703ca0a2214dc551016a007421381cb07f608bc147926913be1adc05884330862) (q (ReplayFast.packedGroup 6 0x4c242078b09166630846188fef06ea3f921ddc10517a50d864b9832713010cce20790ff084a179c1fa83f708d61582188c02500561124230923f02de4c4c40d81d505ea3cc437e80870f920c1e1c180c30fd50bf62bb917285ef00ac87e429b936226cc3a089b4851739e41128d30842b009c7db83ec8403217c9a441ff87160a2c1ed41e5871e0d520dbcd6d044a3c52049c38d0716024a0b7c44921c105960018ec481d704f457e409188660082029c201279d0126160804880a30b8c42b404985fa012402882db07a606740d080b5035e02a4022805280df382c0868f691a85014e4d6802080a3014c2cc82ff00a602c4054816f00920144075842700de467c248406f82de02a405880530092014403780fd08060eea037c2fd016a131c0b780a90162014c037804900a202440e3816512c2139a0b2c9e3053627fc4f782711ced01462cc8f7900a201540db88bd004103f607e859d146503f607e89e50b36279a07ec59f0b4228ba075c0b100de02d402484f300de014c2cc80b102de024405a82fd03ca03f435381bf038e151441c88c3247a03ac9c8857f12c20fd207ec16f0162014c10a926903ca02d41fd806f00a61664054816505be02444a18049016a0bf407e896103fd085645b88a883ff0b0c154939107ba0ffc1fe830681fb1dfc50483d880df05bc058806f123d03ae2cc8943037e07140f285450b2e08547c8845301fa18fc9c8842508060fd2037c04900a61664058816f0ee60f6403786030cc101be05a859905fa038c10e83bb082e4ddc330405385fa014c351806f0ede0d82049c035012501be024805301d601bc058816f016a246c24e891681d706843ba83d880df05bc058892080a7014c0b7806f03fe03ac05a81bb016203f401d939081d702c405a816f02ca0bf407583bd092d014e17e806f016205bc0b282df05521a740dd83611f9203ac029888b2721014e029891483ff02c40b780490846247a037c4c702de07fc0588049128601bc17b80b506220ccc279c42309cd0cce51e833314150c460b780b112250bde2a880b505ee13cc4fd89f113fa27b44fc86d50e820c444388f2a89e713dc30784f509e513de73b90831d1d13d63288e8c89e73a4c49189250e82248217bce770aa20bf434e891321063a3c307877906c101be0ff80b102de02444a18049098e01bc73b82f70d3a13d42db84f313ed13d650089f504e23a3451885c313c90bde73b80b5123a071417b84f3a1063a3c2b78e8c85ef27ec4f889fd13da27e44f0868f0e820c4443482f680df02c40b78165098e02d44a385cf09ea06841de806f2292127427944f5837e131c0b780b103d60bf4075939100a60a6a279ca0d147e0ccc4fc41ff82de012405a81ff07b206840ce8497922e452495a41ff82de125c05480b103fe245224bc2fd0552059416f8fc901d501be503806f1455124648e89210b4224420ffc06700a607fc010442383421a7a1ddca39142105be0b2838d098e041c6f4816f03420a24083843f1ee909b62108dd082df041c0b2838d098e05bc6f4826d05130a24147c28f0216043468c428f9a0a043c6f342899a5e37dc0848e32850724a4747426d82de019c8be803b2722041c0ffc1bb00f105be26380491286059416f838d077a05ba0edc421084614620cbc50b03b624e4279892e82df452408380b505523da427390b30d46400c0b781bb0362422440887170cf61fa40cb850b11b23a2a0cbc19703db3a4c74585271d11065e0f688e682df041c05a90b32006139c3518f69229205bc0cb8811047e1c5c473867b11b21fa40f6c1db03be125a0edc4f509ee26aa0cbc107016a139c3518a6722920aa421886df097242249c8871725fa153c2018995132212744ce416f9d263a2c29180b509ce065c33d816e832f1a8c05a8717102212e40b7c7e90a15059617e804907a60a242638197033a37a40d086b30d720f544a180b502ca05bc7b484e70e162cbc11f8a75092d05be5be8b47021a05bc35c8f6909ce1c2c5a28b2b047e088c520416f9ed22cf20b2cb470d720592048c943009202d417e838b03fe46c41e981a1033a05bc13282670122139c53387730c7105be17e804907160f4c0cb82652336099a0b2c9db17bd03f614188c480df0ccc4f9405f808a114c72b404982ca02c4024914900de017c490406f8162059405a891680bf127402f81650162246a02fc04922921c8417e80b502ca02c416180a900be0aa40d0806f12c24ae402a838f1116514c9c880fd21e609b2024c2fd02ca02c4054805f07a203ac02a805302de01243be80fd1186008207ec0b5037606bc73486b9123101260ed82fd016a0594058805f07a203ac02984c70152081407e80550776012415482832722467c0d78943079a1ae45a389db10ea195c0f64283917e127446041db80be0bf41e880eb00aa014c0b780b502ca02c40ed828282df0aa435982ff0b7a0f342da81af02de4f3a141c2a9143a23145149391092206bc51186b90799076e02f82fd07a203ac0298055077602a405881650092131c3bd877d0eea23145068a3f2722467c0dd89f903b60ccc90d8c1283db486c625416f850607b20b2c165098e455a0b2c28f020e01e40b2828f0a3a01243b283b9015205bc0ed8c13171e04345a041db85fa0a240ed8bb5052d05be02481650eca06841e8810700be) (ReplayFast.packedGroup 6 0x354a4f9c2d305be0f4a3c0c6b30d6a1e02415ce7b04923692176c2d105c208720fec2ed03f9144e2178512898f131c41548e785b227ca3bac12f11cd1a0629a8774847b1a0411e433f867a0cfa500c02707d5158e2b1914a93ff15d49674045808a4cfa182c69706091de623687788b73114c2dc49fd80463afa4fdc787206927e6228908493eb114ca24403f89724f9a01ec03f007927ce1688c048d43109435049f1887a457a055c17501551e7e65f879e8dc3353486446a3828e379a1a5c38905f20d2c1ea43518d461b841a8871693df0e2c6ef43859a620e14743428b85163a6a4f6c19d00ad248e6d189231cf127a64f48ebd075e393a4f4c3a70752390a4f3c285184127961678f6a81ab0bac06a429185220c040ff864293c7008c6d849e1802e3bda4edc10f0f5526ee2a893c68b6707e42d949b9898246a24d9c1bb004126c61688fba935700ec5d049a580d612f463e49818ce630424bdc53721550abe157918892e7138c05b84e8855f0abc05392fc92c340ac247476f888a51aa182c76f0609257674982211d09253e6db80171b9125361ee88390399013e112804f049200047a8494b881e43fa4a3c38d032a0f4a148c301052221e2331c20f003e42f2159c66324d60aca4a1c0d3158d25060ce9018851b0c0414683d2927f0c2430747ab8f5601d249ec0430819026e8cc809a9277006c05c435985f20d641ea40dd81ba0122497c63903d218fa495c5df0c8a18e2494c47b090640fa492c6511905248e1248e9c89ef13dc53a82231a59248686b8f7f123b42e4804491b804e4b82100c7150401246611c8c52922f435c34e857c922712ec36e84ea84034d242f3820090330b04a15881892232b6c56e874f1555239e29d9356917f413c32888be91b3148446048c7888a149c46048c5844a1ef2461cf5726f64a92460c6cd25c122fe6f89216842b11cc10a48b788f222a6844925e8a9f1ae435b8404895311cc254447fa5c23ccc79f43f3886e12e425d856107e611fc214842f2112162c2a78019081121d610f8b928b27164c9584871a11211e481d8ac490d30b44166817090af1c54100484d886e12045fb484785f20c040e64843804a4f1a40cc23926e11fae36e8ffa8fb30b6c166821c8ef7009c38a93490c1a087c8b247798a1e4b723bac4b726d11db6000920e8eb708948de8843109a3cc48078f3f00024b82390c03b18a11bf68a292568dbf048c90f468f844a1a3c71e469d81461a72353c48908191a7e5dc8b508d3b04d4160847b017d1a3e34785510af638d471b802727620fac71f880d103e118493784451b1638e40348b6c8d1f088410f8e33026a40c45cc8b950bce03ca33ed25902e1179e21791872371173e5c9881c8b8b14d45df45c38db205b22dec02b21dd16ee35e8a688b7301142ca8408899f116c26745b78aa244a22d9c02b159a1eb479f4415882a3c7a2cfc3c70f01133e26b84cf09c21e722cec5df0c921992269c47f09a5166e35e8a1685fb10e49bb873305f9165e20b92ba8aff115c323902289b313649c745418eb648ea182c3050d951476182877b0cf9142e1c79072856b0b04a1740d58d220ce415940cf81aa033a062c0c5009107f634a82b503f913d63718fa10c2508f68ba843f0af6448490884e126f904de11e81370e2a411a24ec449088e33fa10ac551042912462ea844f10310eee5a683ba8553053483a424f8b025132089cbc1166a12741548bd2809712440898bc1049e012c1128bea849f0b5c16a82cb05b2093c61d84f317da012c111821f17a62f14986810489e7044c5e0424f9ee62c92089cbd305ae0b5416582d9049e2fb459a8112885b010422a904885ef116429b815920050ab622a8041257616c4206404b966a012a155cf891fc908de3a489a080972f4c7b482ab00960a1408282d705aa0b2c16c8237096a2fb2155c04b02260aa60829095164908de0898b32809f092422787d880972f4c17b81ef046e0a142f5865d0cb616cc2dd85c50426110414285eb020a0aa41578b03009610b47fc9117047e0ab409380b90556036437785f9009e211a216cbff185e2d8c223824900561f62025c025009600a4204842d1f89012e02593130e9a404c5b844978a7e20f441a855c85ef2f4c0828129020a0aa415792911ed208dc14285eb0cb6041426382a9055e02e4a0780d90aa202fc23982f715e62b5458442f7850a17ac279849705ee2cca279cad51ce630ba263c2a9055e3d12155c2ab05520f241b64497991e2c6c0018b32855b17545f94237892208dc1278496846f0ab45f184c71606125c26382ad1782198416582d7043a0aac15481f9127624f449f84f3046e3a24193832f12821dcc4a644f3820a4254a0444c798fe125e59a8b5517a6125c60b926f020a0aa4157881d0f46253c03a449785ae0b5416582d917da100c5e982ad098e0b2c16b826f043a2c0c86380230f521ef424b884b2391131e5e08b25166a12760898bd2892f1544a0744918bd6100e1428bd287db0874a074375a0ae3d4a156c64d0c8a192c920837517a60fb42018b551606009415682a908924c4c23081ef103a202c1f585510399100e32686452482192c1ba8bcb191e17147fc43ed820a19143268003212a2f2a1bac37517a60fb459243fd88922c1a1f6cb031fca1e8c40e8b0708923fbc5b943758006)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25564c48ac9138118f63ec83010c79254e14289e7166e458c586432b931e3a4c4ae832b12aa258c1bb89529507263c54146258076114c314862508191d264c489bf0e92270a541ce9312ba25548db896283db3a4c0f6829a92a30cb44a84a23953e2a641978ab093173fc49af8f8092ff3db44498fa312b90cae4bf89c50656262a4c7c98f1446364c4c549c79162227c25088889353069454181ac89f3271c49a84f913512216050888496ff00ec22986291eaa10324aec95d1a791bb60138b7e8983130437646c386c21b0a553c99f133a1d044d04975803e4bca4b5c06b014218dc66148ed86c23d7c361ce930d86263a3ebc7d71d112386476832711c10cde7448ed9208a353a196c337065a4a9a19bc96b066e25d254ed2b70179284e509894892db4f949b98511125d0fb616b83ec8c7f24bc132863e8faf3a2c749852713291c9e3eb8a9d064e2a9a1b0c96d06c20cac19c896a8e0f1e24393870687db0b2c1f6463d85da18f410e4fb7877a46c41c791e895370e6c1cb863e8c7b078431e4a0994122a6a550c7a70f8a46b212ec45304b9072600e81c8953716e48624a6d95be2b6c3a48aaa84bb08bc12e433f865229b419f8a9b065a2a824f0c9e11ae53eae843930120290ca61ce832914d90976324825d23d20e3c14c486390c637ea566c6a31b491eb6015844d159a1eb40444f918e8219027c6c6eb06393e26015916e9ed71d441958e9292a325444a9832712a9218e4318da49ea344142e1486390c63a827a2c7a50e9a2b327a1c145021e385279dcfef1bb53cde20b889c9e6b12dc3428489218611c423c84169e5714442064f1f8f4e1f1482544fb890a13ea77bd007257d170e2e180949d7f07bc5a94ebd9abe1af46b24e698f821efc3dc8f311fa9395e08588629ca7009c22490a327824f1a727c2211e350eae168848e835714e422b85df0c8e2d3c39583ab03d206ac132471b97fe10f408b84bd0e36183270ac52b2299298603d80d08d470514351471b8e221c0c38d91ce842b10f4306821509c526e64dc8a60898f131c0d14df1875e09f48d2818c8ebf1d7c91d40ad9d1229948468e44807b06c4034803d28a607349c880ad015e2d326f7c913232d044e035811293074aa466d4113814209bc089822b0582260ca298569248937a66f48ca69bd723146594de9844232a26f1c1ef22890c5e389868505ce0c5c1b84ddf8902312a5cbc22b172d374e10f82271f9a39da6e8c2c1024e02e26e0c5eb004e000c462894e9b6b04347474db1821e3a3c1158db103624c2a625c22b1895260e18c90ed130536166c28f5a9b6330b40848c531c41344e1ec89889a1b08847434ce184423a424edc22113b532fe9d58df4991f038c13546bba74234122d1c13927fd0f8e2d183e30d75322e239901e990f10f49d94c83890646e263fd3a1258a455a520c1351481314e34e898306324fea628c84d0bd9312e9858135058250aa618c481211247ec5624c2f8e7e14f2609c4811226245a608c715026a08e41608c0586e20dcc1c4832297ff08e481843ab8bbe191c31c41f783ee0eac1404add887a191c56e4bf788f604a48064bf399e22ca47e34b4788f2448235fc5e3168d1aee35f86bb1e752fb609c8ae497d7230c85a4be798e2081467f4be3821a3a2a5e5c53b05892f1e2a88a008ccb177c5ae86651d252f16257908e97830814678497b8252131c4bd47d18fa209425dfc52d19d52ed619c896e976714eca054bad8ca22eb25d0d0311ced2e5601188c48aff177c2bf4b8f844a1eaa090c5d3024127ce7f48da289af000c73c416582ca36e20c8c52f032108f6997843f22ea44842bd823b047a135c27091110d661ad44f9860f0bbe1e0c868865e96fb1c2c30288be96e72d5c45f8dae9677038c59d909c96e3000c63c4b55a18a2d3685091e49373115c4dc4b47898210d25a0c45919c12cce11c93cc965f00949894a41841a290208fc11f00f12c26012834696070b9416f81691fbd2bce50f8d0495cb4e8468a4ae38a6614a46b64ae188ae12dc7ee843f00ce48e4099892914cd2b762ef912695af000c6d54ad3a5023a3a532ca651d0a0ea473b456b94ca15aa568cfed201647549124acb896e116421a4ac98e8a270a146c09305192b1e29985291e2d2afe1028e78956b3a6c58a8daa954702841c0918e951b115c5688fdc94ff0e948f84a7b846a34c2532c3a520f9298622b8acf1e8610d2529c4b909764bf49f94a5184724b6a527c80b1401014e1058205045e194c2b79219052e014c79b4a419e26385c6e04a3f8aae498c2304a398dd60c8245bc6512251133e85c843708b601a41fb83f50ad2133c26988b68d6f1adca1b458989ca299c8598589211128ce6ca85271b3928c68d9809a945f12dc91545b78e1610f44ab821f0782322c21785b6945b1a3c9454a2b8d4a4162068c13327aa019c25e80d094533b0c07fc0031b690346050913f01fe0e040b880c701a2289618d80b894471d143a489c49443482c8ca4a1f887a4ecc2f64a1da3fa3ff250dc4bd2725286623c84e4939f273c7939268942f41cc8c18354942726dc2d089be942306148de424f8082297c22a8241049e103237cc3390df128361e487889417043c1138074940f00940b7476d88c21db4373463d83ba18f2502c2d305be0f5237cc69101aa49ac37c4a038006) (ReplayFast.packedGroup 6 0x108c264927d00ad035e00c80a908a600ec51a84bb09724bf47ac80c50bbe2ffc07483d505ba123c1c6843d0a162edc03d9125032e035c6b68ef302fa3c0a06bc29b0a5a3a82054c0c5134a035c05481a30e160af42298019007628d40d187110f961c0c34280a900362fda0eec47b0175068e05481a30c8e22b20e4c5211d85068e054843101ae10f42ef81dd0392185430681e10382068c749889b11660ce444b41a3a25610c40ee801908a623bc5bf8629262a015409481a283c302a400c80d708622e7c0eec0c503c907262bc80a901ae269422985df0d9207240e38607131623f474988e111bd07262bc86c9018a006401d89a521b207140e4833f11d63a4a0e4c0671e522a0a054c0d708a6006401d8a35134a10f43e585df227642dc25d84b925fa2b743068625015210f425d803b146a12e497e86151472422429e81c9038223b20e4c53d1472072416186c2815310f42ef8453003200ec51a87cb227642dc25d84b925fa185456e908901d21b440ee81c1136602a402b41dd89061aaa0e4c4bb007628d425c92fd10061b449bd81cd059e0b347d5417d9ca6376a06bc0c508a6006401d8a35134a10f43e585df0c320c9411c8bff0e2a1c349a485791b66422463e8f4701ae05ac44d8893116222cc1bd8f9d0d123a1441b82730c5e22d206bc12f263503162298019007628d44d2843d0f96177c324822f040a082c6a686e1222a4a5c0ee829502d615e4381913b0d0a006c062825901be035a062c01d041d00662f58403043a00645b681c908a6005451a801d00361f2c2ef80c502fa21742608f350af22b7442383d902b60f520bec45316da005451a843d0bbe08e45ff870d06b642bc0f0817c843b00645b6821d018a0974323839e84bb00645b6825d21723cda12ec1c904ba00645b6889b14ca08740628453002a28d400e801b134a1f2c2ef8f3509823e043ec86c91e6e0c9c5bd425d80322db42ef8bff0af63cda0ffcb6d215e14dc0ad88a71f0207fc44c421d809622b20ffc89b11663dac3238ee0818b114c00c8b6d002a28d400d87cb0e2203120e4c45300322db400a8a35003610f43e5826f222a4a5c2798579018b1c0c79a40198bbe006406281dd03920b2c16a804b191a0f4a0e4c7cb08a6177c0e4864715ba2b3c12e41c9803203140ee84530bbe0f6411c934903c205f416981ff12b105f62ef81dd07b22ffc2bc823926921c543e59089039231f40ff817c83c326c43ec830103c20a420eec43d08a6177c324822f0b3a445456789ef16ba15e41eb82090391031600c89a50bd603140ee82d905960b5416b828509e62c346198b89174a05b410e8c3703f2050449341dd8f9607743238add0e161e0412ec579137107760628019134a10f43e584530bbe077417c825d22760af67c5888d113629949b58de7028e38e212ec9a503ba0be406280190f9607948448a39217214f420b87d705860d820f2c9a5087a31f47a38f8b1166226c4468a651bce340c356810d0672222c44b8803016202dc4e341dd80321f2c2ef8bff0e2a15ec2bc886708a61acc35a8bb9146a263c0148bbd189e31248b78b74818b269421e87cb08a6177c1378649045e167488a929709e62b3c4c58b5d04ba15e4381913b06aa1b247d1829d112619940e2832c803310f42ef836b17fe2b7488a81dd00320b2c16a83d4803307741b589530bbe0be421e911515ba1f2c22980190e0644ec30481e500d227bc31f401986d62b740ee843d222a177c5ff8f6d08a60c8433990b9082e0af41ea82dd091e101c00a801923220314354899113261254484432186d6177c21e860d222a2ffc56e81dd1eda254c17c87cb211231f48978129002a3e6420b84eb06b2430c16e911883bb0dac4a989a50bbe2ffc17c8add02ea077416a83210e223e1c4bf432183ba0b341b58add0da210f488a87d905aa254c2ef8bff02ea26942f583270cde42e4190841716610c9e4d282f90f9642244bf8c7d1e524d2c47788951122226c13a8e8483bb0dac21e911507da0dac4a989a50bbe2ffc17c843d222a2b740ba87cb08a6364c0e082ed1ebe0c9c21884b9211241cc89d848f21721aac0ee841709924aec43f4327934a3e042f58c7d1162226444d889706ee0c9c4598e930c1248ec3a44d9386d6254c4d285df17fe3e0417c8add02ea114c2f5897f0e2242e420b82bd0da22cc64bb8985133e0ddc4ce42bd8ce60b4415e848f2322101a4bfc7cb0bd642243648c7d1162226444d8377115a182445949538bbe2ffc17c843d222a2b743e584530c221854661804b2276007403381cb0fb248ec4bf42f985be254a0e4c7cb05960be484481c918f926e684488ad18f90dae2bc857b0f960dac16f82d510cf42244dc436b86d615e42bd85510f9617ac4a989b910ce42224dcc417113a31f24a9c4530bbe0b8c5dc8acf12b2192413248679ee613cc598895286d715e42bd843d0f96114c2ef836b082e153c44e88668c7b18f46e38e5b027a387231ec6a31b2205046c040e181c201249818f2e86b715e411c87cb08a6177c31e861313720d6c0e44cc390063d7c0e841bf856e06fc883464390063efc0e841dd8fb20bb410e81e103ba190a5c8c94912be09c44b44ac9937e270c3a089c095330f4c80c8b9082fb224c0be889104e2225206bc48b01ad279e290899492c7226444b832f1165)) (q (ReplayFast.packedGroup 6 0x3e8403780d7020203743a440d7a25e2fba037c0450e221c54381804900de035c080c0cf140a45842b1868481af0114024806f0ade00647d087492292035c0d5406f8e2a39dc89781290e221c0c00c8fa102020c141a680cf140a3db448f915725fa04fc509806f0cda087c76594651a890406364874881d335e478b94651df503760628211119d035e00c80451f4201243a486b30c0215bc38a8e770ac61c6c7c39298819f04a452e80a308f6037405f40b7822a0402024c22f009215bc1068573243604fc90c812901ba2972024c22f008a44bc0cf8049107e033c117843d0c22178441f87110c8644bc00c92ff13c203a456c819c809344bc1178019016e011406b8715225e067c749822f003201244f081a1038a25420d0c22f25fe44bc00c8295082e0972067c0cf17dd067e0cf822f003202de5f783b9041602dc5b48296833f011411780191f4201243a4419d882e27aa074d2ff0396105c98b40d78e2a1c0c7c38855022e12f416f82ae816f0ee41e583208093236c5b78f38808b01242b790d700920a940748e8514a23a4c2b7843d0c1a178c21792db003209a411d821f008a06744ee80d708e6067c4b48327049202dc5b9419f9af22b5477d419d885e031410881c106c240bc08b888481d30064024856f087a1834371842f12aa035c4e089c30e821d0c4df851d135d03864b482491b5d03164a4898904ea25a2024cf77087a0a8400c80490af6448416984792172183c3069161045e1b8c50289d317f502a621e842f097612e497e860c80930a8405480c5003217c47ac80e1043e01240cf82f88093279421e803b01d20f5416e81b500ae06740d0804909ce13a44a68f85085210320dac1c3036a0b2c30680911eca4cc20cfc417154d03864f28019087a0d4c3078c010c26159c41c85e301ae0874206803b17dd035e271819f09d5031611780a90c1e159c1a983b907964d3c00c80c5082e033e1dc803b21be28d407040c58a9e010c0678310815302a415080c51d260cbc06b8e9300320cac10f82bd038e07045098d731e32378462c8c5719ca27f47f242bd803217ac15e432b887a05d42f584f50c260cd419540d781ae087c17ccea91d3e34f4a3290a31bb5035e01d843d06a6183c3098a350af210cc19a916101ae0cfa062c32f054202a421e801913a613d4371860d0386071c10f87350dca44749b1812909d2147c17c872701890be673b83370d7a2abc5348275152102a600c82d905f2200c2f580a8866b178c18e8393274240ba197c43d045e184c307857b003213d4600835325fe0a8411b89d31d26105c197829504ba2782197c5af038a1014523833f1ef6045c817432da0a603a2193c97d13820cbc4b843218416038487d43118812492414b43019f1a40b47c042f99eae0b2c7af8803007607341ee86c90da2103433983aa85c709244b442d98e761cd4166866f0d950b4e9bd9120859710848a142bd86c20e54054c41701510ace09380e31f990a8611c860f0af60d4c0e9854f146a00ec20b41d3847207b2067c1b904122b640e980cf1279066e04a819b053726bc4df874713850a465dc945484e721ec629425d8b32273a0f6c2a103d909665638668846f3d5c661421d8d7228aa028c2d700a1083e22888e6840712fc8d04201887a1dea0ffc557062107b609a820083d7006481c4161977205820f2c01922a5078620783f280b70fc402d41dd80c61242028c2e100a1073e17182df04ca1ada0d5d149119e08440e841a3957208dc554419790063ce48c8830b00ad064e8c880e882fb02bc95540d78146467a064c035012a1b6403482d105ca032488281b521f503165588a0f066a2a7a056c3a7144502a64cf896f1342261436987450df100662f580190152100c229858d12561b6c32285df11f22b3c2b787cb015a239c39582030b92452434b91910d4e1a12056c64508a6177c2c688f912562b3c2b790cd0f9648ec3af85410ec250cc38382110406122c49e40a9803219142ef856f087a183200dc05f0b7e18da00cc5eb080602a45b68019015a114c3818711003612dc01d8a350f961a1423d91a0815b17ac20180a916da01a44d280c5015a1ffc5178fa50afd02b60548b6d00d210f494b8067018a22cc00c91250bbe05f4895889b11621d3c34482f31d0a035c0568a6512ba367469590a31cc1035e2f5832504722ffc1598893112e09dc0e28890818b10f494b80a916da01a400c803b134a234c07480c50356064c3ff40c582b642bc21e929707aa07fa054c5eb080603142298019007628d421e87cb0bbe02a406b87110e161c0c38a913b0d0a0f6400d801d01d20f547db86030c12073c06e812903b9035e05480c5003200ec22985df01ae05f43238b5d13de08e454c417d88a6006401d8a350f96177c30c83d9064a08e45ff93490af236cc8448c7d003a4d0c45988b107b621e41c488b51f22226206bc0a908a6006401d8a350f96035c56e8b5d0af2070c84489ed209d035e00c8453007628d405480c5087a035c63e801b02fa21740748f5907aa0b747db838f071a065c2118fb900ae3dec0d181c11275068e0f588c91d163a4c27c87411165065e01d80e907aa0e3c7ac885d09d2138c0f680b712c505f611c83b701c2374206bc0a9018a114c00c803b146a10f43e585df097612e484492fd17fe18543068f5901ae) (ReplayFast.packedGroup 6 0x11cc0ef851f15a50b6600190d11ddd0b4e750825d057a0b241698d231aaa33e48208c6a85a7089416980271e3651846ca42d39cb6371c0bf8cca8593104c4cd42bd80063a5a12ec40f133507767d781cc83b3089473941cd881e50fa018c2250baa0924227875b009e3cfc7e091371db6187c0ec92f700620e1c16441c78e1e42e421b83c90eea4a0c29d84bb097242243c4857d03620bfc4ea81cc833f116c896807d23aa4734064816c831f14ec490418d8f6a077209bc027044a49fc97040eda18616fc070c0e31ba101de38e852300ed016e21c939f00b62baa03bc73f15be17c47d082d9122100fe01f8ea101c201dc39f80dd015a14cc09b40e1807e037471c40ad807e3a8401f80ad01c23a2c74b8d3501d3043c0cf40e1807e02b438a80e11ffa20743d1880b060a34d2070c03f1d2d02b606e8077007e00646918e711c8e396c347944a80ef08d401f8ea1007e037439f801900ee01ac0568533038a3a2c1d480e101d203b4083810f014222ec9d081390aa2111c74583a90a663ff441287c7031e03644218c6b00760af2076c03f015a01dc39f80dd038a3a2c29983a91ffa20943e38fa7031903a67458d6b004e043c076807081c30ea42998d551ffa20943e380e8815b01dc01f80dd0032348c7388e5b004e111c4dd88ba80ef00fc06e801900ee02b474580e11d5e071c087810b1a1d071e2238e8b075214cc0cf8d0f042a33e410281c718d50856299813d17ea3ff20e3c45f104a1f1c80d419f804e2872070c3a90a6635542e68a1d1ffa008c4128ccb0f8e081431e91ac815b006401f80dd00ee08cc05680e1088e14cc0e38d3481c308cc62681ec815b30940f640779a4639c472d8de7088e14b401381c717c64d1a01fc0dd0e7e038412e8077007e067c1ec873f14ca3a2421e801927aa3a9c38e80ad1cf5067e39f82d2807f0c8403b843d04ba14ac07080dd0e7e006401f871d033e0c9c74483d914ca0cac05682151a8102b639f8ab3223a1b8c0564215843e1cfc53283d9097a30bc00c8214865710f439f801909ea2aca193cc2f0589067e07080dd04ba01dc190803f1a66112c38e8e7b033e37ea01fc019007e358a10acaad0dc63e8410a403f80323b3c1938e29075e310461f852b0e7e00fc10f928b0f4e1f140e280e91d1100fe1d7873f007e3a241ec822114ed00fe21e8715190e048c9a4860f007e1a948b043278fee3e5495f419f8a561fdc2578141275a1efa03bc23500ed03b63d387c501d33e9c8d6407781ba038412e8321064e01dc074843d285101de0748e89075214ac076819f043e490c6998027154201da0cfc0e900323a240cf871d075210f4295873f185e006427a8aad258629340a08dfa864f038412e832101ba03a47448d3302ae36920cfc3a90a56358c087924b0f4e1f148d6813902824f5a074c73f003214ac0cf871d0a7a08cc074419f8466067a074c73f01d22b7c1ce8fa126c6244449f82948643038474a425d81ba038471b41378a7a04dc12e43118dc61cd437284348613006471f4305887a009c945924b043e041c3078c0126b50be62f3843485a714f409b42cb9b864e1c66342bda33e02e2070c0dd0e7e14f407042a1803234ea09bc43d026d09761ec8a651555084622a80410e3a1114293881b0356461440b82410b024144280840c84032e1470c41c78466009c2319347103a041c40581c683a704e49d0863c838f2bb49ac8856838b14f416241579e86043c8c0412b846607b2070c527135d03760ab8ea101ba216c0ab80dd0032038409581c51d160e9c39f826f131227948fb41c582ae03840e28f771a8507160ab80e122e234d2095c12b1a6903860ab80dd0032038474581c5074e088474b928b0f521f7c82b827c838b3a2c75781c5195e081473e41c5971a20746fe87a3036b043486d40e182ae00640978e971d5e111c013871501c21b9a056cfa1015a071c306419b900a08cc5bb415781ba1cfc00c819b0e764d8c0ab905083571154020852708961c74411881b230a15c440b858114b6103420e84fa83374f7c0cd41a186820cec3ab419f803231040f6419b832e066c06e8019033e111429381a103563dcc69d41ab88c620743d18ce12515068676e83a71ee6356c1108463103a208c3d187df1fca0a0475f8ccc833f04ac222852700323a740cf8b4903a5067e38a819d88c620743d188752515066e00c8ea700323a740cd80191d05066e1ef843d088a149c06e8081003245c40cd8be7045e00943b7881d1036202c1f58551107e18445d585d3284a34520cdc0dd040a006465a8027087a1cfc22f88b9103a207c10f880b0e9a2e4c27a809914021c442a88643107e42ec0cd874881bb03740ce4101844204020cec73f17a601120cbc0191d4d064e1348968820341bc94540e995be17c455540e1840211cc42f40dd8e7e17ac142804480df04e40a38ae4809329545218a6a808b3ddc02480dd008a1c544ae806f224a0be206ec06f009200640228fa101ba038c38187150e2204a452e80e10d0a4bf40d8813f16761354855884713510386502874881bb03740708213119e45240c940e191b6065a06ec56f0c160c2479c88030659035e53680d70ea61d2c57440d794da2acc3a38aae80df0124022801904d21c54897806f1d0a257475480e101d101be02287110e2a1c0c024801904d2))) (q (q (ReplayFast.packedGroup 6 0xc099817f019e000c25e93a10642048c135c3811f6209aa190c0031c6e3a248309032860b14949f64265889a12bc085826484ef084c39042659cd21e5a0b8c45d097a3fdc132817100aa45aa0b8c869070205c41728c1a84cb43741c0867c839f43741c0940702e104ce0b58acd1265033e75480031b4a14ec1328277000603b4067932f060a32b401581cf04d204cc75341cf80560094096844d0a760f7c34c81cf064202243d687af03de202c1f483eb08e6154456084e70e12503c84443218482433c6fd85d323cd0c16096843f0a7612f487841338baa04cc124931909e22a3a067c0ed089a14ec1328277064231a459c8b37004a0c146b186990252429440583e908e626b427390b314ce1c243808685019e028c96481a90c6e2a6c85f4321889a14ec112802700e61e8c656812921490c1601585d50266092498c84f1135d09de7d982658382097603d8d3283834e0475141bd9442119a098c4530261063654b916e82670f7c0c690f8820711b42378102812f111401388d8800b3da4002405d890204ca002d1c121a2070402e8005012e349c637855f1add025e0e0805d000a03b461d8521135e14f404b81bd04d23adc4b482491b5506f622990b9115a10dc0e784d3254a0fd44d185692112474c33d81bd121a4adc8858f79122e099411f8b90837b22b424a84a1134e26fc1ff85bf0ec61b3c31b90e50c75025e45680970373010422a91f70c2e4cc431b40978082115436c8fa9177242e44568437012e134c952856921120ce48e9801f037a06e4238895f12924f9453a8277078626220e0d0d1000a30ec0e08d77168a063a0e0c05d000a03b42908eb90a76070411f8a75150900167b4832100ba03b412e800518c211142908463103e1d34182899b081e157c69b43059336103c69281f91292013485c848113ae268c25089be800b017412e88ad01da0c1411284450a42118c40e87a300ea041c3dc88c1000a0cbca278c8906a741ac9d0432fa17210dc0828aff21ae12042a8856913b22a04844914723a6328a18ac02311810bb619989f484bb097469e80ed00ba09742228b95196d097612e82ec860b11145ca42ed80ba03b429d81c10a420bae439823f1509070e29d812f0792053c7e9928280bb3a94176909500b9070653983c90a761e1c0e3405da1a20bb402e81c11d12088c80841c182fe3a8c65681f9064a05d44af89490382070c4b889b70aaa34cc8388f5305d60de43f240bf8b7e3d8c05f405d85da0cbc208803b02fe0c141fc939f0842109c20385bf1f0a017478e8a7c860b104401d83150816430c1824315807616fc8718f25038605fc46b414f8a761c3c50640b7829e0c5405b4133a172427c2b490890876019c09989d9228e37ba197c43b273e3d840e190e28127024c4a042ed9ed243448e0832f1abe31a40fc894905da3484634851b01b62432197c481044a22b44af90b9086e4a941978569037a252419c83531cca07e464d4353844a0d4c0fc8cac86a7334c6e7833f81b6233219ccbb908aa01047ad8b35004242242df8335886a424c206432f83860fea0e6c40f13fe10842a7857507f20b4c0e692ba860b16bc071805c82ff0894699417788921772076ce7d02ee3a84076833902fe3c3c777833519b505fe19c80ed02fe05dc1978eab060a3a5c65785bd1b4d0cbe197833982fe2f6c5ef818f1d610cde03483f108f221c481d859281db05fc03d8ead01da0cbe750817706270cbc69a93811d2d032622a83130192257a076c17f212a3a840bf81771d5a3aac3168337089200ec20884611046206c69a8bd917ba1f7c2b88f31044a00c453e8eaf01da08fa19bccf9044a00ec2088a7d11ea0cdc2df80211e3a06f402e92690a9a0fe219bc2252186101c6ec842112020fdc40e855114210cd6001802519be375a193c13d0f2d05fe7b48ead1d4205dc0bf8327065e0cd46aa81b718d6112483c4335844a4e0466593411ea6415c6e3432f9dda359c0018027044a3c6c6ea432782fe3a840bb8d35044a0c9c9c08c251cb600ec802881d0f46282c92e8e8b1c3a0cae13981b111e50c9e73694611dd905fe750817706420c9c195817f044a115419a832f193a33742978e5115010cd67888e7319b10c9e750832102ee0c9a197c22503f23d4c8d7907e865b3fac863432786560c9c0bfc17f1cda36549a08c9c82ff08940bf832d268232ba196c55f190105fe6ea817f19b10cae6918d670abe31aa193ca5f04823ea40208bb908a622b4082822512be08fc19389af0a5e39b47a98c9c864f10dc29e84d30e1e4a949cd81bd1ea10c86208899a82ef05dc73e42bd890611ec45441df8bca1a820bbd0d102ee3a8415e8f151dde000c6eb807b089235a401387bd0dce077c239875c857b05dc03d82bc860b020400189f2857b3a848688177057a3ecc1828d6d1aaa33e4635853b0892281c01289af093e1b9a182c225060a009c56a8f1b118a11cc6ed8c8110da14ec2d343059b8e0ff466542d99e36376215ed0d10579078621b8a730eea0f243c381e085a7103c2c684532202252a0e6c6830aea0fe4235848f05a20b740a991cb013506de6aa800319f105de7b48e7d1d4205dc0db8d6d039a376c22490d10ff63bca0e6c177000601047798807039905de75082d31cde35a416c8dd721a23bbc8b48cdb1f6a4b9c0bb817f2542) (ReplayFast.packedGroup 6 0x154407082c12556084c7514137826e34ca0fecfe7110504de74480a90dea0e9c02380e30252086c09b8e1b019e04347718a3d1396283c29b936d144e128c51d41378dea088c1d38101026e4a2c12185570f521f7c3fe828103fa0d240868dfa84371cfc90e915704361ce48a483510696274a145ca0319ed09e658a8da484cb393c74741cf804e4932054c0a90a6e073a0f0d38b2505073e071890d135e128c24c849f133626fc4d389a326de100486c41c988c220744058557147e0f9c3778186838f0b6c41c418788e6515a0c1d03b0c7d02a60218f7700864494054414f921a269c24d8495137e4dbc4d140a98306010c00c80a91d0a350469f8d491a8614840e492ee8153060c69894210306071c021801917a217ac142814f087a14ec3858605039e35ac67c915b00021b9c0548186839f148422f81c9903a202c385853b0252515c70b9216838f060c0218d650a762ce459b8129209e485c43e8429086242242a2803b081a16fc2a44183a842060c02185eb050a011409485eb050a14ec385904f0c0a02a20e1c4490f1506ee29d85b68307060c02180191d5214ec3858605006a01a4071906d025242ac7e2904f242e06941de83cf08aa1de42d7893c8307010c7548e7b003214ec385860503063694750853b087a1c2c9de86051d2a10f41248dfb17a645b405493c2830710f47748c3f12ae087c05483c0829f2d2c02240ed9e9e09e2021c00500863a02059d3a11c1d025e076800500863b342228d47012e392c0598cbd0046027c70780fb24464bb40148db908aa025408e906a81f73b34294818302c902ce7668d471c9614a422291c102ca3b1404087f51c1e12f44658473023a073a04bc043000a3a140768ecd0a4214ec6a38445181613cc04b8cbd08be207440d87a31e62436c08389211a8e32f40118ecd02ca488401c8a94812f351c04b91c11d89025e290844511965194239928314e9010e7b4800501da025c07d8445008602cc68d8529029e318c0e18d3f08be206c7989387037633ca0e1c003031b3e24679414f829e470469f414f9a36000c679899b018e104c6a240b3808603b407d8097000a053c0598e31031a06ee52f8fa9072e06be09a91a2831b0634011809f25da21346be418d98f60514499884d02d502ce2908445031a02cc9388133000601045dc8cb9013e0dec7044133903a206c3d18f3102664e1c6cf413399724afc0998c88831b390c5ce8b9b192e000c22f88b91b1a20740ff8a4e83070514903414f81da001404b80fb0086470426b9169070e11142ee8dc11c921fd40998e0c80870014696818d01da03ec2228097000a13cc74280430006053c38783c90a761e040f081c6829f32e40e481ae8087053c941869b0e1e0f2429d87850f0204bc1cd81c303524b240c1831922ae1b1c23d873d2232010c93a8902835f008c1458722831b025c00283771d0903ee0028e7a81ab10842148774812f001474280ed012e39ec07d80d51a5a39dc7c78445160e1eac0878c9681ab39dc8e08d3f01aa390a07dce7b1a5a3e3c29d823f04c903566218a0a818f11140c64097800a03b473d8d2d1f1e5192002c005012e031c74d40cd84463a1a063cf69072a025c00283ab115a0e3c1db8bb9019a347c633845500823ea406d890d018e0dec2e140cd81da001404b836107560edc4568445044a257c22a80411f5203542e180c7019a2e3c0838021037602e206ac0ed000a025c1ca8361075603ec1db8a5f1f5201041128bb9071e041422280d523ee06bc47940d582ba03548dd40fb888a398418a8cce81ab0adc4b886190246257c19288af115a22ac38783c313820db44c480d50d2203ec3f187951e3a20ec43b89490df61b4c2ec84ad13861fc431a884b137a21842fb43158a520c521dbc387071d0eae1b08097000a0eac076439b825e14ec38783c903524b243c2839b02e50eae5d98e9e80631f7c2b88f3100610e561b0839500f6041421f83ab239a067c22a8ad087570e54997807b06c203b404b8005075638d429492a9104a1f1c74393ed1bf10eae530839586c203b404b8005072a0eac2908387076e34c42228463103a1e8c1e9ce35077349746fc43b7977200d4034837a870f04cc1c343aba84203b41b08097000a0eac2908d31088a118c40d8f31118200046d191311bf10eae6478394873f42f46df4395800a025c1c7cd5920210e1e0b5863d12650dee050945304e50dde29d83c921550d8600280971d29033e96687a11549025e0018097019e36aa1aad0ad25050996290895a819f03b4067809706aa000c1b08521265e3a3c71e814504ca0dae0688e0086c314842228d3908c6207440587a3004e28b43fd934713b63a3c1acc21f020e1e321aacbb31d7106f629481bc812f3da404b43399ee236a2197c0d10d46021a04bc0cf01da1114001832f0672025c1aa8cef18b6009458486e70aa211cc06d92bd121a07bc95b835906b704d415a435999de33d480c906486ab03b4067832f0672025c222852108c6207440d880b1e620d549c38c6086ab148462f802502de481c97380d919161a8a19cc0cf000603b419c809719e10ce6067832f01da025c8b484451a32063469b432f819e03b4222832f02fe34f2197c0cf176603b2190c1470ed909ae000913082ff009c4624133897a048c13593a0819f3a947b480ed019e)) (q (ReplayFast.packedGroup 6 0x35241088d42876f036c72543359f52297c22a804100d2140c4a183348757185c20641e7a39611540208bb900d2099c16781e903cd05f60be945287371f6482141e7881a16fc0f343958422025a1c7c2412831070622481c0870f31bc0558c5e86ff036c6934301863a1ba41804377908a17d21b6c47d0e650d8601192ed1c790d5622882fc86a31f043e187b90e9a478c078419b8ca6066a1a5c2271d210ccea00872285db0ccc229840f0a9e0bb21a4cd6d253e345a199c64d08ae103c4a5858d0a9e123424483330c7223e439882070ac2172a191c2df06450bb6326840f0e5a0bb2089c1131af50c861138cf0822736845ab8112862b366400c8d9a86274bb471a42eb83de43d2116c0191d35047e116811e85c719342c68f2b0c750b6600c8e9c8593111c1c28b068567216c9b08a5e851b0b043318ce307024c0c0a482e6812700d4146809300ad078639f864b0085073e21b868082ef448c05440d58902515a054c0d500320acc05440d581aa02a458a8e7881533ecc06a8e79039e02a406480d502ee078400c807b093a01ec29d870b087a4ef46838cf30252515c64984730642350a0f0c0a90cb605dc0e780c901aa01ec5958cf31a8a351c224846124da206c0008f31010e1e7c09c8d070ffe23c20e7c1cf01aa39e20e7c0d503c239ec05480c9039e367a0f0c17701aa39dc0138d9f089249bc373881d08e61e8c038810d197d072678d87bd0383111c6dd41779cf60356a108fb300f6035469881770152032406a81c90cb607044918da31a1a0dfa0e4c1770152032406a80191d36368c01d8453146a089429d844908c23c6c3d5881b0002041c79880870272038c3cf87ff034e0f247438e97019e37e20bbce9501ab50847d981e101aa01ec054804b019214ec0bb812f25060f240e084730cb606a409c8bf308921db20bbc0a9019214ec0f080d500f605dc24e865b0e1633c403d819708c2206c79892890002061e0c386e682ef02a4064807b009600640bb8bf300f6072469c425d88ea19aa0e4c4490a7601ec0e441e181aa09720e0c01903c10356a108fb30592070406a80a90192196c0f082d90442368216cc0270b8a4cec3de844505b1070e22281c285933ecc0e080d50152032432d870b03c2428c10f8ce104cb173c48041e1887a1c2c29d804b047242bc97c877514de447425d84b927e61e0c35992fc838300640e082650592490405481e101910b261128ab484cb490406a807b003205dc0e082651569070692080d50382112401380a906aa03220e0c019004e070215bc22120f5099656a8473004e1ef4222938125be1bcc6ea41c18892231413240d583823ecc01d80a90096032432d870b087a0adc744823901aa1dd451a8a52856f02a432d80c90e1610f429d93bd04424a2c3d08dfb021a171443141c1803249040e08ea4856700d422a86d914be410c5a9428b80024d1a13cc225006201ca0fecf33226d065e1248d3a82ef21cc53a8d3881bb1dc499240c98cc2006432f40318f5200c43d040a9832e05dc0648019015203747f9807b087a12dc29b8e7b03fa34b413c8e8283fb09a40fe42799c562f0a0bbc177032f449406441778192006405480dd1fe605dc03d853704d2065c0fec9230a5a2a3a0cbc4b70a6e42bc21e819703fa2e3440e87a31016214c67841fd99fe33849ae4197896e14dc21e82e30a5a4a8440e8e2b1a7505de01d80c9015203742288a351fe6006439f8177087a14dc25b82691056237435f84350bc2144c2448ab702523d020bbc1970193448c06441378892111467c40c980f60322070c9230325032607080a9019204dc6a38ec51816059401384490a5a117c391881d043e1e7c09487a310161e347078db5249504de0648e7901c202a40648b15026e33cc2248465103a061440580e304ee038c054873f1a8a155c35e83e708e64fbc0948e7701821bd48a4821b0bf60cec51d4137962a03840548177042604dc9ae4177815205dc29680271b6e155c5804177824e084c8518137843e0acc7c7412782ee39fa064c0c91d3603240708d390152009c29693f526ba11cc11080e327de3a3a064c1271a623ecc1128127026e368c89c80c8826f03840938137015207f422482250e7e3a6429686bd0f56041c07182c101824dec29b8ada83fb03842248127026e02a4189852d118e118c000881b1e6244c46478df8824f0b240fe80e1162a04dc054827919f6155c7f7881d01c6049c160880b15dd09e605480e103fa112423088230f2209e414584490a6e07260e48d3684f303840fe844908c2206c798813704f20c4a145cd370aae43ac13890c084f3112469b926d000244c46478d0483fb0384054822526b904de8b4813701c202a40fe8d4b1aae0e9c37a821a83fb04dc74380e1026e356405483a70dea07f410d8dc9184e032210dc52d0d7a20847f741fd8dea0e9c224852d1182118c000881d1046206c3d181850fbe20c47988aa50bf60a043ac80870b4204e49d08e1e826f45a458a80e1015204dc1118f8f19ea353c7f790eb0aae1af441182710b5104de9ae813719f633d429685570d7a0e9c37a81fd0eb104de69784490dea28fc69b40e19cf601ec75281370516038409b828b044a02a474486f504f237147f98bfd1dc6386c291810d047e0bac4fb84db151104de699813701c33a54112886f146e) (q (ReplayFast.packedGroup 6 0x4aea164cd31049e0b22202ce210e460dec1c242c9888e0acc72e92af103a1e8c1068db121b50ace0558e34849f3a7496b8313049e194c0568e9e849f20141e582d125ae093c7778ef9042249ca127c2c9049e4ce42478fe50cf6087c1598ac286d3201422092bb05a20b3c8a843138a760f4432b804125ae20145bc86c7223d06d60048d31036a0a0e6d18023062506d60048e9d036a00246988da3050617ac22380230056101419283fd120205bc989881b05ea3cc41b480870496093406182290f9e2f245e687ec880b0a0c99c90db020e08bc7f289f11d323a1c74f833b0682086a201c22f0e1619541e88cc50f12221c14a85790bde1b3a1fdc537096e04a440884b7087a11447ee85e7113a10d2141cda31202206c7988023088e1ef410f931303de0da41208283078a4c7414a853b0cb10a0e22383850f7906d627980091d3a06d43298129050601140948653087a12dc487918708f608342a1856f1bb90a0e329853b117e0f443c341b59b4634c40948599036a00ac223802326764c440b7821f03de03647e641b5850630b43cf81b48507111c011933b1202089c40d881f181e30349f841b5985230ac7108e8f13fa06d2104cfd708cd00f684482c680130024279820921a20a0c1fd912f00790b861709404807b00f420183ed08be20743d190db020e071e22a80410902435c4ec81c7081a3c9c82841c7890227648bf81c70819100e223944287f744bc69c42fd8a42359a141d0d11772115403484b7158a0a0c17e8eb725ae111c22a8069096e2ee49fb836d090227e440480d521b6147c366428388aa01a425b8ac525ae2ee414182fda4220bf21e6c4b70912141c1b1837f8e22138a141c45500d212dc56285d3177201046ba8d271ade0dfc223852f08ce208c40f88250ae21d3441487c7009a3f2c30f824120a204e40b1818b13f20a0a149c6570a6a0f344fd420997721154020806909e617ac868829307f642e401e848121ae08242b4905121122b142f4867b01aa250c20683dd038e0082104c4550082435c79382090819093e7e1824e87f72ee422a806925ae0fec7d481391c7e12dc21b836d0902465c06a89130a3e041c78f90da87f74b5c5dc8069015639cc11389f91c65071e86b81c72871082685c8bb908aa010403485bf28a6422456285e90cf62e1a01ecbb908aa0104034880516f2297c7d482d1059e08241fc840d24923c9c01e429385260fec68c8401815634ea1fdc80505a234ec7d485eb08aa01a41fc824f0ae2208c9398d3487f31de47d6429397721154020806925ae12dc56285d3052638fc6b8852f01b6119c40e881f104a061441487c707f21214206909320a204e4165818a87f3129c25286bd08e635e429a87e685274b5c0558d1881ab10dc8cb86dd09c50026004829301aa44bc6d540d580120a4c06a9021225e0d82149c0d5052636b425b85d512020fde40e87a3030a436c165c107058d0a5e51a869f0052488a149c0d500464344810829325da38fa149c451005611242f5802312024cec989923f1036087c0f782411e620a4c14b80870cb204e43b4900081ab13cc06a82cb19fe10dc8688cfb204233bc480852f01b6207440f81850e9a20a402681ef07f646f41908ddf19e90d2e29a8658859700ac24e82cb08c2206c798808702722b9481091c51a510b2e015890110363cc4043813920424e8414ccd05238a34620d3c15128b1035681090d11a72435c240836d096e10dc22883f71c5e15dc2b28b03118645841b18685002a227c458870304da124c25084e3026a228c4448505256e40f2004c3f9034e0a646d38023038603540048d9b24e6148404f881b0e46361c7988227109a0b2a004c0d5120220743d190db020e008c03085211202207c3a6881d030a206c2ea8481058e27642558a870012228484c88a481ab36b4480881d030a0d2c2ea8521025e035416384cb20bd0d2e011939d26750b1e21b848121ae32942754299834e070c14c834b1d1600ac163434b804620b214cc02b03860a64200834b058f0b1c98844019202206c7988a951f4e0f5a14cc1c305310d2e011834b0f790a6686882990bd6196401580230f7a4c4491f821f23bd0a6629d83d12639069e20081a719f20a64939881f0e9a33bc06d804d058f07bc6ef429999f233fc2ea85eb038610148689273103619646808cfb0d7a10dc426914119da23fc16341a78802070c69a8403034e4344015923f04820f142f5865904560a62200c40119fe33e467a84091a0210146778e5108150fee2a885a109520fea205d273104a1f1c29085d515020ddc1a0833d203910261908df2880b14842ea853b01ab435c06a85510dde0dda200c405080210247458d6b1ada1bd42ea852d1ca20dda204c02b03861024939881b1e62021c94f8bec881317540e1846110363cc494f852121ae439c2a88d091a2e1bd41bb4405838634d4201c02b0a42118c40d8f3122360f5a200c1c30a760f4420041a787a214ec0d3440189e610040d3c02b08c2206c79880870272018c94f8129034e03640b7800715ca423c2558f7e88032cf449042eb942a0bac98943f9a25e070c230881b1e6236ac7568a95253e2fc21fbc481143d0fce30a9351146a4582136c4eb04da0fc651a908887db14842978e6e87af1a8c54a43c98a4235a21e1c2111ff90dde1bb8466877b) (ReplayFast.packedGroup 6 0x944141c461165e281c91f881b03aa0bd479881fb21961f241c187d084a300240428cf1049b17542238901104615c41b2881b1e620094936802b165e281c009923f2196030c17a824d049623ea11ec5d5088e2404411857106ca20740c280250dce11cc421853728ae1bbc3fc8cf1164607fa0ebc45b04be0104171905081eb0f7401040d582720364960408980560224914802b004a4a1c04480b3893e50743d74009801202cc65340cf887e019c91c85e508a604b460c853711a61a843f58489145d02ce0048e790166035407a84f317723fa422d80cf00b903d606a80b3001203d49978fe9087601a422a89ff11d2196c021873f11860c4429e83d901ad035606a800901662ee422d801900d213cc0eb8d47004642e40b78ed124e61484222881d0e461e8c53a90db020e08b621b8c1283af2ee422d806909e634b485c816f2172120486b81c70ad23e3c61893ef0d3a1fa20e3cfe50f4620743d4884b21ae154491a416f9772010422d843700d248e452f8a450c621a9a06ac009016644bc868816f01aa3b5c32d8ed1072a24020b7c00921a202cc2f5865b02de025c0e3806121a242e439f86c90bd6196c5dc845500d213cc24090d702c215a48448ac50ba6075c76a8ed31c2214b435e8445095e23fc90441d79202084473e41c79a920ef4480416f81660356279804108aa434452f8069096e2b14849840d09122ee421b8481066a0352059cf69016503d67bb823c819f4cbc47440b38012033c6cf8019089203d46a3802325da392c8108ed124e6206c79890cb253e04e405940f58056112407a802319821ef4988816f1f1e07bc06c8e31025e374a07ac44908c2206c79890cb02724ffc94f91c51a86408468d4015886e201c4a5840f002a1ae41fa8edf05a5033e0048d9f019e00240e08e7d24e6206c79890cb253e04e49d08df4819f00240e080cf225e3a02067c5eb1a5a434432d88ad096e10dc228843508c2174c1fb400d8c321664207894b0b1a27fc2ba8699091226644cb853f0b0620f441a855d0d0e1a2c34a8685133a25bc3988fd12291002600680091955003e216841705924aea006cf69001213cc006931f001d023685c8bb9008201a422984370902435c0b08569211230c48e9848b08de0db40b6919f1539003e0078c6118f200f4224926f10363cc46448c95240a14bc084828a801f31e4630801924de4084873881b001e2c5c6488cdb06464b34747400fa042439c5828caf19120c8c0678ca8801b13cc004800f001a17ac04680eb03ae018401e90d70aa2434407a81c7020e04d45ea8bf90f56111466e41d786da12dc22890d70aa2120463c806917722b144fc85d317aa03542fb851f1fc503d66428c75190231dc0b5852f028212bc4478a8681d7316c1c38c70811b17ac00690d721a204a4810808d00d2010422a88051eb602541688f2707f21032046d0d7190a2bec64085d524e620740c2891d058d004608480ea801b0034007d12f1965003686b855121a2120421b800f001a004401e926f103632d46448c95195e175425787ee807b04741a94011890210dc6288451096e020486b8551160607cc65a8bd517f1003662f8c710a5e17541bb86ef04c2003425b84e309d614d409a8c730dea3192007d0d7025249bc40e8185217215a465a8b050baa00f2006c44900c62bd45788c6d18ba31c46358521028e12bc2ea9273150e2074411881b0022003400783e1030a1ee43c88f31102e023407a944509fe13f4126824b0daa186c24383e280133da400441b5844e41da089c0db0a5e3e5a088c1d71c010026004931f022606d40888282822704446d18009036a0444116802307fa087c53183c505d504460da8009003213cc14c81111b5609441138d8b0a5e119c40e81130f46042486d42519fca2c1c3d487a308361114425881d1fde119c28f852f16a236546ce87e70c9e22b476f41118532044400c836083e712dc21b848121ae0db409a84eb0ad21c4a088c44909e60bb40118619066628549378b07198205bc989881d1036089c06c81f30f463cc486d90cb070609443e987bb020e04440a38e331c722e6480b89f88667008c9768e3a8533006414c8dab204200648738ead15ce380217ed0b9096e114c29b8fdd086e04bc9d488d308f23b7c3828713207615f400e90e8853313cc810829905fa369c5ab8445160e089c6d08323922e1c1482f42fd82ea008c30c8449142a49bc78d816f2626207440d822705ea07cc3d18f3121b6432c1c180c304a21f543e987bb05fa2f645ee87ec85fb4a7c088429989e60bb46d4844900462f845f28eab053214841994299a4e63aaa0dac0091a624c7c0da8cf10892118440d8f31219604e49d0844905310ace561870506461c4a0dad021026e118440d8f311a6a06d494f8cf0836b439c682412b99f60bf46888fe11acd00262798009036a34c40958e9d1772105c22092bb05660bbc164c43d08aa01a425b84350bc2424c8288c8307990ace164844700822ee4011806908c21ef440e87a321b60da415980ab02120fb420242b3856639721b4c107070a41a45cb42c9a5ae093e20b836882573a74698824f05922ee43298e350256111c32980230a5e1c8c10f856f2466194c011852f255e1c8c40e821f0f46183c10690db228a041c084810f239e384a09dc455008201a409d8489102a))))) (q (q (q (ReplayFast.packedGroup 6 0x382c3d1924b25164b94086821f1741061e29d870b030d06b67b481ad011200240f480251c624bb46cf41e98112006427981d7896e10f422c8069086a17845dc8fa90082185c64183cd081906b604481ad001106ee25b843d08b201a421a85e10d7e006452f84890732458439b904304ce38bc0f4869b043a10b432885c8835b42bc73b84b7087a00644878129243a11cc82792e71d0a203440f8b8d1a923844086886a833b192c31c416d8892111451440f58cba26ba072c447088a3b4a06ac1a901aa06b2044cf690112002427980e5037603d400c845502da067410b8ac703ae080621e80191172117c10f881d17261e8c38a924b257e043c1004217842e0f0c0748ffd1d1620741198cb0842f009499b81df8f46202c92583e907d6041c08784730aa2241c749419d803219540ce844703af1114757416d837605d407a83e503ae05b457182c882db03d40dd81d70caa00645e88175004a0f9420b852f08824aec22f881d10160fac2a891291f523d9406982db117605b20ebc3e50ca602b469e801917a20094385852f08be2074412880b0f8e0fa41f584730aa222dc42f810720c506ee07a81bb03be075a106cc47027d077e00c83e50ca602b40ef82531c82194c012880516ee085c10f8ad5251622e423987a50a3e20348aa820c84a7111c2228f16841b11545dc843d00d20d74300913d086a162c26888d10b91077e32980190626067422384451ce1067638585b70a3e06720ddc0f50376075e00c83e5068906ee07a83e50ca602b469e8019062634620d5c473143d03d607a83e51772003c09d86530c3a06ec2e28bb90276006421e806908b212dc21a85e10d7e320c399813f0d0a087c300918706ba041c28f88b9088e3a4445c844725161e9c3e281ab1d7506ee00c8bb9087a01a422c84b7086a178435f8c831c5e1ccc09f86850c02461c1ae81070a3e34bc69d844708be20943e38d3d03570ea480d40f587ca2ee496b800f0276194c68c8bb9087a01a422c84b7086a00646418733027e087c300835d0a3e22e42238e3e81cb13cc004808901ea03940d58d391d5a4aa440e87a32496043c747802510162e9a0d5d31f0156021469d411180ca2f12072c11101ca0f940d18e3c81cb039471e41a3a63e093a072c20d08aa0104402812901ca0f2c15d80bf061a212495d4111810a044442d81611a46148423984450dfd044604280410222021401283df088e24042ea881b0dce11cc0d18d232876379a0d1c041177220145bc812901ca0b3c5a641a183561dba088d0d51a7503d60d0808901ea06ec08880090112075c279906927ee2ee422c81a31dee38b20ebc1d71d6d04469fb8110837734e40d0c0f5011202ac004808509e641a45dc8459034234ec0d1c25f17461c7c518905109de020400483e50a5e036c20b92bb0a0e14444e68a5715162aec185884103aa068c12941a1815602140eb8d3a8223111c08840f58112002496b80cf9c7a021468c40899ed2022204fc537096e115c7ee80ce811300240ef808901de00640e180f503760a2c04f8d9b255214a440e88b90f46087c9258b93021e1c546e1409f81de0a2c00c81c3087a00949d889010aa2207441187fb0dce1e8c418821f08e6492c6628b930e2a0a640d0809f021e17b46bf41a19b3a363c38e81a08593105c29e8994853314a4519428b8032070c6ca8dd9120220743fd87a3043e492c5c9810f0e2a3a2a0ddc6f7219604e40dd93a107ad06ee6608e3881eb03bc00c81c301ea1fec230821f103a208c3d18b931062492c38a829901de1c5437780170032070c0dd828b1bca370c19d821a851703bc00c81c303761c543778017059214841458b750f3e3622164c10d1b410a669258b6b1d1604343cf8d8281eb005c077801903860ff410f81bb0b320f9420b8237165e210c0f785a10aa229648a2905511ee03d20ddc655037502260448cf085171af438e87548113077c044802b1a6a45bc68c408983be0024044802b026e009423086e7103611cc7988d3522622bca044c00903be0224095c137004a0944936812b1f4e02ca044c1df026e0024145800909e601bc14c858d0c9a114c01280890166090409c8fdb0d6e433c31d8433085e1c6439c9459025224a416484eb0a3e1bbc9509221103a208c40d880b10623cc41f4834909421d52164c1291252139214cc64d0a760f443c38a7108a602241208fdb219e10cc217812912521622037cd6b00de02ca145c24d04a335a41e492070272051ca0141df801200940ef80ef002e00642e2825105160a646cd8de50a663ff49fa881d08e61e8c50f92bf1b0d0a662cc843d096e0f9422389010ff6207410f8e2b1726105c5f7889d0bfa114426c428b8b8a10f400c84b70a6e38ac40e836684a3005c07785c5004a0f941fe821f1f6a0fac224802b0b324c442d08417046e26720efccf103be0024125c02525da34620efc251001213cc0ef83e5082e0fec69c41df84a20024279824b096e14dc2288fdd0892022405982410272145428c848905160a6432690cf0252077a14cc4491aea35e4408941f08c90a2e29b83d10cae1ffc3948a711aea3e6c8b088b684970944004859908920224059824b089200945978a070026210c37382f50d2607ec2ad87c90cce0c1a059c449240e4b0405990ca84a300240428cf100120094224926d0056) (ReplayFast.packedGroup 6 0x3e0c0a580a71fe2076c28c851708562582099c039195103fe715933681f301ec004809f01f200e425a8c6081f3027c01c800909e603e465940fba7c632d207cc43d0a6e12dc1f281291022234c7c38451045e10f425b8fdd1906150c21a841711aa22f419888e481eb03bc63040d587223182069c1450a52009c93888b9068e232c57e80ad843e1544239810f231639da04fc039194d022617b81bb1e7900e60448009015a000c01c809f01a63da40c640d380120f9404480ad007205b404f80d508c2210c00187fb01a63e3c660813301fd027e00483e5011202b401c816d013e3a14001802501ea03e4936846110363cc46cf802b049a055207cc3e502ca3b4401585272542481c40e881f028e202c3a6937f1c1d03d600483e5011202b401c816d013e009407c861901ea49b4230881b1e6203ec0158155965e281c865923f03aa0bd41c181fb0fa21f2207dc0031b3d03d61f2816d1d0a351c768852701ea22e207cc3e502da3a1400180250cba07a423081c9103a206c40f821f0f463cc43a6924b020e03d49368f8f06de270c35780f90026494a07cc00301fe1c746dd40f587ca05b4230881b1e62087c421855102ca3b4494f8a95165e383c09c81ef0df900e67b48009011202b401c80f50112027c00480ad0c32000c1f280b30b32367c224802b050503d60018025038207a43fd8461043e20743d1880b2496041c06ec78d01b9034e0018b9b173a36340ff8e4a807313cc29b80d315c2022404f8e85001200e42398be925cd00e600480ad0112034c04f83e5007202ce0648bee80733a1429b80390686000c25b853708ae3f740ad84f302521ccc05986990e2502ce7428e7720ba04e40ca81b51f1e1fea01cc02507ca059429680b3025200e491040d38a6e022404f8e85015a14b407a409f9ed2022400480ad0006027c39f802507ca034c0b68043031a1b9c23088430ff611cc40e881f0f461d34925810701ba0c9438784e70a3e1ddc3b3877d01aa17cc4c689c9138a0df417986af09420ec48c6928d10022d6496540d59c9603ec76840d3811200240568003013e1cfc1f284f3096e14d406a861908ae1ffc517872b1fba04e4069815508e606b420b8195033205ec44e85b913422b54192870f043e19044cf89770be60e4c4cb82e702d206fc07c41ad945e12dc29a84571fba1cac279864b090609820bdc003032a06647c78ad482ab03543ff81390a6a022400480ad0006027c01283e502aa06540cc928102f506661f28165076e4b020cac0b319e505ee7c78f1b13a1055651787ff01a61cac29a864b02aa059c3878169071a1e120aac64b096e14d422b8fdd0e5628bc3ff84f302aa1c24130415589ce1dfc3c286c7128d035604f8089001202b40018025038207a406a847325ce21ac406881f08be05540bd8e4d049a392a06ece771f1e043c72540d58a6a002404480ad03d2000c04f802507ca0374273870f01aa07246608f8f1c9503760048089015a07a400181c1020e21ac92587a50f461d3440e845f026a000c01283e50b1e03560d68198813f1cfc0448009015a000c01283e509e614ec06a812d013e05b402186e708c2210c239881b0aa248bc5608a6709ce3cc438480dd2112164c2b1865a81bb2d6c603929f1705027e21f8003004a13cc60c868108e6027c0e086e681ab14ec39f8089001202b401283e501ba05b402186e708e64a0c10e81e128ae1dcc0448009015a0f9409480d5082e279c07f40dd801202b40448003004a0f9406e84730dce11246798ad5043e16140d64183945e11ac25b853b08ae3f7439587ff02b606543848182832b11ac432872b08ae3b843bf83cf0d3640ec4b64155920236ea06ec4b7001202b4044853b2506055410e845702b63f740ca864b07ca13cc0948a0901b906560048089015a4a0c0aa821d0ffe192c3958e770a760f9427381950f06105c17f899f176a261210ec003004a0f940e081e90cb611840e485991036207c0d68f8f1e621d340098c0924a5055627981550439098622b84890b1a37b20aac7ff02aa14ec546872b02b6115c4878129084a24bc8629202843b002404480ad0686000c01281e90e024a0c73b84b7121e04a490e842125d20c7c48f81c9066225f20f4c0031a92351c1268cf2835b33cc7c78164833333cc7398dba81cb10342d88406815b3da40448019035a0394004802503d202b40c684610dce210c0e4881d08e6154410f87a32316492c73b810f1c6106366a1818d1a3502b600c80e507ca087474280ad0cbe11842cc881b1e6206646a18cf3253e168c865419988c2207c3a6881b1e6220743d188430aa200943738473087a006404181c92496087c8c58e77021a09849188199274109866be8b8124a50876094801901ca087212cc10f0e2a39da10ec0250a761c2c85684e683d302240d6800903d2087452f824108aa006407280251d0a09846a48e4d04b20802130c01901ca2e340d086e7103a0ef472384730f464afc0748e0b190e39da10eca5f008211545dc8069035a006404484f30e16085c8e585c2842f10f425e811d05f209820f4c089035a00640f48ed31a92039400480250252216c0c38e111d0a149c45c93470dce210c10f810d08e615440798e7683d3022400c81ad01ca002401283e50252216c0c38e85015a2e343738843042220741de84730aa2)) (q (ReplayFast.packedGroup 6 0x28bc39593e513420ba41e7898506fa1c944408f930766088c7b8812f19f504ce044803904de0194001810100fe1144012858d0a6e12dc7ee8129025e2c6c34c813308e611ec24193f50d421a142968731033a3402099c69902b616341078129163625d429b826f27520d0c399910f0e26340467a852d074e2c044c38551108e0f5203fc537096e1144012812f19fe019c21f812d183201fc21a84e908e6087c2e986ef1ede4b9a097c8c5044a4b7c56a86ef0d890406044810100710456223915b00021b9a032cf6900c904061378ad680cb019404480eb04de000c0808c6f15ea2bc462d8033849243ac031844707be24048ad908f2136208c00080330ae24f1c3738fc10ab2154c978846921ed04060758447004e231404480651965029e1d2810081334afc09e81fc80cb0264082844701120f7c012803919ae24041378843103a208c00186e70f46202c2b884730d26029c58f8cfd19de41e42a9806519da029625e806b023a02841c0863707de407c05282e680cb33f458e8b19088e019484784b10966213c41e9223005e00b42c3944d257a091c0fa8792814f00943fd90db06b2045204cc089013204cc0a5812f014d052e044809904de04cc001812f18de2bd45788c5d18b609248758065088e0f7c8ad908f2136000401984b109664f1c978855927f904ee0448cb2826709bc0018cd7027604cc58f879e8277240440d8cd704de000c1f283df026633f467685d5287608f40db413399ae00941378003088e23146d5412f804e111c0448dea822b0adc3fd40899ee600640448cb5022a02246304115804e04542238901278e1b9c40e855108e61e8c925810710310456075808918c209bc0138de9267502267b4808905423dcc097803919ae0452097cf730082115401c8025088e1b9c239826f0bd60a1400c8161025e297c7d486d903ae4892097c025088e1b9c2398901087a022448781871a6a084469e4115811233c2089c04108aa1b6452f91f720864f3a088c1150431022601c8019011204440978111004a00642f58fe50f46207478d8113062a4aa46ec85c51ffa3792089c0251e362b542398111087a0064a32890f1bb10446012890119ae4cec40e821f04422e4c38a8da0811300e4089811108aa09bc00c80890d1e04cc75784450a520802099c5eb050a00640eb40898072044c10f8111177209bc2f5828500320f940448eaf088a118440e8b930e2a3382089c0391fca1e8c40e8ad508e604440208455087a09bc00c813314be119c28f81130e2a321c1e091cb096e170a089c7fb088a4d747d48139003204ec7458e71021e044a09dc5c51d7504ce01c8fe50f4620743d2874d15aa11cc8b1855102222ee413785eb050a00641f280890ff6119c222852d093e094c8408bad1e2104be6d68115889249bc597881b04e239d2088c03914be090401283e5088e240442186e7103a208c40f85710f221d34088859903f24204216858128690446349808300c217ac1ef847501eb03d42ed841f0c42187c36b853f102503d635786b10c4503ae04c800f013e00e400480eb18c20e4407a8c60821719540f640f58e2a08cc07a801917262074954890119b903d638a8233193a11145c9881d14f103ae04c800f013e00e400480f501d603bc62f8c5b08924ed440e881b10163cc45d38001010e481409c810a81d703d498f83e501d603bc62f8c710a5e240440e880b1482105c5f7834b132903ae04080eb010a32840bd881d0f464afc9fb8c8881eb03d4630410ba742317207ac715046600645c985c5103a24046518ffd19d502de22480b68133003c04f8231013102de2228c808133003c04f8039001213cc04c80b70032216c07a40b78216216c08a83df01de2bdc62d8c7118de018c84784ab029602dc4b5410b8466216c38a8bcb215e070c085881d1726029a04cc4f3001200e404f800f0222006404c80f48223026407a812f0e2a42bc11989f103863224085881d1036202c5c98f31175e316c1358c6a8217240422f8cdd0a4e33aa04cc3e525ae4c7c127819b06264b5c0998a5f04824c7c1ef8099096a31740888c708133339c0d08ce8801f3da40858019001e026404f8039001204ec0a88c6082ab47e47a4415182da010412f8b4102aa318400c810f24961e8c40e80851305042e01c8ca9001200e404c810b192a3184087924b0f4620740a8810f27c505469548cdc8217003c04f803900124fdc07a8451087a03ee25e811d1545003e7b4800e81ab042c0a8400f81aa003c04f8039001205b463040d5801200e46548c6101f203ea007c09f0072002406a800e82772ec4632400f813200e400481650132027c01c800907ca13cc09d8c99198e02ac0078e8e8277026404f8039001213cc04083e5001e03ac07c924b0f462074042817a801f01045dc8459096e01a421e800f086a04ec32985e119061ccc09f83631f5218041e692bb081a16d42c886ab057e46ca0bdcce7273232820b6c01901dd059664a8c8918c22a4c65740d5803203520aac01918be021465041518752085204cc099022e12f48ab8381063a19dc3cf413398d612d466d40a795ee1e7a04cc07b007232a4053809f00720024279809918c1011632982a50e16011204cc0f9013203bc00c80fa813312d465983e50132068a07cc10d1911029e25b8537026603e408b8151034e) (q (ReplayFast.packedGroup 6 0x3ac99780cd0a4249cc74f881d1046004c74340eb801e3a5a04fd1e10202003c004826f005217ac006809f23c207847f4932f001e38d4007800904de0f6429e856a813f1154020800f001a00241378a5f0db247dc16b81e6801b3da402e800f013e1144207854f1336012c006409f801e00247b4805d04de027c20780eb04d225940cb8cf0813f3da404f411192861a82080c00f001209bc4918a15001e368a075c06d001e002401490c70f46207402e8f9f13fd027e007800904de077402ec00f1a62017400780090052027c86387a3103a49bc8028d90813f00a4007800900ba027c00780090052089486387a3103a49bc58384451b8d027e0ec90c70f462074112826f24de2c1c2338f9f16c6372c436851f0dde3fbc6e684b70c96060c271405d801e34c404f800f001200a486382250f521f7c0808a5f048209f402e8fa914be010422a8069218e1ea43ef8225048209ec0f887a3103a212c2cc8b071f3e106c43685f70d1a03ac088858d026226f428790248223401472f41018052003c00490c70f462074112826f02022c1c2f584451de207847f78ef28203027c014800f0012297c11290c70f521f7c120827d02b21e8c40e804108aa01a42f5826f160e119c7cf886d0dde1d44080806f1f79040628f8efb096e0bdc34093bd12e63ca476e823f065103ae24b92f0813f003c69880798052003c0ec800880bb431c3d1881d0bd609bc2308467088a3bc443681e10ea23bca018c031218d00e68498434805301e47b98019007200a4142805d168e42e42bd8cb518f231840078009049209bc9378b050b8224646f440978892321203cc029196500e60148285196600e40348019001e002413781b8807301a422a805d003210e44ff91210af6003c004826f14be1afc01c405d801e32aa014cf69001e002402e8079005236ac04b800f00123acc9a08d3880cb09bc134865b12d201949a08196812f103c4ff84210a9e4e8c6d58285012e003416940978056456c75b4079a25e00a2032cda904923ad202ec029050a2ee422a8065212a01e402e40958e562d3c31d842f07fe4422037c50d0c650196032804108aa00a40078009050a025c04a8a5f011a01ba04bc065001e002403c8041177201a4014828504de027c403801b012e1f6405940978082201c5dc82851d6609bc04b818f0191030e85c804108aa2ee4034862b0c4e103456285bf28a6422204bc1f904de025c39f88c30b7502ce240812916a9027e032800f001201e4020845500d200a4137809f0cb6025c39f84370622230c7ad839b04de196c04b828503ce0e2c75981f90091027e0148079001e002413781cc80f300a41428079011342e40b74079801e002452f802900ca01be020845504de1b64a1f9043081e196c4a481f91d6501960328285001e002413780190082115452f86d903cd019622a8069005210e435f8019001e0024142826f14be15ec89089ff00730e6c0208bb900d205f48764029801e3a6c7b9800f1d36003c004802900323a7466b8da28053003c74d800f00323a7401c8019085a297c7938028807300640078e9d0ade00a600c800f001209bc69880232676087c0894013830a1f7c418812e801f3da40098029001d004e009813a805300a4224801308c220743d1891b18c100a6044800f04de004c5b8400f813e003c11880ea802700e401480131ed204441254013807200a4044806500f2004c503844908c2206c79890cb02722cbc015928904e2208c41887df103a06147da92e708e6009466f806f01664cbc09080c31d564a7c6ff40c388a609bc2c681e102024a7c061412182422cb2061ce05018637da080ceb11d16030e24f812e81673ab494f93d91c0101be224846110363cc486581391d5e4f6494f8e02802700e4014808900f20194224846110363cc4597802b251209d412281f503e204447da92e7004a0fac349826f0166154c0378a070892118440d8f312196030c41188310026000c09581e11a7a2c9c23a849f09421d643f986f081670444128407fa18604c420b407980521124503846101b2206c79890cb027214dc09481a48053022401c810100ca09bc0018079026600a403f84531ed204dc0a8402987ca022401c826f000601e408084510296105c0598535132a14bc6cb90ef03f21694014943082970194044803904de000c2288079020204cc08280251ed205440ad852f01b6401495e93f51602207441281ef08e615443d187c7218e2c7c052814a82b712dc677868f10da41149ae8ad50dde147c6ce847328cd05460828025118a11849e386e7052e33bc412855108e614bc06d92bd0f8e02940f7814b99da29fc1ad8cf48267366c802881d1ed21e8c8638cfe825b14bc112904480f302240328039020201e4096826f000604cc9ea821f067104ce0328039011209bc001810100f236b4229812d03c216346d68133088a369a099d3d5043e118440e8823030a1f7c4188da70a424cbc6d78da1025f1bd41d385f904fa1d5c2e9838e825b09bc0018dad19e201fe1378003004a431c46293810f4611146ea881d03c23cea03cc101011200e4137800300ca01fc0978537096e019c21f812d183248e427484730ba61bbc973880f109617e410f8078825f019401c808904de000c080807f02b613bc0ba802507ca04cc20b8bef016616e4025873f0ffe) (ReplayFast.packedGroup 6 0xec51a8cf1000e49042248461103a208c40d880b0fbe3cc40a1807916462c9c69b855721d605540fb83e7048a090c2eb85d90fe611dc12e40798892118440d8f31103a202c6a2855724da0f9c0008078811b02240248065009a000c0198457020a12dc003821f09ee00ec51a8135051a3414678844908c2207440d880b1e62469c3c6408980923462032cf69000e08146788033000e490469b8449009200cc02680070076346422b8a35020a155c93684610002207440d880b1e620f9c902847300c900ce7b4803280df002471a405d801239e2019c00722d2001c01d8451146a01bc02e80490012196c0198d291ab635c400190050aae127467f88ad10364f1c798800106f601ce9028d1480670174003803b08a228d40248105088e175402680031202208c2b8836500660224678824921d601ca044c08919e500ce68d8b21006633ba037c00722d2012402e865b00de34a46a88d49074a14bc4c491ed135d01be003803b08a228d40248105088e175402680031202207441181850ae20d94037808919ea33ec5a18cf28113240440d8f31103a202c22380730aae49b487583e70002092403cc473240a029468340739a8a2cfc019406f9a3634945a18d1c80bb017411580070092041401d8451146a01bc20989ab262a122424685910b161c4c03982e7026a0b041da837280e7082c10283bf054616ac2f7941480df0174003820b0012018609a8b9680bb3da469d8007040a127401d8451146a01240308461103a20940c287c71a5e11440038413262a16444d5848d04ee082c01d8a35040a041402e855100de1fe4a0d86ef052634f2037c0d9020a087c19081d11a3202d429780a51a0a0a3c64f405d800e09dc06c805c80c3013400382051a5e42c4230881b1e6220744058105278e2fe41f38001064211cc68c80a5240a341202ec5d517f217d419e834103223462026c0091a6101260038009015200ec2288a3512f500be0bb8e3c805b001c0bb8e30805304d4116400f8d1e38c2006c00702ee38e2004d1c1000f001c007800d1955001e0268445000e003c004800d005209bc2f5802d005e02dc5888a5f0a5a030c021402fa04200b4017802d009a112402e806e805b01342228007001a00b402480b716262c440348a5f0036098c059402d809a001c0068105009200b405b4049809a106c0078009009200a411284b708ce20743d18185059601d202ec121000d013602e804d2042018402e406f801a14bc63b405d8092003c004805d0052003446084630002206c798806f204231e465790e722623222037c463103a1e8c0068c95001e00240148049001a497401e8c8880bb001c02e806f086e01340348159096e3ef43198a5e80df001c0828089005d0176003804900ba003c0048029044a118c40e87a300ea041c59a8bb908b601a4006885b01f208b4654405d966a001c016c08d1f51001e006802d000e111c04b4007801e00241378007005217ac03780070a3e0172030c51f005e0176030810700b9018625b84371ef9017602e8048805b001c0078009009201b4006826f005217ac03480610886111c222802d19ba2efc52f82f7096e073c3978729158a08fc13390430bd2078c2a381ca80c3001c007800904de00a42f5806100df14b402190d10cb50186810802f009200349fb805d1912042464a405d801e00245c78028805b00b4003c00f00120124014822508ce20743d1818500ea001c083841d09560b1a003c00f001200a4112800d08ce20743d18073000e01845438cb4809b14840068cae809300347b48c60805f0034290852f193900b657c800d8092003c004802900ba089401190c70f4a1e8c3a6881d00de00340fc907126823d4c8148901009a0bc45b28b6106f200b40178254801b003c004802900ba01bc024800d1b92008c8ac406f80de003c004802900ba0894024800d00f20dd477a407980f20172037c049001a297c216862b17dd01760248f69001e34c2024c00f001200a4066805d00923da409b846110363cc467884ed164a34d45948147090201960528d0480bb003c0048029019a019422884b721723da4007800904de012404f80290bd6040429b806f1fba012c17e823f10e6224c02e406f801e00240fc800d13362524037872b0a7202541438abc80df3da4007800903f225240068f5f137e1af469e406588a2003c004826f0092027c0fc800d005217ac32d88ad1336252425b90b9158a171c2e989bf00ca0894011907126820cb499d8fcf073a1d4c28f92b31bc901960248f69001e002400680290bd601946784049886e2ee422a8069001a003c004802904de17ac037804900362cd452f82630186010c39f88c3142e02cc089404980de10dc22a804100d2027c007800903f23da4006802904de17ac32d80430e7e0c444618f5b0482012413f87db0fbe1e8c41190c717a21182024c04108aa3d6c1ce839b0091044e39f853d053501be21b8455008201a404f800d001e00240148a5f022601bc17b8121a17204140b7411384de297c0fc85eb0cb60e6c4a44101801e00240fc8f69257a346204fc00f0012027c01440eb886e123c3bc8a18813f027c066c225038d027e7b4800d1a6d017622984b7148a1e742448a2f1301004e20782d32745003600690d100b900368f0800d001e0024014826f0bd6027c2c681e108a6)))) (q (q (ReplayFast.packedGroup 6 0x6400380531a9100060068f73001a00640078d490012003c00680191ab62d2422485eb050a012469493b5103a206c4058f31006615441f383eb08e6000405280728067003400c800f009234a421e8007007608bc1058d71169217ac1429365198a074478981b107ba35e41618d5121120ea410d86ef26a225cc1f9840d091214f200dc0b104ed003e00391690036003c0378033004e112448093b10dce1ef440e855108e6087c03ec7a32496041c0ba800d17260794079870b25ca2994689406f801a3dcc019800f00360204006801904d201bc12481bd022a25a423980c91c5e34d2037c01b1a5900ce006843d0102006c00781750066112400c80091246038404a80c91036024c3858f31020e022c64981d2806701bc9ea801b0102003400c80090066032407040338036003c0ba8081001200cc7eb807c80df0034004823b1a61006e003800d23fe01bc00d8081002e006c013800d010608bc137800f089217ac48093e304ca1ef440e88231036043c377870b03be20c479885330436453c0bc83a3075a1abc04393530f9e08a204ad3b5001d024e40e881b0f463cc47fa807080df002474c800f00de4ed400d800d045e003c2248011000e00ec00685670af217ac1428009179e42246fc806b2742028408e82730c6e467c33182af07020524482406f801a08bc003801926ca33141ee8237000e082c789800d045e331400d800f00123a7c743810f01aa03f408e8df88037006c006822f046a240440e881b10163cc4049800127622e9c2a88cc500dd024e0078449240a021c09c86ba80df240440e880b07d211cc007800d1a7a34bc06a8af2801f024c04f809500de009c224800f0f79027e003820b001a08bc04a806f004e4ec42a881cb03621124373847327c6041c480881d012600ec2f58285087a027c13287110e1614f471590b307e1027e003803b08a228d425b800d087a08bc105809500de009c2f582852762099407f855109aa45149b38203041901be0378093800e002404980a8812b001c04a8177001a3dcc68c4095801a08d40248d1880fb003400c80090a6a09a4491896680cf009c006872308be087c40e8b930e16077a030c449001a00640048ed301a63b1a019c175001234fc0198a211aa900ce00482088037002400d402f80120b64006401b94f60036003800d00fa00bc00d8033004e49bc40e87a31016492c1ac928a805f112401780330036018415b80ca80670034003801b162a36ac0178033265e0184033800d1d1e1124003801b162a09bc0bb83ed08c620943e3832706d5019e003800d1d1e0a1403380610a5e4ed441287c7064e0252033c03b08a228d40338119244e0284261838102be0e7a04ac00d1c0101f60048ab4805f0184003800d04de00ba030c00d1d02001c00d8b1501de45e4019c00d1a71006e0048e9b001b00cc030800d025a006a019c00722d20034030801b000e2c5401980270012416c4a74061801a006c0308007162a00cc03e8d8d270245a46cb407d800e0034854801a80c3002400384b50151006e03e80b51fd6003403e8033012a01a400380351772027c030826f044a01b4505925d00ea041c00d837b00120ee200dc00702ee041403480091dba384c11f88332742198c00d908a80c3003403e8033012a027c0038009177200d4034826f02ee02d4977881d0f46282c03083d2816b14bc04f4097a53a24a42714095800e09bc0bb800916ce364401d9005103a1e8c505925d1b7a0cac6c0407d800e002455f808900670034224803302fe0034019809f0a5e001c13781770892002423188c1103a206c00087a31e62021c09c93a107a500ce0068007006645a4093805d0067003404080ef006501861bd8e868067001c5dd8033001a11242308061103a1e8c5054061800e082c00480611d0d00ce00480491c69003600391690066001c03e8b15012a45e40068097016a36a404b803300fa02548bc800d000e2c5405a800722f205dc58a800d2552206c41287c70a524cbc05b8e8d064e03446ff40b7800e05dc58a8e7701a2395c70640b5818e4cbc05a8da10aae4aa440e843f10160f9c23988250f8e031c294844504464fb451f86ef27a635ea05ac0c71b3d025e019807d012a00340039179162a025c003917902ee38ea04bc00702ee025c6c5400d9d56001c58a9179001a369c224830f08c2000440d8f31240a155c230881d10160f9c239800702ee10fc9978e8b016a088c51f86ef27a637f205ac0d11c15025e222800702ee49b4230800110363cc41974095800e01f458a8033016a025469b800704de05dc04b4095800e09bc0bb8105012902d6003807d162a00cc1dd80b502ee350c68d8d45018e33ca05ac07d0092001c58a8033012a34dc003807d162a025e68c80c719e1025609b8cf9167a359c6918557276a207440d93c710163cc400083e7240a11cc0528d0e8127082c5cf800680fb00cc04a804d000e09bc0bb8105001210fc9978097033e01f40498f74812f4cbc04b809f00f24aa441287c70a52001c137817700124fb40688df88127024c32d804313d2262204fc007011b09bc046409780123a5a04ac04d22f20172046c17700dd02260048da280cb114401d8a350776019203cc0091d0d019607181252206131a024cc55000d00ce7b480650066115c0248105000e01340018089011a) (ReplayFast.packedGroup 6 0x1c545c98827003a041c7898c4b05821a743318fcd0af2159c239930301b2037c0b7812b062d007600e917680ef08bc1dd820b005e00c4087917710d6024c026855108e6055c9b2936703a201740d882c30e6611441b1401f807610f4117820b00da19543858c15198a007c6008613146a45dc2f18077020e0abc1444077845e042a032c02f010217ac0c6406381de034a022d0311906462a00fc5990aa20a7c00f4031802e0042017d179000d007e2a8810d05fe074200bc01702ea003c018801f00c6020c2f5800d005e019a00bc08102ea003c018801f00da08bc09489f104de13cc00b80450182056c20b85d1133a1af4026406382ea003c0368190806305d4007806d015100b630c8076803f05d4031817502b601941378177003e00b4007401f81a6007c06a80e10062038a032c06500ce05d404080ef001d01960ad80fd02f2007a00bc175002e018e036800e805f009c1ef8249089e018c87c85b30f5e1ecc405857107d603d4869401780ca001c00b815b00c200b40178221215e0522017c249089e0aac006402d804e0924137844f032a00b200bc081000e06440ad8065005e166400b80668323056c0304065815201940bb40ff8a7603fa060cf5d018100161378004807b439c01e4051859e01420c2c4c525b104362a889de81ff19445be402f80c2009c2278417021a00bc0448537025242940c2880b087a3d2c07f410d8c32005c077822f243a024425b8537215e100c0948149046e0134086859a8153056c62a80a882b7001c0ad8190832b0aac1128114832343440c8912f089e186432d90210902010c39f88c3137e268c35e84a1011209244f1419182ee44bc08cc02f023239443ad415ba25e09bc2798007022a19d486b90e70aa215a40ad814904560f1434e82b320bd056e2ea82271e5a0032016c02f005a056c13c8118831b03bc03040f588ea11dc07a418780461e620c2c023096e14dc71590a4830705dc006417f802e01820becad500c10306401937b018105ee8e0800c82f3045425a806082cb05944f141459ed2001a045c145011505b6015816c82df14c49ed416d8f6243e2000c0011d790596000882a82b70004585415980023c1a0aac001186d05460008b8a8297000461e414980023a220a1c0011ac104ee0008c44826f00045e94133800231a2097c0011a4104b60008d64825700046244127800230d2092c001175104860008f048233000466a411580023a92089c0011dfd04160008f0a8203000473340ff80023b3207ec0011d8103ee0008c0281f300046ae40f38002398a074c00119a1038e0008cc881c3000460f40d58002308a069c0011dcd03460008ee2819b000477540cb80023b92063c0011cb1030e0008c20817b000477440b780023c0205ac0011e1902c60008ec8814b0004722409f8002389204ac0011cd5024e0008bd6812300046fd408d8002389a045c0011c4502260008eca810f0004669407d80023bf203cc0011cc901ce0008f0880df000461c4067800239ea030c0011d2901760008ea080a70004751404d80023aa2024c0011b4900ce0008ea6805f000465d402d80022c3a00fc0011aa5006e0008d5e801f00040078e368023000471b400f80f6001a006c0011959002622884b70869001e6998001800e45a40008007040a0042000c0090002003400c8dac8013003c00d80270012001c1378177088e240499d93c70dce207410f80490d1d00762a88b3280370024137800d0bd60a14003801f00d200d45dc8455003608e438a804c8037007c004800f0036001c8b38901104a1f1c41187df001a10f422a80fb1772001c01a806904de05dc2f582851a5e341429783a5051e40dc53f93ed0272036469a9051096e1afc1208435003a09f413f8c830122087c0f7873325fa451200fc00d1ee6007a00dc009000e09bc0bb8f691a31003e004800f005a2ee4003803500d2006c137800d0bd60a14019881d005e08e438a8455009b04d4160869d06f607b41b88373182203243be86790dd63d02019d005003500be3d180790442342a00dc007011a0022007c01b009900260178009001e111c00d8033004e003429780cb08be087c40e87a31726096403840498aa211cc03e4033801234b2017c00900b900b60008088801300340078009045e001c0008205088e17ac142852f25de20743d1802d04ca019c46592bf0e2a03a42398e0716be029200fc00119e1007622880070076003421e85eb050a006400f801d03620f7435f8435081a320c24480bd05861a12016c007001a08d40008bc08013002400382050002368a007c00f00590046034800d0bd60a1400c81d70371003e0248001000e08146c54001800e45a401780330002003c224800d003214bc9da88cb002206ac7014033800e00cc13781770002003c224800d0032002434787fb1cbd00ce019802f001a006400780010892014c76a80610196171410f82371d0a032485a40538002009c0078449001a17ac1428019276a207400887a31016492c8698ba7021e11cc60e80a51c3100be007802e8067003400c800f000e00cc0bb8e4c8067001c01d915d001e0c2400640018002006e7b9800c8003001c000826f02ee003c224800d003234a4802881b1e62065c0458139027a2b92000c007001a00042b78213006645d411d801b03a100ce000800f001a)) (q (ReplayFast.packedGroup 6 0x1041d54035840a0002012c145001a007c012814902ea0124240821f000200d4102801f00c22c5409a87150582198c1b8837307120f6c5dc81ed0efa10f424180691f8a011438a8135058a13a425d90890a9202bc6024049801a007c239848102f900c6267845b21720cda012c00d003e12040308f69000211cc10280250062001a012c025000d010e0348aca80771154007402788aa08bc034843d00121afc8b092fd05860a9c09f401f8086000402580270292007c083803b1ed2010c000820502ee00d40308011000e009458a924b0f521e9c3ef87c5143e0244024805d08b238bc02685311be10126000820502ee0c140084027826a007e021806100022c5400f80a3013a012401a80691f8a3da41028177087a01a40088093000e024401392d500ba116425b8435230e458200fc04900763da4000820502ee02ec06c804f162a0044019800701224afc08487a70f8a1f340268e2f00ba112c00f404f80860182024c0010086287c024403b80760002025c01900932c540304043886e4dd2000c001009100ee1028066806f03cc05580b68063043c376402f8cfe19c42b38918804b0884033401f8a4a050492587a10f4e205c3e2932d056221aa00ec12f0802050a00bc221246d0056034812921ae3c8422a85fe8027088c14040058e264762000c0170032000403d80048003000401290210009000608a80250026001400a8177000e0004058807d003a03a2000c02f004a005406480430062005401780c90086148c002802502ee11342298007044a22b44d78437003e0aac120813722821adc2698000803f10dc04386bd003d00c60648beb011100be0128015000e00140bb802f001a0074029402f8e7e010c025800501f6063a00fd141137d0056003826f09e6009400a800504de13cc0128031006e00bc01d8127003d00ee01b803b089a020435c82e505be1acc0a8806f025605cc24081470d7a29245258495030d00ee002826f09e6007e094848121ae10dc85c8569211213ac00f81491302089c8e988cd01b2405a017c02f004900de002826f09e60f44327853b0f0e24840024031804a19d4006402fa1ce0012015c523212d0096030802f000e009408a802300560014033822525c21e3c56a88cd0f4a154423980d90e9a203409493ef1fb2409c11f8de2805f00140c18025800e05e4002401d8046431c0fc8f44800b00440028016801f12f403584351906287a002c019001e0014019400184de032400089bf1346089435e84a1119a021a002c01d000a3da408a800d005e001a002d1c11ed2001400e826f004a00c4046814301a604f408492bf10d645dc3d384730aa21f14a0b8149026a4fbc48a8055056900c6137802508ae00ec51a9241006214c40278a2f091a00da012c457007628d4012805f00ad013e027812c806f14c428f826f001e020451787ff0e5612240b482d5072e0e341c9805903d60ffc4bb89a1006e261202cc4b708ae10cc21280968063115c01d8a35248209bc007803100b2015c02f805b01923d7c0008225009e0ebc4c4814f135e257c1ec835f0a0a2b2202dca2f091a016a02fc4b700d6047405093a1070202e48c9815f05f500c6920803b04de003c06f80250062430c02d80c91eba0004112805f075e26244d7895f07b20d7c3b58ac880bf0334437807280b7020439f85350ffe1cac0b489b5071a0e4c4c38979006f0e94320403184de020402a803101923d740008037009e24cc4df813d0d7a027a027c0cd270201ca01bc169072e0e3406240318a6a1ffc4a28169072e0e344b38275130d009607380df08ae00ec51a9241096e01ac08e80a127420e044798ab705ce491c2ca805f036607ac2448110800b0074040803b248200940028525006e044a012c11d02e10016040816b004a007400789310a7a1cfc0188004806f03e4068938100f900c639f8081004a05ac49887770ee21df43b38935126e24b449c8689074a0e8441b400184de032400089be805f089419f401d9ed2007200fc69d0e250076003801d010203bc033401d803a4704030401d801a0184011803d22f61e6c04887a32669005e019800f80623da400e8063000e0264048801d00c60204003801f001e005c017811b03020c64050806b001a024c25e915727420b1438a8c870572461c1c0821708f61a1401b85090a923ec45128044805f09240538148803f04547b4801d00c61754124844f000e009c48d875b044a013c0538fcf003e1ea42ac92f51f821f7c97b86d327723d3200ec01d00c2003c30c805b0019007e42888590ae21e8c3f0925123e601d200ecf6900c6018400e800f003e02041248619082a196c0c94025827a022a00fc1190265003e00b801f001e019200fc02f00564d143cd880b0f46036c0b6801f003a0514466924b140202b4869401f804a01dc007c017089e092400f800e80ef005c0128065803a38c2012c02f00564d143cd880b0f4605b400e80171ed20094003924b1fca041c10f80dc805f00bc0a24063803a019a017c0230056007400b802f014a031c23f85b3020215b403c402f803a113c04080db02c9007e34782aa803b007401880db005e008c2278799027a0244011844f22690076006801d082a1664017808102fd00760178081238217448e08081005e0194031822f0776082c01880170c32018400f80770292) (q (ReplayFast.packedGroup 6 0xe9415b80ed002d003e09b81f3035d0036012801b02424c9c86340079ed200140ba802500c604e4005809303f2006c0aa80070006048403090c7007a00a43d3876502921f1406d8188800f00940238019225e105c0244005800e00140498003001e00d400681f900a2032a007c00500f201840fc817a800f002c7b48093087a001c01a801f23820eec097806100be11cc241847b001e1bb401d802f0511001e002800d03f244bc20b8056800b3da4049805d00be00144718014800b3da40038f6900ba017c01a8417044a0044002405f8d1e04ba02ec05d026e3da4049805f002b0054028c00b090210dc0948051026e435c02c90b9005224842b4853b212209b202fc137007a002c049812f005a00a41208289261d01767b4805d006a007c097938b00c1017620b80110041015e03c80cb00aa000c00c805c8027036c009402180060182002c00301a50006002800100ae0082022c005008a0002004c057001100a602b802880bb0bbc000405b80ae0d52029cfaf0001014602b8912809f1b640004049800a50fc0004003800200140014043800a472a020c00523ee000201dc05706c500e68288000806f015c2ff403380ae10d2018c00500cd009e0a98000801711540004005800200140058093087a010c13784f319061ccc0134023825203fa00ec4170039004621e801c8017002c008401d8002015c22a92bb0882297c7d487790071002e0058005045e194c2b78925007e0132008c0530002002c98f82050b320d12005c0570002001421e826f09e644845a3857b217208bc0208049099a0fca002c01d000a015402e4005802200140008115028a01b40558032800b00040a28115000a097c8288139010a01845dc8001028a042408a8205001a008c03887a70f8a036c0c5851f0f4a1d343d087b70f52212c13784f30062419c00580f1083a1f9a00ec001000a12bc13784f3028a045401d931f096a201402780bd003a00dc066404f8076000422a805100822de413784f3177202ca01dc005002200ec0004005800a024201bc53b006d00ee0a28109040a003401184af209a05041a8403782524952016ca5f0001007600085d50082115438e804e800b39540038001007a3954002814900d608140068023003a00640168061019e043c03887a70f8a00dc09c8163010a041470a8112806f00040028149003a00640168e55007a0184067810f040a003401180710f4a1d3412f93831e4500b61548000803b000472a826f09e64e840a68093005a00ec00e402d800200f49d0814d00c2024c0b18139040a00340118e55000a052413784f308aa00ac01b80cf021e106470a402b887a003a002c11f000e000401682a9005a048c000825f00822d04000806b0a7a00640028205007a03040308417010a044c090802b020900b6000806d000a01ac091805b00be05340328659003a00dc29e8523005a056435e80c115b50196000805f029a016c03581c480bf12f467140058002216c002401d800201ac04a806f01690016000804108aa01dc049806b04de13cc102800d00b614f48e6805f055a4aec206840f0b5a162c2c885b500c201d439d800500ca01a400e80852652041408089d3258e036c181890a80d3015c10b406580ae024c13784f309c2137415e400580b601ac39d853d239a024c13784f30d82061400288bb02924ae401b807301ae149404a405f800201ac02d853d239a01dc02f86531f5200740ae848f223219cc33d807d0e2e048c0758061010a045202fc00100b616fc035853d08aa024c13784f300d2096c03f807d00be123c103811d1436040c03d834d0539017e00084bd02ba019402f8f6680ff00042df84bd223205740328f670246137c18040698002016c22a809304de13cc0349119000209bc279816080fb01ac02d853d28d101ee33d86730e2e0d3c36f4077800201ac12f864d0082163482881311eaa18ea03ac00104de13cc166825b052101be055810480d701ac037851f00ea00f4030807700f60524039c001274204e40398f69003901ce0008205001a021408080db021e01ca03dc00100ee01ac01e806100ea12f402d826f09e608141e3823102461c3c00e93a122ae0e0418c808502ba1cf40a5807d0cae01ec2cf407d868a000203dc00100ae010422a82070d8e0b9c12b8591052a103418d80be80ef0004049826f09e600ee21e803a80eb00f4000826f09e6193c12f86b708b601a402d8205008201fc88c816080df0004102803d00de09bc279864f04be1adc22d806900b6010403f848f223219ec0b38c7e80df000402b91cd097a01ac02d826f09e604749df801d00de04940808455008202140308437158a13a4272870f0e021c2423c86850a964cc48e7406f8002016c03591cd097a04749df8037003a081400680db0a4a00f49d0915700c204e40ae911d00e6043c037814880e746040c5406f8002016c10283c70e1e059c3c291190cae165a01bc001006e044a035c001029a0f4408b853b035101a600082d105ba057404d4065800205749ee40639f52000202fc3572265016e9fb800080b30104000405780d20002009c1f921021f740094015802a0002025c70b0095015696b8000809f148c417404b92ae087c94583c10f4a10bc4068bc70c1900d601a8176809311545dc8ffe8043472c04785c31b0a03dc0f18020808b) (ReplayFast.packedGroup 3 0x1370002018c0028061000610f400c800b012600ac020804505c21de400485070912320c1bf916080030004003801900a60082003c00121a20084094800100aa0164005800701ca003401380430071003621e9119091e4b942368032800f00048688055007e001c7bb843d001a04ec60b853b009500360948001012622fc0264007800215b402a803f0186008c0664005a1a20006018800502ea00940238007087a007400c802d00c6002c04990d71e42120409b803700b60002003c0071ed200140ba8025005a09040058059009e018c049800300c200340078149074a004400981428023)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34350 : (runProg 6 (evenMask 217) (s34350,get4 s34350 0) p34350).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H4 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5902 := (m.poolC false [20] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 20] [24] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 20] [58] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 20] [58] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6409 := (m.poolC false [20, 33] [24] 0 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6411 := (m.poolC false [20, 33] [58] 0 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6431 := (m.poolC false [20, 46] [58] 0 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6435 := (m.poolC false [20, 51] [58] 0 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6437 := (m.poolC false [20, 53] [24] 0 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6439 := (m.poolC false [20, 53] [58] 0 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6443 := (m.poolC false [20, 54] [58] 0 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 54] [58] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6699 := (m.poolC false [51, 63] [58] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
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
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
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
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h44 h56 h72 h74 h82 h85 h99 h104 h108 h110
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u10 := (R u74 Z459 74)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s34350 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3614,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u82 Z1018 82),Z5109,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u99 Z1800 99),(R Z6461 u104 104),(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨Z2788,(R (R Z7329 u21 21) u85 85),Z2788,Z2788⟩⟩,⟨⟨Z300,Z3886,Z300,Z300⟩,⟨(R (R Z1227 u8 8) u56 56),Z5481,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u110 (R u74 Z2161 74) 110),Z6743,(R u110 (R u74 Z2161 74) 110),(R u110 (R u74 Z2161 74) 110)⟩,⟨(R u121 Z2943 121),(R (R Z7575 u21 21) u85 85),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z668,(R Z4714 u56 56),Z668,Z668⟩,⟨(R u91 Z1425 91),(R (R Z5977 u21 21) u85 85),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2407,Z6900,Z2407,Z2407⟩,⟨(R u110 Z3187 110),(R Z7810 u104 104),(R u110 Z3187 110),(R u110 Z3187 110)⟩⟩,⟨⟨Z787,(R (R Z4847 u8 8) u72 72),Z787,Z787⟩,⟨(R u27 Z1566 27),Z6247,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2594,Z7058,Z2594,Z2594⟩,Z3312⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3692,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z1109,Z5165,Z1109,Z1109⟩,⟨(R u101 Z1889 101),(R Z6538 u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2830 u56 56),Z7359,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R Z4015 u8 8) u72 72),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5661,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2239 44),Z6790,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2978 121),(R (R (R Z7607 u21 21) u85 85) u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u110 Z706 110),(R (R Z4765 u8 8) u72 72),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R Z1498 u85 85),Z6041,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u44 Z2440 44),(R Z6938 u104 104),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3233⟩,⟨⟨Z822,(R (R (R Z4867 u8 8) u36 36) u72 72),Z822,Z822⟩,⟨Z1614,Z6307,Z1614,Z1614⟩,⟨Z2662,(R (R Z7096 u21 21) u85 85),Z2662,Z2662⟩,Z3372⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3799,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1148,Z5214,Z1148,Z1148⟩,⟨(R u101 Z1941 101),(R Z6624 u104 104),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2857,(R (R Z7422 u21 21) u85 85),Z2857,Z2857⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4162,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u82 (R u74 Z1350 74) 82),(R Z5776 u36 36),(R u82 (R u74 Z1350 74) 82),(R u82 (R u74 Z1350 74) 82)⟩,⟨(R u101 Z2316 101),Z6834,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3074,(R Z7644 u104 104),Z3074,Z3074⟩⟩,⟨⟨Z728,(R (R Z4788 u8 8) u72 72),Z728,Z728⟩,⟨Z1520,Z6088,Z1520,Z1520⟩,⟨(R u57 Z2497 57),(R Z6974 u104 104),(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3265⟩,⟨⟨(R u82 Z920 82),(R (R (R Z4899 u8 8) u56 56) u72 72),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1644,(R (R Z6402 u21 21) u85 85),Z1644,Z1644⟩,⟨Z2690,Z7125,Z2690,Z2690⟩,Z3470⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3839,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1193,(R Z5380 u36 36),Z1193,Z1193⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R Z6718 u21 21) u85 85),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R Z2911 u104 104),Z7452,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨Z596,(R Z4454 u56 56),Z596,Z596⟩,⟨(R u91 Z1390 91),(R Z5853 u56 56),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u110 Z2374 110),Z6878,(R u110 Z2374 110),(R u110 Z2374 110)⟩,⟨(R u121 Z3138 121),Z7730,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z764,(R (R Z4810 u8 8) u72 72),Z764,Z764⟩,⟨Z1542,Z6129,Z1542,Z1542⟩,⟨Z2570,(R Z7013 u104 104),Z2570,Z2570⟩,Z3294⟩,⟨⟨(R u91 Z971 91),Z5073,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6433 u21 21) u85 85),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u101 Z2732 101),Z7169,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3632,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u82 Z1026 82),Z5132,(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R u99 (R Z1814 u97 97) 99),Z6483,(R u99 (R Z1814 u97 97) 99),(R u99 (R Z1814 u97 97) 99)⟩,⟨Z2794,Z7333,Z2794,Z2794⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z3974 u8 8) u72 72),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1234,(R Z5504 u56 56),Z1234,Z1234⟩,⟨(R u99 Z2207 99),(R (R Z6766 u21 21) u85 85),(R u99 Z2207 99),(R u99 Z2207 99)⟩,⟨(R u57 Z2947 57),(R (R (R Z7580 u21 21) u85 85) u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z673,(R (R (R Z4741 u8 8) u36 36) u72 72),Z673,Z673⟩,⟨(R u91 Z1429 91),Z5990,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2417,Z6921,Z2417,Z2417⟩,⟨(R u110 Z3196 110),(R Z7814 u104 104),(R u110 Z3196 110),(R u110 Z3196 110)⟩⟩,⟨⟨(R Z798 u8 8),(R (R (R Z4855 u8 8) u56 56) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1580 91),(R Z6262 u104 104),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2621,Z7067,Z2621,Z2621⟩,Z3316⟩⟩,⟨⟨⟨Z88,Z3727,Z88,Z88⟩,⟨(R (R Z1117 u18 18) u21 21),Z5175,(R (R Z1117 u18 18) u21 21),(R (R Z1117 u18 18) u21 21)⟩,⟨(R u101 Z1895 101),Z6557,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2837,(R Z7375 u104 104),Z2837,Z2837⟩⟩,⟨⟨(R u74 Z488 74),(R (R Z4026 u8 8) u72 72),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5710 u36 36),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 (R Z2249 u36 36) 44),(R (R Z6807 u21 21) u85 85),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u121 Z2982 121),(R (R (R Z7611 u21 21) u85 85) u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u110 (R u74 Z710 74) 110),(R (R Z4769 u8 8) u72 72),(R u110 (R u74 Z710 74) 110),(R u110 (R u74 Z710 74) 110)⟩,⟨Z1502,(R (R Z6052 u21 21) u85 85),Z1502,Z1502⟩,⟨Z2444,Z6944,Z2444,Z2444⟩,Z3240⟩,⟨⟨(R Z827 u72 72),(R (R Z4880 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1622,(R Z6320 u104 104),Z1622,Z1622⟩,⟨(R (R Z2673 u36 36) u56 56),(R (R Z7103 u21 21) u85 85),(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,Z3378⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3814,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1158,Z5282,Z1158,Z1158⟩,⟨(R u37 Z1962 37),(R Z6628 u104 104),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2889,Z7430,Z2889,Z2889⟩⟩,⟨⟨(R u91 Z546 91),Z4186,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1377 27),(R Z5786 u36 36),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u110 Z2356 110),(R Z6840 u104 104),(R u110 Z2356 110),(R u110 Z2356 110)⟩,⟨(R Z3099 u108 108),(R Z7662 u104 104),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z749,(R (R (R Z4795 u8 8) u56 56) u72 72),Z749,Z749⟩,⟨Z1526,Z6096,Z1526,Z1526⟩,⟨(R u121 Z2523 121),Z6980,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3271⟩,⟨⟨(R u82 (R Z930 u66 66) 82),(R (R Z4903 u8 8) u72 72),(R u82 (R Z930 u66 66) 82),(R u82 (R Z930 u66 66) 82)⟩,⟨Z1648,(R (R Z6409 u21 21) u85 85),Z1648,Z1648⟩,⟨Z2695,Z7133,Z2695,Z2695⟩,Z3508⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3858,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1197 u85 85),(R Z5412 u56 56),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u57 Z2070 57),(R Z6723 u104 104),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u57 Z2925 57),(R Z7466 u104 104),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z608,Z4510,Z608,Z608⟩,⟨Z1394,(R Z5870 u56 56),Z1394,Z1394⟩,⟨(R u110 Z2379 110),Z6882,(R u110 Z2379 110),(R u110 Z2379 110)⟩,⟨(R u121 Z3149 121),(R Z7746 u104 104),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z771,(R (R (R Z4822 u8 8) u56 56) u72 72),Z771,Z771⟩,⟨Z1547,Z6150,Z1547,Z1547⟩,⟨(R u82 Z2577 82),Z7028,(R u82 Z2577 82),(R u82 Z2577 82)⟩,Z3299⟩,⟨⟨(R u91 Z980 91),(R Z5084 u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z6437 u21 21) u85 85),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R Z2748 u85 85),Z7296,(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3641,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u82 Z1030 82),(R Z5151 u36 36),(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R u99 Z1848 99),Z6513,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2802,Z7341,Z2802,Z2802⟩⟩,⟨⟨Z345,(R (R Z3986 u8 8) u72 72),Z345,Z345⟩,⟨Z1245,(R Z5581 u56 56),Z1245,Z1245⟩,⟨(R u44 Z2224 44),Z6776,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 Z2953 57),(R (R Z7586 u21 21) u85 85),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z694 u10 10) u46 46),(R (R Z4752 u8 8) u72 72),(R (R Z694 u10 10) u46 46),(R (R Z694 u10 10) u46 46)⟩,⟨(R Z1469 u21 21),Z6010,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2427,Z6928,Z2427,Z2427⟩,⟨(R u110 Z3201 110),Z7844,(R u110 Z3201 110),(R u110 Z3201 110)⟩⟩,⟨⟨(R Z803 u8 8),(R (R (R Z4859 u8 8) u36 36) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1590 91),Z6289,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u99 Z2630 99),Z7072,(R u99 Z2630 99),(R u99 Z2630 99)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3756,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1135,(R Z5179 u56 56),Z1135,Z1135⟩,⟨(R u101 Z1902 101),Z6566,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2845,(R (R Z7411 u21 21) u85 85),Z2845,Z2845⟩⟩,⟨⟨(R u74 Z497 74),(R (R Z4038 u8 8) u72 72),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1307,(R Z5748 u56 56),Z1307,Z1307⟩,⟨(R u37 Z2294 37),(R (R Z6814 u21 21) u85 85),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7626 u21 21) u85 85),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u74 Z714 74),(R (R Z4777 u8 8) u72 72),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1508,Z6061,Z1508,Z1508⟩,⟨(R u44 Z2454 44),(R (R Z6961 u21 21) u85 85),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3251⟩,⟨⟨(R u82 (R u65 Z866 65) 82),(R (R Z4886 u8 8) u72 72),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1628,Z6337,Z1628,Z1628⟩,⟨Z2679,Z7107,Z2679,Z2679⟩,Z3385⟩⟩,⟨⟨⟨Z175,Z3820,Z175,Z175⟩,⟨(R Z1170 u21 21),(R Z5330 u36 36),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 (R u99 Z1995 99) 101),Z6689,(R u101 (R u99 Z1995 99) 101),(R u101 (R u99 Z1995 99) 101)⟩,⟨Z2896,Z7439,Z2896,Z2896⟩⟩,⟨⟨(R u91 Z555 91),Z4250,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1381 91),Z5799,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u110 Z2365 110),(R Z6858 u104 104),(R u110 Z2365 110),(R u110 Z2365 110)⟩,⟨(R Z3103 u108 108),Z7679,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z754,(R (R Z4800 u8 8) u72 72),Z754,Z754⟩,⟨Z1533,Z6112,Z1533,Z1533⟩,⟨Z2541,Z6990,Z2541,Z2541⟩,Z3280⟩,⟨⟨(R u82 (R Z935 u66 66) 82),Z5022,(R u82 (R Z935 u66 66) 82),(R u82 (R Z935 u66 66) 82)⟩,⟨Z1652,(R (R (R Z6417 u21 21) u85 85) u104 104),Z1652,Z1652⟩,⟨Z2699,(R Z7149 u104 104),Z2699,Z2699⟩,Z3536⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z3873,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1202,Z5441,Z1202,Z1202⟩,⟨(R Z2112 u97 97),Z6729,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u121 Z2932 121),Z7481,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z640,Z4546,Z640,Z640⟩,⟨(R u27 Z1400 27),Z5953,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2385,(R (R Z6888 u21 21) u85 85),Z2385,Z2385⟩,⟨Z3160,Z7761,Z3160,Z3160⟩⟩,⟨⟨Z775,(R (R (R Z4834 u8 8) u56 56) u72 72),Z775,Z775⟩,⟨Z1551,Z6162,Z1551,Z1551⟩,⟨Z2581,Z7032,Z2581,Z2581⟩,Z3304⟩,⟨⟨Z995,Z5093,Z995,Z995⟩,⟨Z1752,(R (R Z6441 u21 21) u85 85),Z1752,Z1752⟩,⟨Z2762,Z7304,Z2762,Z2762⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3670,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1034,(R Z5155 u36 36),Z1034,Z1034⟩,⟨(R u37 Z1879 37),Z6526,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2806,Z7351,Z2806,Z2806⟩⟩,⟨⟨(R Z350 u72 72),(R (R Z4002 u8 8) u72 72),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R Z1251 u72 72),(R Z5604 u56 56),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u44 Z2230 44),Z6782,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2974 121),(R (R Z7593 u21 21) u85 85),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u74 Z702 74),(R (R Z4760 u8 8) u72 72),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1483,Z6029,Z1483,Z1483⟩,⟨Z2432,(R (R Z6933 u21 21) u85 85),Z2432,Z2432⟩,⟨Z3211,Z7851,Z3211,Z3211⟩⟩,⟨⟨Z810,(R (R (R Z4863 u8 8) u36 36) u72 72),Z810,Z810⟩,⟨(R u91 Z1597 91),(R (R Z6300 u21 21) u85 85),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2647,Z7079,Z2647,Z2647⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3780,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u82 Z1139 82),Z5184,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u101 Z1937 101),(R Z6616 u104 104),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2853,(R (R Z7418 u21 21) u85 85),Z2853,Z2853⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z4130,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u74 Z1345 74),(R Z5771 u36 36),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u110 (R u101 Z2307 101) 110),Z6819,(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7631 u21 21) u85 85),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z724,(R (R Z4783 u8 8) u72 72),Z724,Z724⟩,⟨Z1513,(R Z6072 u104 104),Z1513,Z1513⟩,⟨Z2471,(R (R Z6968 u21 21) u85 85),Z2471,Z2471⟩,Z3260⟩,⟨⟨(R u82 Z913 82),(R (R Z4891 u8 8) u72 72),(R u82 Z913 82),(R u82 Z913 82)⟩,⟨Z1640,Z6345,Z1640,Z1640⟩,⟨Z2685,Z7115,Z2685,Z2685⟩,Z3443⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u72 72),Z3825,(R (R Z189 u66 66) u72 72),(R (R Z189 u66 66) u72 72)⟩,⟨Z1181,(R Z5376 u36 36),Z1181,Z1181⟩,⟨(R u101 Z1999 101),Z6699,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R Z2906 u104 104),(R Z7445 u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z565,Z4362,Z565,Z565⟩,⟨(R u91 Z1385 91),(R Z5843 u56 56),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u110 Z2369 110),Z6874,(R u110 Z2369 110),(R u110 Z2369 110)⟩,⟨(R u57 Z3118 57),Z7693,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z759,(R (R Z4805 u8 8) u72 72),Z759,Z759⟩,⟨Z1537,Z6121,Z1537,Z1537⟩,⟨Z2558,Z6998,Z2558,Z2558⟩,(R Z3290 u56 56)⟩,⟨⟨(R u27 Z945 27),Z5039,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1656,(R (R Z6429 u21 21) u85 85),Z1656,Z1656⟩,⟨(R u37 Z2708 37),Z7165,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3545⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u72 72),Z3880,(R (R Z294 u66 66) u72 72),(R (R Z294 u66 66) u72 72)⟩,⟨(R Z1222 u8 8),Z5462,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u110 Z2148 110),(R (R Z6735 u21 21) u85 85),(R u110 Z2148 110),(R u110 Z2148 110)⟩,⟨(R u121 Z2939 121),(R (R Z7568 u21 21) u85 85),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z647,Z4662,Z647,Z647⟩,⟨(R u91 Z1421 91),Z5958,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2401,Z6896,Z2401,Z2401⟩,⟨Z3180,Z7767,Z3180,Z3180⟩⟩,⟨⟨Z780,(R (R Z4842 u8 8) u72 72),Z780,Z780⟩,⟨(R u27 Z1558 27),(R (R Z6241 u21 21) u85 85),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u82 Z2585 82),Z7036,(R u82 Z2585 82),(R u82 Z2585 82)⟩,Z3308⟩,⟨⟨Z1008,Z5099,Z1008,Z1008⟩,⟨(R (R Z1762 u66 66) u97 97),(R (R Z6445 u21 21) u85 85),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R Z7322 u21 21) u85 85),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3599⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3615,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u82 Z1019 82),(R Z5128 u36 36),(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R u99 Z1801 99),(R Z6464 u104 104),(R u99 Z1801 99),(R u99 Z1801 99)⟩,⟨Z2790,(R (R Z7330 u21 21) u85 85),Z2790,Z2790⟩⟩,⟨⟨Z318,Z3888,Z318,Z318⟩,⟨Z1229,Z5487,Z1229,Z1229⟩,⟨(R u110 (R u74 Z2162 74) 110),Z6745,(R u110 (R u74 Z2162 74) 110),(R u110 (R u74 Z2162 74) 110)⟩,⟨(R u121 Z2944 121),(R (R Z7576 u21 21) u85 85),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z669,Z4722,Z669,Z669⟩,⟨(R u91 Z1426 91),(R (R Z5978 u21 21) u85 85),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2412,Z6917,Z2412,Z2412⟩,⟨(R u110 Z3192 110),(R Z7811 u104 104),(R u110 Z3192 110),(R u110 Z3192 110)⟩⟩,⟨⟨Z790,(R (R Z4848 u8 8) u72 72),Z790,Z790⟩,⟨(R u27 Z1570 27),Z6248,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2615 u35 35),Z7063,(R Z2615 u35 35),(R Z2615 u35 35)⟩,Z3313⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3694,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1110,Z5169,Z1110,Z1110⟩,⟨(R u101 Z1891 101),(R Z6539 u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2831 u56 56),(R Z7372 u104 104),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R Z4018 u8 8) u72 72),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5667 u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2242 44),Z6791,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2979 121),(R (R (R Z7608 u21 21) u85 85) u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u110 Z707 110),(R (R Z4766 u8 8) u72 72),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R Z1499 u85 85),(R (R Z6049 u21 21) u85 85),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u44 Z2441 44),Z6941,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3234⟩,⟨⟨(R Z824 u72 72),(R (R (R Z4872 u8 8) u56 56) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1616,(R Z6317 u104 104),Z1616,Z1616⟩,⟨(R (R Z2668 u36 36) u56 56),(R (R Z7097 u21 21) u85 85),(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,Z3373⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3810,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1154,Z5215,Z1154,Z1154⟩,⟨Z1958,(R Z6625 u104 104),Z1958,Z1958⟩,⟨Z2858,Z7424,Z2858,Z2858⟩⟩,⟨⟨(R u27 Z518 27),(R Z4174 u56 56),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u82 (R u74 Z1353 74) 82),(R (R Z5779 u36 36) u56 56),(R u82 (R u74 Z1353 74) 82),(R u82 (R u74 Z1353 74) 82)⟩,⟨(R u101 Z2317 101),Z6835,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3089,Z7647,Z3089,Z3089⟩⟩,⟨⟨Z729,(R (R (R Z4789 u8 8) u36 36) u72 72),Z729,Z729⟩,⟨Z1521,Z6090,Z1521,Z1521⟩,⟨Z2511,Z6977,Z2511,Z2511⟩,Z3267⟩,⟨⟨(R u82 Z922 82),(R (R (R Z4900 u8 8) u56 56) u72 72),(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1645,(R (R Z6405 u21 21) u85 85),Z1645,Z1645⟩,⟨Z2691,Z7126,Z2691,Z2691⟩,Z3471⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3840,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1194,(R Z5381 u36 36),Z1194,Z1194⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6719,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2915 57),(R Z7463 u104 104),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u74 Z602 74),Z4470,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u91 Z1391 91),(R Z5857 u56 56),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u110 Z2376 110),Z6879,(R u110 Z2376 110),(R u110 Z2376 110)⟩,⟨(R u121 Z3142 121),(R Z7743 u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z765,(R (R Z4811 u8 8) u72 72),Z765,Z765⟩,⟨Z1543,Z6130,Z1543,Z1543⟩,⟨(R u82 Z2571 82),(R Z7014 u104 104),(R u82 Z2571 82),(R u82 Z2571 82)⟩,Z3296⟩,⟨⟨(R u91 Z973 91),(R Z5078 u36 36),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z6434 u21 21) u85 85),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u101 Z2734 101),Z7170,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3633,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u82 Z1027 82),(R Z5134 u56 56),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u99 (R Z1815 u97 97) 99),Z6484,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨Z2797,Z7338,Z2797,Z2797⟩⟩,⟨⟨(R Z324 u8 8),(R (R Z3978 u8 8) u72 72),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1236,(R Z5544 u36 36),Z1236,Z1236⟩,⟨(R u99 Z2211 99),Z6768,(R u99 Z2211 99),(R u99 Z2211 99)⟩,⟨(R u57 Z2948 57),(R (R Z7583 u21 21) u85 85),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z674,(R (R Z4744 u8 8) u72 72),Z674,Z674⟩,⟨(R u91 Z1430 91),(R Z5997 u104 104),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2418,Z6922,Z2418,Z2418⟩,⟨(R u110 Z3198 110),(R Z7816 u104 104),(R u110 Z3198 110),(R u110 Z3198 110)⟩⟩,⟨⟨(R Z799 u8 8),(R (R Z4856 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1584 91),(R Z6264 u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u99 Z2623 99),(R (R Z7069 u21 21) u85 85),(R u99 Z2623 99),(R u99 Z2623 99)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3739,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u82 Z1132 82),Z5176,(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨(R u101 Z1896 101),Z6559,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2839,Z7389,Z2839,Z2839⟩⟩,⟨⟨(R u74 Z489 74),(R (R (R Z4033 u8 8) u56 56) u72 72),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5734 u56 56),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2276,(R (R Z6808 u21 21) u85 85),Z2276,Z2276⟩,⟨Z2998,(R (R Z7623 u21 21) u85 85),Z2998,Z2998⟩⟩,⟨⟨Z711,(R (R Z4772 u8 8) u72 72),Z711,Z711⟩,⟨Z1504,Z6056,Z1504,Z1504⟩,⟨Z2445,Z6945,Z2445,Z2445⟩,Z3245⟩,⟨⟨(R Z828 u72 72),(R (R Z4882 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1623,Z6329,Z1623,Z1623⟩,⟨Z2674,(R (R Z7104 u21 21) u85 85),Z2674,Z2674⟩,Z3380⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3816,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1167,Z5289,Z1167,Z1167⟩,⟨(R u37 Z1972 37),Z6676,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2890,Z7431,Z2890,Z2890⟩⟩,⟨⟨(R u91 Z548 91),Z4206,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1378 91),(R Z5787 u36 36),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u110 Z2358 110),Z6843,(R u110 Z2358 110),(R u110 Z2358 110)⟩,⟨Z3100,(R Z7663 u104 104),Z3100,Z3100⟩⟩,⟨⟨Z751,(R (R Z4796 u8 8) u72 72),Z751,Z751⟩,⟨Z1527,Z6098,Z1527,Z1527⟩,⟨(R u121 Z2525 121),Z6982,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3274⟩,⟨⟨(R u82 (R Z932 u66 66) 82),(R Z4917 u56 56),(R u82 (R Z932 u66 66) 82),(R u82 (R Z932 u66 66) 82)⟩,⟨Z1649,(R (R Z6410 u21 21) u85 85),Z1649,Z1649⟩,⟨Z2696,Z7135,Z2696,Z2696⟩,Z3509⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3861,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1198 u85 85),(R Z5414 u56 56),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u121 Z2093 121),Z6726,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2929 57),(R Z7467 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z616 u108 108),Z4526,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u27 Z1395 27),(R Z5871 u56 56),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u110 Z2380 110),Z6883,(R u110 Z2380 110),(R u110 Z2380 110)⟩,⟨(R u121 Z3150 121),(R Z7747 u104 104),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z772,(R (R Z4826 u8 8) u72 72),Z772,Z772⟩,⟨Z1548,Z6152,Z1548,Z1548⟩,⟨Z2578,Z7029,Z2578,Z2578⟩,Z3300⟩,⟨⟨(R u91 Z982 91),Z5085,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z6438 u21 21) u85 85),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2753,Z7297,Z2753,Z2753⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3661,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u82 Z1031 82),(R Z5152 u36 36),(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R u99 Z1854 99),Z6520,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2803,Z7343,Z2803,Z2803⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z3990 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1248 u72 72),Z5587,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u44 Z2226 44),Z6777,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u57 Z2954 57),(R (R Z7587 u21 21) u85 85),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u74 Z698 74),(R (R Z4753 u8 8) u72 72),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R Z1473 u21 21),Z6012,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2429,Z6929,Z2429,Z2429⟩,⟨(R u110 Z3203 110),Z7846,(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩,⟨⟨Z804,(R (R (R Z4860 u8 8) u36 36) u72 72),Z804,Z804⟩,⟨(R u91 Z1591 91),(R (R Z6297 u21 21) u85 85),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u99 Z2632 99),(R Z7074 u104 104),(R u99 Z2632 99),(R u99 Z2632 99)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3763,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1136,Z5180,Z1136,Z1136⟩,⟨(R u101 Z1903 101),(R Z6610 u104 104),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2847,(R (R Z7412 u21 21) u85 85),Z2847,Z2847⟩⟩,⟨⟨(R u74 Z498 74),(R (R Z4042 u8 8) u72 72),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R Z1330 u10 10),(R Z5749 u56 56),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u37 Z2296 37),(R (R Z6815 u21 21) u85 85),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7627 u21 21) u85 85),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u110 (R u74 Z715 74) 110),(R (R (R Z4780 u8 8) u56 56) u72 72),(R u110 (R u74 Z715 74) 110),(R u110 (R u74 Z715 74) 110)⟩,⟨Z1509,Z6062,Z1509,Z1509⟩,⟨Z2455,(R (R (R Z6963 u21 21) u85 85) u104 104),Z2455,Z2455⟩,Z3257⟩,⟨⟨(R u65 Z872 65),(R (R Z4887 u8 8) u72 72),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1629,Z6339,Z1629,Z1629⟩,⟨Z2680,Z7108,Z2680,Z2680⟩,Z3388⟩⟩,⟨⟨⟨Z176,Z3822,Z176,Z176⟩,⟨Z1173,(R Z5353 u36 36),Z1173,Z1173⟩,⟨(R u101 (R u99 Z1996 99) 101),Z6691,(R u101 (R u99 Z1996 99) 101),(R u101 (R u99 Z1996 99) 101)⟩,⟨Z2898,Z7440,Z2898,Z2898⟩⟩,⟨⟨(R u91 Z557 91),Z4322,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1382 91),(R Z5807 u56 56),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u110 Z2366 110),(R Z6859 u104 104),(R u110 Z2366 110),(R u110 Z2366 110)⟩,⟨(R u57 Z3106 57),Z7680,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z755,(R (R Z4801 u8 8) u72 72),Z755,Z755⟩,⟨Z1534,(R (R Z6117 u21 21) u85 85),Z1534,Z1534⟩,⟨Z2547,(R Z6993 u104 104),Z2547,Z2547⟩,Z3283⟩,⟨⟨(R u27 Z938 27),Z5026,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1653,(R (R (R Z6418 u21 21) u85 85) u104 104),Z1653,Z1653⟩,⟨Z2700,(R Z7151 u104 104),Z2700,Z2700⟩,Z3538⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z3874,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1203,Z5443,Z1203,Z1203⟩,⟨Z2117,Z6730,Z2117,Z2117⟩,⟨(R u121 Z2933 121),Z7483,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z643,Z4550,Z643,Z643⟩,⟨(R u27 Z1401 27),Z5954,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2388,Z6889,Z2388,Z2388⟩,⟨Z3167,Z7762,Z3167,Z3167⟩⟩,⟨⟨Z776,(R (R Z4836 u8 8) u72 72),Z776,Z776⟩,⟨Z1552,Z6166,Z1552,Z1552⟩,⟨(R u82 Z2582 82),Z7033,(R u82 Z2582 82),(R u82 Z2582 82)⟩,Z3305⟩,⟨⟨Z999,Z5095,Z999,Z999⟩,⟨(R Z1759 u97 97),(R (R Z6442 u21 21) u85 85),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2771,Z7305,Z2771,Z2771⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3689,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1035,Z5159,Z1035,Z1035⟩,⟨(R u37 Z1880 37),Z6527,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2824,(R Z7354 u104 104),Z2824,Z2824⟩⟩,⟨⟨Z352,(R (R Z4006 u8 8) u72 72),Z352,Z352⟩,⟨(R Z1252 u72 72),Z5606,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u44 Z2233 44),(R Z6785 u104 104),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2975 121),(R (R Z7594 u21 21) u85 85),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u74 Z703 74),(R (R Z4761 u8 8) u72 72),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R Z1494 u85 85),Z6030,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2433,Z6934,Z2433,Z2433⟩,⟨Z3213,Z7852,Z3213,Z3213⟩⟩,⟨⟨Z813,(R (R (R (R Z4864 u8 8) u36 36) u56 56) u72 72),Z813,Z813⟩,⟨(R u91 Z1598 91),Z6301,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2649,Z7080,Z2649,Z2649⟩,Z3352⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3784,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u82 Z1140 82),(R Z5187 u56 56),(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R u101 Z1938 101),(R Z6618 u104 104),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2854,(R (R Z7419 u21 21) u85 85),Z2854,Z2854⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z4142,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u82 (R u74 Z1347 74) 82),(R Z5773 u36 36),(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,⟨(R u110 (R u101 Z2310 101) 110),(R Z6821 u104 104),(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,⟨(R u44 Z3066 44),(R (R Z7632 u21 21) u85 85),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z725,(R (R Z4784 u8 8) u72 72),Z725,Z725⟩,⟨Z1514,Z6082,Z1514,Z1514⟩,⟨(R u110 Z2477 110),(R (R Z6969 u21 21) u85 85),(R u110 Z2477 110),(R u110 Z2477 110)⟩,Z3262⟩,⟨⟨(R u82 Z914 82),(R (R Z4893 u8 8) u72 72),(R u82 Z914 82),(R u82 Z914 82)⟩,⟨Z1641,Z6346,Z1641,Z1641⟩,⟨Z2686,Z7116,Z2686,Z2686⟩,Z3452⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),Z3830,(R (R Z190 u66 66) u72 72),(R (R Z190 u66 66) u72 72)⟩,⟨Z1182,(R Z5377 u36 36),Z1182,Z1182⟩,⟨(R u101 Z2000 101),Z6713,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R Z2908 u104 104),Z7448,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u44 Z583 44),Z4366,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1387 91),(R Z5847 u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u110 Z2371 110),Z6875,(R u110 Z2371 110),(R u110 Z2371 110)⟩,⟨(R u121 Z3132 121),Z7694,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z760,(R (R Z4806 u8 8) u72 72),Z760,Z760⟩,⟨Z1539,Z6124,Z1539,Z1539⟩,⟨(R Z2563 u18 18),Z6999,(R Z2563 u18 18),(R Z2563 u18 18)⟩,Z3291⟩,⟨⟨(R u91 Z964 91),Z5065,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1657,(R (R Z6430 u21 21) u85 85),Z1657,Z1657⟩,⟨(R u37 Z2712 37),Z7166,(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3546⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u72 72),Z3881,(R (R Z295 u66 66) u72 72),(R (R Z295 u66 66) u72 72)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z5468 u36 36),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u110 (R u74 Z2150 74) 110),Z6736,(R u110 (R u74 Z2150 74) 110),(R u110 (R u74 Z2150 74) 110)⟩,⟨(R u121 Z2940 121),(R (R (R Z7570 u21 21) u85 85) u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z656,Z4670,Z656,Z656⟩,⟨(R u91 Z1422 91),Z5960,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2403,Z6897,Z2403,Z2403⟩,⟨(R Z3181 u46 46),Z7768,(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩,⟨⟨Z781,(R (R Z4843 u8 8) u72 72),Z781,Z781⟩,⟨(R u27 Z1559 27),(R (R Z6242 u21 21) u85 85),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u82 Z2586 82),(R (R Z7055 u21 21) u85 85),(R u82 Z2586 82),(R u82 Z2586 82)⟩,Z3309⟩,⟨⟨(R Z1011 u18 18),Z5100,(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R (R Z1763 u66 66) u97 97),(R (R Z6448 u21 21) u85 85),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R (R Z7324 u21 21) u85 85) u104 104),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3619,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1021,Z5129,Z1021,Z1021⟩,⟨(R u99 (R Z1812 u97 97) 99),Z6473,(R u99 (R Z1812 u97 97) 99),(R u99 (R Z1812 u97 97) 99)⟩,⟨Z2791,(R (R Z7331 u21 21) u85 85),Z2791,Z2791⟩⟩,⟨⟨(R Z321 u8 8),Z3890,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1231,(R Z5490 u56 56),Z1231,Z1231⟩,⟨Z2170,Z6746,Z2170,Z2170⟩,⟨(R u121 Z2945 121),(R (R Z7577 u21 21) u85 85),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z670,Z4726,Z670,Z670⟩,⟨(R u91 Z1427 91),(R (R Z5980 u21 21) u85 85),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2414,(R (R Z6919 u21 21) u85 85),Z2414,Z2414⟩,⟨(R u110 Z3194 110),(R Z7812 u104 104),(R u110 Z3194 110),(R u110 Z3194 110)⟩⟩,⟨⟨Z793,(R (R (R Z4849 u8 8) u36 36) u72 72),Z793,Z793⟩,⟨(R u27 Z1571 27),Z6249,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2616,Z7065,Z2616,Z2616⟩,Z3314⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3696,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1111,Z5171,Z1111,Z1111⟩,⟨(R u101 Z1892 101),Z6552,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2834,(R Z7373 u104 104),Z2834,Z2834⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4019 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z5668 u36 36) u56 56),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6792,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 Z2980 121),(R (R (R Z7609 u21 21) u85 85) u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u74 Z708 74),(R (R Z4767 u8 8) u72 72),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1500,(R (R Z6050 u21 21) u85 85),Z1500,Z1500⟩,⟨(R u44 Z2442 44),Z6942,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3236⟩,⟨⟨(R Z825 u72 72),(R (R Z4876 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1620,(R Z6318 u104 104),Z1620,Z1620⟩,⟨(R (R Z2670 u36 36) u56 56),(R (R (R Z7099 u21 21) u85 85) u104 104),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,Z3375⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3811,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1156,Z5221,Z1156,Z1156⟩,⟨(R u37 Z1960 37),(R Z6626 u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2886,(R Z7426 u104 104),Z2886,Z2886⟩⟩,⟨⟨(R u91 Z541 91),Z4178,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1367 27),(R Z5780 u36 36),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u101 Z2320 101),Z6836,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3093,Z7649,Z3093,Z3093⟩⟩,⟨⟨Z733,(R (R Z4792 u8 8) u72 72),Z733,Z733⟩,⟨Z1522,Z6092,Z1522,Z1522⟩,⟨(R u121 Z2516 121),Z6978,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3268⟩,⟨⟨(R u82 Z924 82),(R (R Z4901 u8 8) u72 72),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1646,(R (R Z6406 u21 21) u85 85),Z1646,Z1646⟩,⟨Z2692,(R Z7129 u104 104),Z2692,Z2692⟩,Z3472⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3841,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1195 u85 85),(R Z5404 u56 56),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),Z6720,(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨(R u57 Z2918 57),(R Z7464 u104 104),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u74 Z603 74),(R Z4474 u36 36),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u91 Z1392 91),(R Z5863 u56 56),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u110 Z2377 110),Z6880,(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨(R u121 Z3143 121),(R Z7744 u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z768,(R (R (R Z4816 u8 8) u36 36) u72 72),Z768,Z768⟩,⟨Z1544,Z6131,Z1544,Z1544⟩,⟨Z2573,(R Z7015 u104 104),Z2573,Z2573⟩,Z3297⟩,⟨⟨(R u91 Z977 91),Z5082,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1712,(R (R Z6435 u21 21) u85 85),Z1712,Z1712⟩,⟨(R u101 Z2738 101),Z7172,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3635,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u82 Z1028 82),Z5135,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R u99 (R Z1817 u97 97) 99),Z6493,(R u99 (R Z1817 u97 97) 99),(R u99 (R Z1817 u97 97) 99)⟩,⟨Z2800,Z7339,Z2800,Z2800⟩⟩,⟨⟨Z326,(R (R Z3982 u8 8) u72 72),Z326,Z326⟩,⟨Z1238,(R Z5548 u36 36),Z1238,Z1238⟩,⟨(R u99 Z2214 99),Z6769,(R u99 Z2214 99),(R u99 Z2214 99)⟩,⟨(R u57 Z2951 57),(R (R Z7584 u21 21) u85 85),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z679,(R (R (R Z4747 u8 8) u56 56) u72 72),Z679,Z679⟩,⟨Z1446,(R Z5998 u104 104),Z1446,Z1446⟩,⟨Z2420,(R Z6924 u104 104),Z2420,Z2420⟩,⟨Z3199,(R Z7817 u104 104),Z3199,Z3199⟩⟩,⟨⟨(R Z801 u8 8),(R (R Z4857 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1585 91),Z6273,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u99 Z2626 99),Z7070,(R u99 Z2626 99),(R u99 Z2626 99)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3750,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u82 Z1133 82),Z5177,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R u101 Z1897 101),Z6560,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2840,Z7395,Z2840,Z2840⟩⟩,⟨⟨(R u74 Z491 74),(R (R (R Z4034 u8 8) u56 56) u72 72),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5737,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z2290 37),(R (R (R Z6810 u21 21) u85 85) u104 104),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7624 u21 21) u85 85),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u110 Z712 110),(R (R Z4773 u8 8) u72 72),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨Z1505,Z6058,Z1505,Z1505⟩,⟨(R u44 Z2452 44),(R (R Z6959 u21 21) u85 85),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3246⟩,⟨⟨(R Z829 u72 72),(R (R Z4883 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1625,Z6333,Z1625,Z1625⟩,⟨Z2676,(R (R Z7105 u21 21) u85 85),Z2676,Z2676⟩,Z3382⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3817,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1168,Z5297,Z1168,Z1168⟩,⟨(R u37 Z1973 37),Z6684,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2892,Z7432,Z2892,Z2892⟩⟩,⟨⟨(R u91 Z550 91),Z4242,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1379 91),Z5789,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u110 Z2361 110),Z6846,(R u110 Z2361 110),(R u110 Z2361 110)⟩,⟨(R Z3101 u108 108),(R Z7664 u104 104),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z752,(R (R Z4797 u8 8) u72 72),Z752,Z752⟩,⟨Z1530,Z6106,Z1530,Z1530⟩,⟨(R u121 Z2529 121),Z6987,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3276⟩,⟨⟨(R u82 (R Z933 u66 66) 82),(R Z5014 u36 36),(R u82 (R Z933 u66 66) 82),(R u82 (R Z933 u66 66) 82)⟩,⟨Z1650,(R (R Z6411 u21 21) u85 85),Z1650,Z1650⟩,⟨Z2697,Z7136,Z2697,Z2697⟩,Z3512⟩⟩,⟨⟨⟨Z247,Z3866,Z247,Z247⟩,⟨(R Z1200 u85 85),Z5431,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u121 Z2102 121),Z6727,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2930 121),Z7479,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z621,(R Z4538 u56 56),Z621,Z621⟩,⟨(R u27 Z1396 27),Z5890,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u110 Z2381 110),Z6885,(R u110 Z2381 110),(R u110 Z2381 110)⟩,⟨Z3155,Z7759,Z3155,Z3155⟩⟩,⟨⟨Z773,(R (R Z4827 u8 8) u72 72),Z773,Z773⟩,⟨Z1549,Z6158,Z1549,Z1549⟩,⟨Z2579,Z7030,Z2579,Z2579⟩,Z3302⟩,⟨⟨Z985,Z5090,Z985,Z985⟩,⟨(R Z1737 u38 38),(R (R Z6439 u21 21) u85 85),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2758,(R Z7299 u104 104),Z2758,Z2758⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3663,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1032,(R (R Z5153 u36 36) u56 56),Z1032,Z1032⟩,⟨Z1860,Z6522,Z1860,Z1860⟩,⟨Z2804,Z7349,Z2804,Z2804⟩⟩,⟨⟨(R Z348 u72 72),(R (R Z3994 u8 8) u72 72),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1249,(R Z5594 u56 56),Z1249,Z1249⟩,⟨(R u44 Z2227 44),(R (R Z6780 u21 21) u85 85),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u57 Z2955 57),(R (R (R Z7589 u21 21) u85 85) u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z700,(R (R (R Z4758 u8 8) u36 36) u72 72),Z700,Z700⟩,⟨Z1476,Z6018,Z1476,Z1476⟩,⟨Z2430,Z6930,Z2430,Z2430⟩,⟨(R u110 Z3204 110),Z7847,(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩,⟨⟨Z806,(R (R (R Z4861 u8 8) u36 36) u72 72),Z806,Z806⟩,⟨(R u91 Z1592 91),(R (R Z6298 u21 21) u85 85),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u99 Z2639 99),Z7077,(R u99 Z2639 99),(R u99 Z2639 99)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3767,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1137,Z5181,Z1137,Z1137⟩,⟨(R u101 (R Z1904 u97 97) 101),(R Z6612 u104 104),(R u101 (R Z1904 u97 97) 101),(R u101 (R Z1904 u97 97) 101)⟩,⟨Z2850,(R (R Z7413 u21 21) u85 85),Z2850,Z2850⟩⟩,⟨⟨(R u74 Z501 74),(R (R Z4046 u8 8) u72 72),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R (R Z1331 u10 10) u18 18),(R Z5758 u36 36),(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,⟨(R Z2299 u46 46),(R (R Z6816 u21 21) u85 85),(R Z2299 u46 46),(R Z2299 u46 46)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7628 u21 21) u85 85),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u110 (R u74 Z716 74) 110),(R (R Z4781 u8 8) u72 72),(R u110 (R u74 Z716 74) 110),(R u110 (R u74 Z716 74) 110)⟩,⟨Z1510,Z6063,Z1510,Z1510⟩,⟨(R u110 Z2464 110),(R (R Z6966 u21 21) u85 85),(R u110 Z2464 110),(R u110 Z2464 110)⟩,Z3258⟩,⟨⟨(R u82 Z910 82),(R (R Z4888 u8 8) u72 72),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1634,Z6342,Z1634,Z1634⟩,⟨Z2681,Z7113,Z2681,Z2681⟩,Z3390⟩⟩,⟨⟨⟨Z187,Z3823,Z187,Z187⟩,⟨(R Z1174 u21 21),(R Z5369 u56 56),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u101 (R u99 Z1997 99) 101),Z6695,(R u101 (R u99 Z1997 99) 101),(R u101 (R u99 Z1997 99) 101)⟩,⟨Z2900,Z7441,Z2900,Z2900⟩⟩,⟨⟨(R u91 Z558 91),(R Z4330 u36 36),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1383 91),Z5820,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u110 Z2367 110),(R Z6860 u104 104),(R u110 Z2367 110),(R u110 Z2367 110)⟩,⟨(R u57 Z3112 57),Z7683,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z757,(R (R Z4802 u8 8) u72 72),Z757,Z757⟩,⟨Z1535,(R (R Z6118 u21 21) u85 85),Z1535,Z1535⟩,⟨Z2552,Z6996,Z2552,Z2552⟩,(R Z3285 u56 56)⟩,⟨⟨(R u27 Z941 27),Z5029,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1654,(R (R (R Z6419 u21 21) u85 85) u104 104),Z1654,Z1654⟩,⟨(R u37 Z2703 37),Z7163,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3539⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z3875,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1206,Z5452,Z1206,Z1206⟩,⟨(R u44 Z2119 44),Z6732,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R u121 Z2934 121),Z7488,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z644,(R (R Z4574 u36 36) u56 56),Z644,Z644⟩,⟨(R u27 Z1402 27),Z5955,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2389,Z6890,Z2389,Z2389⟩,⟨Z3173,Z7764,Z3173,Z3173⟩⟩,⟨⟨Z777,(R (R Z4838 u8 8) u72 72),Z777,Z777⟩,⟨Z1553,Z6168,Z1553,Z1553⟩,⟨(R u82 Z2583 82),Z7034,(R u82 Z2583 82),(R u82 Z2583 82)⟩,Z3306⟩,⟨⟨Z1006,Z5096,Z1006,Z1006⟩,⟨(R (R Z1760 u66 66) u97 97),(R (R Z6443 u21 21) u85 85),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z7320 u21 21) u85 85),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3690,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1040,Z5162,Z1040,Z1040⟩,⟨(R u37 Z1885 37),Z6528,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2827 u56 56),Z7357,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z406,(R (R (R Z4010 u8 8) u36 36) u72 72),Z406,Z406⟩,⟨(R Z1253 u72 72),(R Z5648 u56 56),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u44 Z2235 44),Z6788,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2976 121),(R (R Z7595 u21 21) u85 85),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u110 (R u74 Z704 74) 110),(R (R Z4762 u8 8) u72 72),(R u110 (R u74 Z704 74) 110),(R u110 (R u74 Z704 74) 110)⟩,⟨(R Z1495 u85 85),Z6031,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2434,Z6935,Z2434,Z2434⟩,Z3219⟩,⟨⟨Z815,(R (R (R Z4865 u8 8) u36 36) u72 72),Z815,Z815⟩,⟨Z1606,Z6303,Z1606,Z1606⟩,⟨Z2651,Z7081,Z2651,Z2651⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3786,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1141,(R Z5188 u56 56),Z1141,Z1141⟩,⟨(R u110 (R u101 Z1939 101) 110),(R Z6620 u104 104),(R u110 (R u101 Z1939 101) 110),(R u110 (R u101 Z1939 101) 110)⟩,⟨Z2855,(R (R Z7420 u21 21) u85 85),Z2855,Z2855⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),(R Z4150 u36 36),(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u82 Z1348 82),(R Z5774 u36 36),(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R u110 (R u101 Z2311 101) 110),Z6826,(R u110 (R u101 Z2311 101) 110),(R u110 (R u101 Z2311 101) 110)⟩,⟨(R u44 Z3069 44),Z7633,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z726,(R (R Z4786 u8 8) u72 72),Z726,Z726⟩,⟨Z1515,Z6084,Z1515,Z1515⟩,⟨(R (R Z2486 u104 104) u108 108),(R (R Z6970 u21 21) u85 85),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3263⟩,⟨⟨(R u82 Z916 82),(R (R (R Z4894 u8 8) u56 56) u72 72),(R u82 Z916 82),(R u82 Z916 82)⟩,⟨Z1642,Z6348,Z1642,Z1642⟩,⟨Z2687,Z7118,Z2687,Z2687⟩,Z3460⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3833,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1183,(R (R Z5378 u36 36) u56 56),Z1183,Z1183⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z6715,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R Z2909 u104 104),Z7450,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u74 Z592 74),(R Z4406 u56 56),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u91 Z1388 91),(R Z5848 u56 56),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u110 Z2372 110),Z6876,(R u110 Z2372 110),(R u110 Z2372 110)⟩,⟨(R u121 Z3136 121),Z7695,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z761,(R (R Z4807 u8 8) u72 72),Z761,Z761⟩,⟨Z1540,Z6126,Z1540,Z1540⟩,⟨(R Z2565 u18 18),(R Z7011 u104 104),(R Z2565 u18 18),(R Z2565 u18 18)⟩,Z3292⟩,⟨⟨(R u91 Z967 91),Z5066,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1658,(R (R Z6431 u21 21) u85 85),Z1658,Z1658⟩,⟨(R u37 Z2714 37),Z7167,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3547⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),Z3882,(R (R Z296 u66 66) u72 72),(R (R Z296 u66 66) u72 72)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z5469 u36 36) u56 56),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u74 Z2152 74),Z6737,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u121 Z2941 121),(R (R Z7573 u21 21) u85 85),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z665,(R Z4710 u56 56),Z665,Z665⟩,⟨(R u91 Z1423 91),Z5966,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2404,Z6898,Z2404,Z2404⟩,⟨(R Z3182 u46 46),(R Z7808 u104 104),(R Z3182 u46 46),(R Z3182 u46 46)⟩⟩,⟨⟨Z783,(R (R (R Z4845 u8 8) u56 56) u72 72),Z783,Z783⟩,⟨(R u27 Z1560 27),(R (R Z6244 u21 21) u85 85),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u82 Z2587 82),Z7056,(R u82 Z2587 82),(R u82 Z2587 82)⟩,Z3310⟩,⟨⟨(R Z1013 u18 18),Z5101,(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨(R u99 Z1797 99),Z6449,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2781,(R (R Z7327 u21 21) u85 85),Z2781,Z2781⟩,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3620,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1022,Z5131,Z1022,Z1022⟩,⟨(R u99 (R Z1813 u97 97) 99),Z6476,(R u99 (R Z1813 u97 97) 99),(R u99 (R Z1813 u97 97) 99)⟩,⟨Z2792,Z7332,Z2792,Z2792⟩⟩,⟨⟨(R Z322 u8 8),Z3891,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1232,Z5493,Z1232,Z1232⟩,⟨(R u44 Z2177 44),Z6747,(R u44 Z2177 44),(R u44 Z2177 44)⟩,⟨Z2946,(R (R Z7578 u21 21) u85 85),Z2946,Z2946⟩⟩,⟨⟨Z671,Z4730,Z671,Z671⟩,⟨(R u91 Z1428 91),Z5986,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2415,Z6920,Z2415,Z2415⟩,⟨Z3195,(R Z7813 u104 104),Z3195,Z3195⟩⟩,⟨⟨Z796,(R (R Z4852 u8 8) u72 72),Z796,Z796⟩,⟨(R u27 Z1572 27),Z6254,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2618 u35 35),Z7066,(R Z2618 u35 35),(R Z2618 u35 35)⟩,Z3315⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3726,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1115,(R Z5174 u56 56),Z1115,Z1115⟩,⟨(R u101 Z1893 101),Z6554,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2836,(R Z7374 u104 104),Z2836,Z2836⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4022 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5703 u56 56),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 (R Z2248 u36 36) 44),(R (R Z6806 u21 21) u85 85),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u121 Z2981 121),(R (R (R Z7610 u21 21) u85 85) u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u74 Z709 74),(R (R Z4768 u8 8) u72 72),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1501,(R (R Z6051 u21 21) u85 85),Z1501,Z1501⟩,⟨Z2443,Z6943,Z2443,Z2443⟩,Z3239⟩,⟨⟨Z826,(R (R (R Z4879 u8 8) u56 56) u72 72),Z826,Z826⟩,⟨Z1621,(R Z6319 u104 104),Z1621,Z1621⟩,⟨(R (R Z2672 u36 36) u56 56),(R (R Z7102 u21 21) u85 85),(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,Z3376⟩⟩,⟨⟨⟨Z141,Z3813,Z141,Z141⟩,⟨Z1157,(R (R Z5273 u36 36) u56 56),Z1157,Z1157⟩,⟨(R u37 Z1961 37),(R Z6627 u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2887,Z7429,Z2887,Z2887⟩⟩,⟨⟨(R u91 Z544 91),Z4182,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1369 27),(R (R Z5783 u36 36) u56 56),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u101 Z2322 101),Z6837,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3096,Z7650,Z3096,Z3096⟩⟩,⟨⟨Z739,(R (R Z4794 u8 8) u72 72),Z739,Z739⟩,⟨Z1525,Z6094,Z1525,Z1525⟩,⟨(R u121 Z2519 121),Z6979,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3270⟩,⟨⟨(R u82 Z927 82),(R (R Z4902 u8 8) u72 72),(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1647,(R (R Z6408 u21 21) u85 85),Z1647,Z1647⟩,⟨Z2693,Z7132,Z2693,Z2693⟩,Z3475⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3854,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1196 u85 85),(R Z5408 u56 56),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z6721,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u57 Z2920 57),(R Z7465 u104 104),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u74 Z605 74),Z4506,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u91 Z1393 91),(R Z5869 u56 56),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u110 Z2378 110),Z6881,(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨(R u121 Z3144 121),(R Z7745 u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z770,(R (R Z4819 u8 8) u72 72),Z770,Z770⟩,⟨Z1545,Z6132,Z1545,Z1545⟩,⟨(R u82 Z2574 82),Z7027,(R u82 Z2574 82),(R u82 Z2574 82)⟩,Z3298⟩,⟨⟨(R u91 Z979 91),Z5083,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z6436 u21 21) u85 85),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u101 Z2740 101),(R (R Z7294 u21 21) u85 85),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3639,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u82 Z1029 82),(R Z5144 u56 56),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u99 Z1847 99),Z6495,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2801,Z7340,Z2801,Z2801⟩⟩,⟨⟨Z343,(R (R Z3983 u8 8) u72 72),Z343,Z343⟩,⟨Z1242,(R Z5568 u56 56),Z1242,Z1242⟩,⟨(R Z2219 u108 108),(R Z6771 u104 104),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2952 57),(R (R Z7585 u21 21) u85 85),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z685,(R (R Z4748 u8 8) u72 72),Z685,Z685⟩,⟨Z1457,(R Z5999 u104 104),Z1457,Z1457⟩,⟨Z2421,Z6927,Z2421,Z2421⟩,⟨(R u110 Z3200 110),Z7843,(R u110 Z3200 110),(R u110 Z3200 110)⟩⟩,⟨⟨(R Z802 u8 8),(R (R Z4858 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u91 Z1586 91),Z6280,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2627,Z7071,Z2627,Z2627⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3754,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u82 Z1134 82),Z5178,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R u101 Z1901 101),Z6562,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2841,Z7396,Z2841,Z2841⟩⟩,⟨⟨(R u74 Z495 74),(R (R (R Z4035 u8 8) u56 56) u72 72),(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5747 u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z2291 37),(R (R Z6813 u21 21) u85 85),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7625 u21 21) u85 85),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u110 Z713 110),(R (R Z4776 u8 8) u72 72),(R u110 Z713 110),(R u110 Z713 110)⟩,⟨Z1507,Z6060,Z1507,Z1507⟩,⟨(R u44 Z2453 44),(R (R Z6960 u21 21) u85 85),(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3247⟩,⟨⟨(R u82 (R u65 Z859 65) 82),(R (R (R Z4885 u8 8) u56 56) u72 72),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1626,Z6335,Z1626,Z1626⟩,⟨Z2677,(R (R Z7106 u21 21) u85 85),Z2677,Z2677⟩,Z3384⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3818,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R Z1169 u21 21),(R Z5317 u36 36),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u37 Z1974 37),Z6688,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2894,Z7434,Z2894,Z2894⟩⟩,⟨⟨(R u91 Z554 91),Z4246,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1380 91),Z5793,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u110 Z2362 110),Z6847,(R u110 Z2362 110),(R u110 Z2362 110)⟩,⟨(R Z3102 u108 108),(R Z7665 u104 104),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z753,(R (R Z4799 u8 8) u72 72),Z753,Z753⟩,⟨Z1531,Z6110,Z1531,Z1531⟩,⟨(R Z2537 u97 97),Z6988,(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3277⟩,⟨⟨(R u82 (R Z934 u66 66) 82),Z5021,(R u82 (R Z934 u66 66) 82),(R u82 (R Z934 u66 66) 82)⟩,⟨Z1651,(R (R Z6412 u21 21) u85 85),Z1651,Z1651⟩,⟨Z2698,(R Z7148 u104 104),Z2698,Z2698⟩,Z3530⟩⟩,⟨⟨⟨Z264,Z3868,Z264,Z264⟩,⟨Z1201,Z5432,Z1201,Z1201⟩,⟨(R u121 Z2106 121),Z6728,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2931 121),Z7480,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z639,Z4542,Z639,Z639⟩,⟨(R u27 Z1399 27),(R (R Z5902 u21 21) u85 85),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2382,Z6886,Z2382,Z2382⟩,⟨Z3158,Z7760,Z3158,Z3158⟩⟩,⟨⟨Z774,(R (R (R Z4828 u8 8) u36 36) u72 72),Z774,Z774⟩,⟨Z1550,Z6160,Z1550,Z1550⟩,⟨(R u82 Z2580 82),Z7031,(R u82 Z2580 82),(R u82 Z2580 82)⟩,Z3303⟩,⟨⟨Z989,(R Z5092 u36 36),Z989,Z989⟩,⟨Z1750,(R (R Z6440 u21 21) u85 85),Z1750,Z1750⟩,⟨Z2760,Z7303,Z2760,Z2760⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3668,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1033,(R Z5154 u36 36),Z1033,Z1033⟩,⟨(R (R Z1870 u104 104) u108 108),Z6524,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2805,Z7350,Z2805,Z2805⟩⟩,⟨⟨(R Z349 u72 72),(R (R Z3998 u8 8) u72 72),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R Z1250 u72 72),Z5596,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u44 Z2229 44),Z6781,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2973 121),(R (R Z7592 u21 21) u85 85),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u110 Z701 110),(R (R Z4759 u8 8) u72 72),(R u110 Z701 110),(R u110 Z701 110)⟩,⟨Z1477,Z6020,Z1477,Z1477⟩,⟨Z2431,Z6931,Z2431,Z2431⟩,⟨Z3206,Z7848,Z3206,Z3206⟩⟩,⟨⟨Z809,(R (R (R Z4862 u8 8) u36 36) u72 72),Z809,Z809⟩,⟨(R u91 Z1596 91),(R (R Z6299 u21 21) u85 85),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2642,Z7078,Z2642,Z2642⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3776,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u82 Z1138 82),(R Z5183 u56 56),(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R u110 (R u101 Z1936 101) 110),(R Z6614 u104 104),(R u110 (R u101 Z1936 101) 110),(R u110 (R u101 Z1936 101) 110)⟩,⟨Z2852,(R (R (R Z7415 u21 21) u85 85) u104 104),Z2852,Z2852⟩⟩,⟨⟨(R u74 Z504 74),Z4126,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u82 Z1344 82),(R (R Z5770 u36 36) u56 56),(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R u110 (R u101 Z2304 101) 110),(R (R Z6817 u21 21) u85 85),(R u110 (R u101 Z2304 101) 110),(R u110 (R u101 Z2304 101) 110)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7630 u21 21) u85 85),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u110 Z717 110),(R (R Z4782 u8 8) u72 72),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1511,(R Z6070 u104 104),Z1511,Z1511⟩,⟨(R u110 Z2465 110),(R (R Z6967 u21 21) u85 85),(R u110 Z2465 110),(R u110 Z2465 110)⟩,Z3259⟩,⟨⟨(R u82 Z911 82),(R (R (R Z4890 u8 8) u56 56) u72 72),(R u82 Z911 82),(R u82 Z911 82)⟩,⟨Z1635,Z6344,Z1635,Z1635⟩,⟨Z2684,Z7114,Z2684,Z2684⟩,Z3441⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u72 72),Z3824,(R (R Z188 u66 66) u72 72),(R (R Z188 u66 66) u72 72)⟩,⟨Z1180,(R Z5375 u36 36),Z1180,Z1180⟩,⟨(R u101 Z1998 101),Z6697,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2903,Z7442,Z2903,Z2903⟩⟩,⟨⟨Z560,(R Z4354 u56 56),Z560,Z560⟩,⟨(R u91 Z1384 91),(R Z5839 u56 56),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u110 Z2368 110),(R Z6862 u104 104),(R u110 Z2368 110),(R u110 Z2368 110)⟩,⟨(R u57 Z3117 57),Z7685,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z758,(R (R (R Z4803 u8 8) u36 36) u72 72),Z758,Z758⟩,⟨Z1536,(R (R Z6120 u21 21) u85 85),Z1536,Z1536⟩,⟨Z2553,Z6997,Z2553,Z2553⟩,(R Z3288 u56 56)⟩,⟨⟨(R u27 Z944 27),Z5033,(R u27 Z944 27),(R u27 Z944 27)⟩,⟨Z1655,(R (R (R Z6420 u21 21) u85 85) u104 104),Z1655,Z1655⟩,⟨(R u37 Z2706 37),Z7164,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3540⟩⟩,⟨⟨⟨(R Z272 u38 38),Z3879,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1212,(R Z5460 u56 56),Z1212,Z1212⟩,⟨(R u44 Z2131 44),Z6733,(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨(R u121 Z2935 121),(R (R Z7567 u21 21) u85 85),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z645,(R Z4578 u36 36),Z645,Z645⟩,⟨(R u27 Z1403 27),Z5956,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2392,(R Z6893 u104 104),Z2392,Z2392⟩,⟨(R Z3179 u46 46),Z7765,(R Z3179 u46 46),(R Z3179 u46 46)⟩⟩,⟨⟨Z778,(R (R (R Z4839 u8 8) u36 36) u72 72),Z778,Z778⟩,⟨(R u27 Z1554 27),Z6233,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2584,Z7035,Z2584,Z2584⟩,Z3307⟩,⟨⟨Z1007,(R Z5098 u56 56),Z1007,Z1007⟩,⟨(R (R Z1761 u66 66) u97 97),(R (R Z6444 u21 21) u85 85),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R Z7321 u21 21) u85 85),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3691,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1095,Z5163,Z1095,Z1095⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z6537 u104 104),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R Z2829 u56 56),Z7358,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z4014 u8 8) u72 72),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1254,(R Z5659 u56 56),Z1254,Z1254⟩,⟨(R u44 Z2236 44),Z6789,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2977 121),(R (R Z7596 u21 21) u85 85),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z705,(R (R (R Z4764 u8 8) u56 56) u72 72),Z705,Z705⟩,⟨Z1496,Z6032,Z1496,Z1496⟩,⟨Z2435,Z6936,Z2435,Z2435⟩,Z3221⟩,⟨⟨Z819,(R (R (R Z4866 u8 8) u36 36) u72 72),Z819,Z819⟩,⟨Z1609,Z6305,Z1609,Z1609⟩,⟨Z2656,(R (R Z7095 u21 21) u85 85),Z2656,Z2656⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3789,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1145 u85 85),Z5190,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u110 (R u101 Z1940 101) 110),(R Z6622 u104 104),(R u110 (R u101 Z1940 101) 110),(R u110 (R u101 Z1940 101) 110)⟩,⟨Z2856,(R (R Z7421 u21 21) u85 85),Z2856,Z2856⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z4154,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u74 Z1349 74),(R (R Z5775 u36 36) u56 56),(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u101 Z2313 101),Z6829,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u44 Z3072 44),Z7638,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z727,(R (R Z4787 u8 8) u72 72),Z727,Z727⟩,⟨Z1518,Z6085,Z1518,Z1518⟩,⟨(R u57 Z2490 57),Z6972,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3264⟩,⟨⟨(R u82 Z918 82),(R (R (R Z4898 u8 8) u56 56) u72 72),(R u82 Z918 82),(R u82 Z918 82)⟩,⟨Z1643,(R (R Z6401 u21 21) u85 85),Z1643,Z1643⟩,⟨Z2688,Z7124,Z2688,Z2688⟩,Z3469⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u72 72),Z3835,(R (R Z193 u66 66) u72 72),(R (R Z193 u66 66) u72 72)⟩,⟨Z1184,(R Z5379 u36 36),Z1184,Z1184⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6716,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R Z2910 u104 104),Z7451,(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R u74 Z593 74),Z4422,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u91 Z1389 91),(R Z5849 u56 56),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u110 Z2373 110),Z6877,(R u110 Z2373 110),(R u110 Z2373 110)⟩,⟨(R u121 Z3137 121),Z7724,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z763,(R (R (R Z4809 u8 8) u56 56) u72 72),Z763,Z763⟩,⟨Z1541,Z6128,Z1541,Z1541⟩,⟨Z2568,(R Z7012 u104 104),Z2568,Z2568⟩,Z3293⟩,⟨⟨(R u91 Z970 91),Z5072,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6432 u21 21) u85 85),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u101 Z2729 101),Z7168,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3550⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3884,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z5470 u36 36),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u110 Z2160 110),(R Z6740 u104 104),(R u110 Z2160 110),(R u110 Z2160 110)⟩,⟨(R u121 Z2942 121),(R (R Z7574 u21 21) u85 85),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z666,(R Z4711 u56 56),Z666,Z666⟩,⟨(R u91 Z1424 91),Z5972,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2406,Z6899,Z2406,Z2406⟩,⟨(R Z3184 u46 46),(R Z7809 u104 104),(R Z3184 u46 46),(R Z3184 u46 46)⟩⟩,⟨⟨Z784,(R (R Z4846 u8 8) u72 72),Z784,Z784⟩,⟨(R u27 Z1564 27),Z6245,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2588,Z7057,Z2588,Z2588⟩,Z3311⟩,⟨⟨(R u82 Z1016 82),(R Z5105 u36 36),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u99 Z1799 99),Z6454,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2784,(R (R Z7328 u21 21) u85 85),Z2784,Z2784⟩,Z3613⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34350 ok34350)
