import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s18246 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 693629111150673928) (lf 57349) (lf 57349)) (node (lf 59927477755949) (lf 13288308806) (lf 59927477755949) (lf 59927477755949)) (lf 12839366271999406669852) (lf 3162411)) (node (node (lf 9961593105864873598982) (lf 96762392346636) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 1515687) (lf 1108016365720617126) (lf 3244397)) (node (node (lf 51131384569883) (lf 9530212366) (lf 51131384569883) (lf 51131384569883)) (lf 9298023808194401697948) (lf 974951) (lf 8264916047727113371672)) (node (node (lf 88255274414894044026257412) (lf 10738303008) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 745551) (lf 70926084087873) (lf 1117010368754810966))) (node (node (node (lf 1335443) (lf 792708306576998408) (lf 1335443) (lf 1335443)) (node (lf 4228243471) (lf 14898937936) (lf 4228243471) (lf 4228243471)) (lf 1144037465621446814) (lf 3440955)) (node (node (lf 10182981059645553131524) (lf 122052099571724) (lf 10182981059645553131524) (lf 10182981059645553131524)) (lf 12416622761) (lf 69826438291503) (lf 3187075)) (node (node (lf 1302559) (lf 792718202181648410) (lf 1302559) (lf 1302559)) (lf 12819325087) (lf 17114833147) (lf 7895981168451274506268)) (node (node (lf 2751782919) (lf 90167201890340) (lf 2751782919) (lf 2751782919)) (lf 1513271053890756686) (lf 3293443) (lf 135801497583628))) (node (node (node (lf 9597689991) (lf 9127690248) (lf 9597689991) (lf 9597689991)) (node (lf 1450033) (lf 130849266565212) (lf 1450033) (lf 1450033)) (lf 70925010313297) (lf 3244363)) (node (node (lf 2214797321) (lf 7305604285601620901902) (lf 2214797321) (lf 2214797321)) (lf 1126004373065261234) (lf 70926084202577) (lf 1080987063388209219)) (node (node (lf 87421577519247) (lf 122056126218266) (lf 87421577519247) (lf 87421577519247)) (lf 106115557171361) (lf 139105000128700) (lf 8855301941074556616748)) (node (node (lf 10920688686960707141640) (lf 999895880608383024) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 1761367) (lf 3211535) (lf 87966299349024))) (node (node (node (lf 110511187370117) (lf 999883785980035084) (lf 110511187370117) (lf 110511187370117)) (lf 1482931) (lf 59930162520101) (lf 3277149)) (node (node (lf 10404369013426366930962) (lf 846754801445732366) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 68723839311901) (lf 2056403) (lf 105564659515436)) (node (node (lf 864779649745649816) (lf 8781541979780278698016) (lf 864779649745649816) (lf 864779649745649816)) (lf 1876169) (lf 70927023841401) (lf 9372062976718496792620)) (node (node (lf 1342130966965370914) (lf 108864268189756) (lf 1342130966965370914) (lf 1342130966965370914)) (lf 8120868889) (lf 3326235) (lf 1466448)))) (node (node (node (node (lf 155655) (lf 74772964802568) (lf 155655) (lf 155655)) (node (lf 59927477723149) (lf 122059079008326) (lf 59927477723149) (lf 59927477723149)) (lf 1826911) (lf 3326251)) (node (node (lf 11678236815) (lf 96764271394828) (lf 11678236815) (lf 11678236815)) (lf 1564839) (lf 893035) (lf 3162479)) (node (node (lf 33537319477261) (lf 122055320911886) (lf 33537319477261) (lf 33537319477261)) (lf 4362592303) (lf 2023655) (lf 1117002668952191000)) (node (node (lf 99517413499043) (lf 792723699739787300) (lf 99517413499043) (lf 99517413499043)) (lf 876635) (lf 141304359002337) (lf 9150593983432754987092))) (node (node (node (lf 2483101701) (lf 8191246156226359771144) (lf 2483101701) (lf 2483101701)) (node (lf 131403519221927) (lf 884816) (lf 131403519221927) (lf 131403519221927)) (lf 53332690051153) (lf 3309885)) (node (node (lf 10671562903) (lf 140746078945292) (lf 10671562903) (lf 10671562903)) (lf 16711688377) (lf 140203907735783) (lf 3539325)) (node (node (lf 52229017165839) (lf 103364428267546) (lf 52229017165839) (lf 52229017165839)) (lf 17114325151) (lf 68727732019293) (lf 8855220867485170778140)) (node (node (lf 11745435815) (lf 8781650068370359042084) (lf 11745435815) (lf 11745435815)) (lf 1513271053890756686) (lf 3383707) (lf 16576643084))) (node (node (node (lf 10134610055) (lf 891790796242665484) (lf 10134610055) (lf 10134610055)) (node (lf 11216124835161333678124) (lf 1153043558988349534) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 6510223393) (lf 3178833)) (node (node (lf 2214797321) (lf 720654011073822734) (lf 2214797321) (lf 2214797321)) (lf 35738222026805) (lf 62129722499121) (lf 123155503644696)) (node (node (lf 122608365592719) (lf 90170691190816) (lf 122608365592719) (lf 122608365592719)) (lf 141300197728417) (lf 69826438225983) (lf 963880282963492908)) (node (node (lf 97318121824421) (lf 999895880608481328) (lf 97318121824421) (lf 97318121824421)) (lf 1108007568553951430) (lf 3326223) (lf 16577232932))) (node (node (node (lf 900812293645844612) (lf 846764694902669324) (lf 900812293645844612) (lf 900812293645844612)) (lf 1482805) (lf 16443547813) (lf 3211615)) (node (node (lf 102265185861787) (lf 8191246159524894654478) (lf 102265185861787) (lf 102265185861787)) (lf 95509714830349899919622172) (lf 8389566517) (lf 131952938975276)) (node (node (lf 1008911880453062808) (lf 10738073632) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 12027736550504854511682) (lf 70927023808577) (lf 8855446057362144362542)) (node (node (lf 3288702989) (lf 12617121852) (lf 3288702989) (lf 3288702989)) (lf 1549304248956256280) (lf 3522847) (lf 1466460)))) (node (node (node (node (lf 548883) (lf 1152996279987568648) (lf 548883) (lf 548883)) (node (lf 12617883812) (lf 130855172161606) (lf 12617883812) (lf 12617883812)) (lf 105785658228184424395685918) (lf 3309873)) (node (node (lf 221203) (lf 108857020432396) (lf 221203) (lf 221203)) (lf 2023575) (lf 68726792478765) (lf 3359091)) (node (node (lf 6241361933) (lf 1071934784022609934) (lf 6241361933) (lf 6241361933)) (lf 4228341791) (lf 1153058410315284664) (lf 8265105198911463276568)) (node (node (lf 99517413499013) (lf 846766897147379748) (lf 99517413499013) (lf 99517413499013)) (lf 7449747535) (lf 141303956250817) (lf 9372026976508780085344))) (node (node (node (lf 11074084997) (lf 74772965359624) (lf 11074084997) (lf 11074084997)) (node (lf 131403384938639) (lf 140746079174736) (lf 131403384938639) (lf 131403384938639)) (lf 8657838175) (lf 3547567)) (node (node (lf 14429642899) (lf 130849266434060) (lf 14429642899) (lf 14429642899)) (lf 9150449853405299277976) (lf 131957436235950) (lf 3506559)) (node (node (lf 86441664369572064459407374) (lf 891797395863027738) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 70922862567473) (lf 68727329366109) (lf 8855392004271011168284)) (node (node (lf 15503581351) (lf 103365904662576) (lf 15503581351) (lf 15503581351)) (lf 14295916691) (lf 3326217) (lf 974860))) (node (node (node (lf 13356032135) (lf 9529573388) (lf 13356032135) (lf 13356032135)) (lf 864788446912544936) (lf 17181712606) (lf 3293521)) (node (node (lf 101165808427158) (lf 738668410388643854) (lf 101165808427158) (lf 101165808427158)) (lf 33539064504365) (lf 16175186096) (lf 105563585773596)) (node (node (lf 10625756950164884652056) (lf 7305757417884556427296) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 141300197630113) (lf 141304358887615) (lf 8265096202707324796972)) (node (node (lf 97318121808009) (lf 999895881548021808) (lf 97318121808009) (lf 97318121808009)) (lf 6510272597) (lf 3277077) (lf 135802974240838))) (node (node (node (lf 147336437276676) (lf 87968178241548) (lf 147336437276676) (lf 147336437276676)) (lf 134702591025317) (lf 61029808365607) (lf 3342687)) (node (node (lf 18143888236557) (lf 9445624756539425865742) (lf 18143888236557) (lf 18143888236557)) (lf 106115557187741) (lf 16712114357) (lf 131956428636256)) (node (node (lf 811043) (lf 999887084515459104) (lf 811043) (lf 811043)) (lf 127008023060679) (lf 70926889590897) (lf 8855446067257749012544)) (node (node (lf 7315234853) (lf 12617351228) (lf 7315234853) (lf 7315234853)) (lf 6241869851) (lf 3293473) (lf 14898937907)))) (node (node (node (node (lf 1204357) (lf 7305631303900850290696) (lf 1204357) (lf 1204357)) (node (lf 3288719375) (lf 753744) (lf 3288719375) (lf 3288719375)) (lf 140202699579551) (lf 3522869)) (node (node (lf 945853788618670227) (lf 108858899480588) (lf 945853788618670227) (lf 945853788618670227)) (lf 8120639541) (lf 13429788193594314407980) (lf 3252619)) (node (node (lf 10738704538) (lf 8781370839695903424538) (lf 10738704538) (lf 10738704538)) (lf 12953575599) (lf 8523849851) (lf 6862963500321660567580)) (node (node (lf 8412526037914533249156) (lf 891802893421166628) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 5302181903) (lf 9482770506746634698944) (lf 74770213339144))) (node (node (node (lf 1006706695) (lf 1071931485487497224) (lf 1006706695) (lf 1006706695)) (node (lf 1071953480082833550) (lf 1153043558988234844) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 70925010329633) (lf 3260743)) (node (node (lf 7895918115861830975622) (lf 1153043558988234764) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 105016045559963) (lf 1974385) (lf 15033172035)) (node (node (lf 88521357582479) (lf 84669643751450) (lf 88521357582479) (lf 88521357582479)) (lf 96718788228421268019740704) (lf 141304224768189) (lf 6862999537914772619308)) (node (node (lf 26940786663461) (lf 8191246178216592326704) (lf 26940786663461) (lf 26940786663461)) (lf 7852499029) (lf 3260685) (lf 78070694699022))) (node (node (node (lf 1188963496369373188) (lf 846761396367736844) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 434227) (lf 6913040483) (lf 3277145)) (node (node (lf 1269787) (lf 792711605917188110) (lf 1269787) (lf 1269787)) (lf 35738221977645) (lf 2056437) (lf 139648446742556)) (node (node (lf 106113677910169) (lf 891800693324169248) (lf 106113677910169) (lf 106113677910169)) (lf 9445602263833815416992) (lf 9445881521099734106302) (lf 8855446056262632734764)) (node (node (lf 1342104577880981538) (lf 1071953475720282160) (lf 1342104577880981538) (lf 1342104577880981538)) (lf 6510272537) (lf 3195163) (lf 12013240400))) (node (node (node (lf 1171471) (lf 11006148620) (lf 1171471) (lf 1171471)) (lf 1098981675319574692) (lf 131407143297191) (lf 3424613)) (node (node (lf 4093878299) (lf 78072573984782) (lf 4093878299) (lf 4093878299)) (lf 139101174472877) (lf 16443547829) (lf 6346382606463792283672)) (node (node (lf 1351717) (lf 1153009474127757344) (lf 1351717) (lf 1351717)) (lf 1035945575462789254) (lf 70926889394241) (lf 9150666030031676768320)) (node (node (lf 33538393350181) (lf 999907975236288582) (lf 33538393350181) (lf 33538393350181)) (lf 68725718605909) (lf 3326245) (lf 1466476))))) (node (node (node (node (node (lf 155653) (lf 792708304429219848) (lf 155653) (lf 155653)) (node (lf 59926672416781) (lf 108858899660870) (lf 59926672416781) (lf 59926672416781)) (lf 12839492374438441861148) (lf 3195179)) (node (node (lf 95668115988614) (lf 96763197653004) (lf 95668115988614) (lf 95668115988614)) (lf 1515671) (lf 7449976939) (lf 3260781)) (node (node (lf 2214830093) (lf 78072574083086) (lf 2214830093) (lf 2214830093)) (lf 9298010295745849426076) (lf 974935) (lf 9150359763266782461976)) (node (node (lf 95119098552483) (lf 130852622024736) (lf 95119098552483) (lf 95119098552483)) (lf 876623) (lf 116061638510497148659695712) (lf 1117015866312949856))) (node (node (node (lf 89070240841860) (lf 96766150443016) (lf 89070240841860) (lf 89070240841860)) (node (lf 7449468943) (lf 122053039210576) (lf 7449468943) (lf 7449468943)) (lf 139652943757470) (lf 3506491)) (node (node (lf 10182981059645553180676) (lf 655372) (lf 10182981059645553180676) (lf 10182981059645553180676)) (lf 12416622745) (lf 110621361578709332567834670) (lf 3219847)) (node (node (lf 18144022454287) (lf 792718202986954778) (lf 18144022454287) (lf 18144022454287)) (lf 17114325179) (lf 16980598971) (lf 8855211860285916020764)) (node (node (lf 6912548903) (lf 1071946878650286116) (lf 6912548903) (lf 6912548903)) (lf 184724396580942) (lf 3318163) (lf 5369126924))) (node (node (node (lf 10134560903) (lf 693632409685573644) (lf 10134560903) (lf 10134560903)) (node (lf 35737416622121) (lf 14899052638) (lf 35737416622121) (lf 35737416622121)) (lf 53332555735073) (lf 3260747)) (node (node (lf 270361) (lf 693632413309550606) (lf 270361) (lf 270361)) (lf 9224227824150620029082) (lf 62129856716849) (lf 85772107743256)) (node (node (lf 105014032031887) (lf 8781650062872800903194) (lf 105014032031887) (lf 105014032031887)) (lf 141300197728441) (lf 140754468896956) (lf 9150449846254446313516)) (node (node (lf 10920724715757726105608) (lf 11811815472) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 6376054855) (lf 3244303) (lf 87968916832288))) (node (node (node (lf 110512261243017) (lf 10334978060) (lf 110512261243017) (lf 110512261243017)) (lf 1532083) (lf 64328745918501) (lf 3293533)) (node (node (lf 10404369013426501148690) (lf 103363622961166) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 33538661785629) (lf 1859795) (lf 13423181868)) (node (node (lf 1008894837821505688) (lf 9445624766435030515744) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 1646725) (lf 70927023841345) (lf 9372080991117006307372)) (node (node (lf 1417261) (lf 891816087560699964) (lf 1417261) (lf 1417261)) (lf 8120967193) (lf 3359007) (lf 974928)))) (node (node (node (node (lf 286727) (lf 999873890375270408) (lf 286727) (lf 286727)) (node (lf 103915728511141) (lf 999907976175927366) (lf 103915728511141) (lf 103915728511141)) (lf 53332690001951) (lf 3440943)) (node (node (lf 95668115988614) (lf 891816085010481164) (lf 95668115988614) (lf 95668115988614)) (lf 1564823) (lf 909419) (lf 3285391)) (node (node (lf 51129505521677) (lf 999877189850349582) (lf 51129505521677) (lf 51129505521677)) (lf 4362592287) (lf 2023639) (lf 7896161310237346398232)) (node (node (lf 125905692598437) (lf 792723700545093668) (lf 125905692598437) (lf 125905692598437)) (lf 1486246157188972610) (lf 141304358969585) (lf 9150593984532266614870))) (node (node (node (lf 106501) (lf 891787500258377736) (lf 106501) (lf 106501)) (node (lf 105015240155279) (lf 15972810832) (lf 105015240155279) (lf 105015240155279)) (lf 70925010329693) (lf 3350935)) (node (node (lf 10268893319) (lf 122052099670028) (lf 10268893319) (lf 10268893319)) (lf 12416524441) (lf 140203907735727) (lf 3359103)) (node (node (lf 52228882915343) (lf 891797393983979546) (lf 52228882915343) (lf 52228882915343)) (lf 1581121) (lf 70926889492573) (lf 6862999529118679597084)) (node (node (lf 15503532199) (lf 11006738468) (lf 15503532199) (lf 15503532199)) (lf 184725470445649) (lf 3178761) (lf 135804584968204))) (node (node (node (lf 11208351879) (lf 78070694395916) (lf 11208351879) (lf 11208351879)) (node (lf 11216124835161333661736) (lf 15972810860) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 8657838113) (lf 3211601)) (node (node (lf 88520954929289) (lf 87970459942926) (lf 88520954929289) (lf 88520954929289)) (lf 35738222026797) (lf 70926083956785) (lf 94568469331996)) (node (node (lf 1318945) (lf 8781388857392947822624) (lf 1318945) (lf 1318945)) (lf 106115288670369) (lf 115457138711704186634747966) (lf 1008916279237279788)) (node (node (lf 92919941079177) (lf 11811913776) (lf 92919941079177) (lf 92919941079177)) (lf 1108007568553951382) (lf 3178773) (lf 135801497845808))) (node (node (node (lf 7379454317793297612932) (lf 87966299193356) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 4094074917) (lf 134155788370084) (lf 3277151)) (node (node (lf 102265185853586) (lf 108861181181966) (lf 102265185853586) (lf 102265185853586)) (lf 95509714816837451367415836) (lf 16980582645) (lf 105565599039546)) (node (node (lf 1335331) (lf 87968178634784) (lf 1335331) (lf 1335331)) (lf 12027664488512300269574) (lf 70927023743073) (lf 7084387492795500675124)) (node (node (lf 7315267629) (lf 12617220156) (lf 7315267629) (lf 7315267629)) (lf 6376104027) (lf 3178785) (lf 974940)))) (node (node (node (node (lf 548899) (lf 639585919246123016) (lf 548899) (lf 548899)) (node (lf 103365905588388) (lf 140750776959046) (lf 103365905588388) (lf 103365905588388)) (lf 140202833862871) (lf 3375413)) (node (node (lf 1812127763) (lf 108857825738764) (lf 1812127763) (lf 1812127763)) (lf 9076653869361316282518) (lf 68727060930605) (lf 3391859)) (node (node (lf 6241624093) (lf 1152999578523238414) (lf 6241624093) (lf 6241624093)) (lf 8523341883) (lf 1153058410315284664) (lf 9150548914451132366872)) (node (node (lf 6641602578041397330052) (lf 891802891542118436) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 5436465167) (lf 141303419248833) (lf 9298276029010826690656))) (node (node (node (lf 1122437) (lf 999873890375827464) (lf 1122437) (lf 1122437)) (node (lf 131404458745999) (lf 1153052355081388112) (lf 131404458745999) (lf 131404458745999)) (lf 6510338081) (lf 3162439)) (node (node (lf 10671546503) (lf 140746079043596) (lf 10671546503) (lf 10671546503)) (lf 1531963) (lf 139654084812974) (lf 3539327)) (node (node (lf 88521357615247) (lf 84668570009626) (lf 88521357615247) (lf 88521357615247)) (lf 35737953509409) (lf 68726792364093) (lf 8855446047466539712540)) (node (node (lf 15503515783) (lf 846773494217146416) (lf 15503515783) (lf 15503515783)) (lf 14430134419) (lf 3178765) (lf 2023436))) (node (node (node (lf 1122313) (lf 78072573444108) (lf 1122313) (lf 1122313)) (lf 8855301943827497320616) (lf 15101313184) (lf 3342673)) (node (node (lf 101165338640520) (lf 90169483231246) (lf 101165338640520) (lf 101165338640520)) (lf 33539064504349) (lf 140753663541424) (lf 131951865233436)) (node (node (lf 10625756967207516225564) (lf 846764697050382368) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 7121298999747529801888) (lf 141304358756543) (lf 9150539918246993887276)) (node (node (lf 101716168319113) (lf 11812044848) (lf 101716168319113) (lf 101716168319113)) (lf 8120885333) (lf 3293461) (lf 135802974339142))) (node (node (node (lf 147337511018500) (lf 792723697592205324) (lf 147337511018500) (lf 147337511018500)) (lf 846777897163571364) (lf 13208400242012121219110) (lf 3514795)) (node (node (lf 33537319477275) (lf 78071500242958) (lf 33537319477275) (lf 33537319477275)) (lf 103916399599773) (lf 16980549861) (lf 136355548954736)) (node (node (lf 11208532131) (lf 10738171936) (lf 11208532131) (lf 11208532131)) (lf 127008023044231) (lf 70926889590849) (lf 9150593972437638709312)) (node (node (lf 4094009357) (lf 130854501072956) (lf 4094009357) (lf 4094009357)) (lf 6376087635) (lf 3326241) (lf 14899142750)))) (node (node (node (node (lf 1335429) (lf 720650712538939400) (lf 1335429) (lf 1335429)) (node (lf 7449485359) (lf 7248511056) (lf 7449485359) (lf 7449485359)) (lf 139653010940118) (lf 3359031)) (node (node (lf 10182836931263069306884) (lf 1071965570347876364) (lf 10182836931263069306884) (lf 10182836931263069306884)) (lf 4362543145) (lf 13429788191944845590572) (lf 3408249)) (node (node (lf 103364831715482) (lf 738675006653104154) (lf 103364831715482) (lf 103364831715482)) (lf 12953575583) (lf 8389615707) (lf 7084324429206577840156)) (node (node (lf 8412526040113757855876) (lf 90166128148516) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 7449862223) (lf 9482770504547611443392) (lf 74774776741896))) (node (node (node (lf 4764803079) (lf 1152996279988125704) (lf 4764803079) (lf 4764803079)) (node (lf 1071961176731410574) (lf 884828) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 6510321745) (lf 3342663)) (node (node (lf 1253401) (lf 884748) (lf 1253401) (lf 1253401)) (lf 138001394393243) (lf 70926084202605) (lf 16107044931)) (node (node (lf 105014166282383) (lf 1071941381092147226) (lf 105014166282383) (lf 105014166282383)) (lf 106115691421857) (lf 141304224719037) (lf 7084360466799689891884)) (node (node (lf 26940786663433) (lf 108863462883376) (lf 26940786663433) (lf 26940786663433)) (lf 761941) (lf 3293453) (lf 78073312182286))) (node (node (node (lf 1188972292462395396) (lf 891797393312530444) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 483379) (lf 15504023779) (lf 3178845)) (node (node (lf 10404224882845128286226) (lf 792711606990929934) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 35738221977629) (lf 2007267) (lf 94569274638376)) (node (node (lf 123705863954585) (lf 8191246169420499304480) (lf 123705863954585) (lf 123705863954585)) (lf 581699) (lf 9445881521099733975230) (lf 9150593961442522431532)) (node (node (lf 1342130966160048162) (lf 891816085681651772) (lf 1342130966160048162) (lf 1342130966160048162)) (lf 8120885273) (lf 3244315) (lf 16576643152))) (node (node (node (lf 1216014782356905990) (lf 90167201529868) (lf 1216014782356905990) (lf 1216014782356905990)) (lf 466983) (lf 1108016365720846534) (lf 3408231)) (node (node (lf 6241361947) (lf 1071934784022380558) (lf 6241361947) (lf 6241361947)) (lf 139100905906333) (lf 16443416757) (lf 8264843990133075312664)) (node (node (lf 55528894308389) (lf 122056528871456) (lf 55528894308389) (lf 55528894308389)) (lf 126458200121478) (lf 70926621089889) (lf 9372026958916594040896)) (node (node (lf 26941055082509) (lf 13288210502) (lf 26941055082509) (lf 26941055082509)) (lf 68725987057749) (lf 3162407) (lf 2023532))))) (node (node (node (node (node (lf 286725) (lf 891787497707765768) (lf 286725) (lf 286725)) (node (lf 33538124849165) (lf 1071965570348056646) (lf 33538124849165) (lf 33538124849165)) (lf 12839492372788973043740) (lf 3244331)) (node (node (lf 10604372102) (lf 999895880608120844) (lf 10604372102) (lf 10604372102)) (lf 2023609) (lf 7315742819) (lf 3309933)) (node (node (lf 4093911069) (lf 1071934784022478862) (lf 4093911069) (lf 4093911069)) (lf 1564735) (lf 2040055) (lf 963880281621315608)) (node (node (lf 99517145063587) (lf 6936768495413189017636) (lf 99517145063587) (lf 99517145063587)) (lf 745539) (lf 116061638510497148122693696) (lf 8265105231896812109908))) (node (node (node (lf 872488965) (lf 792708308456046600) (lf 872488965) (lf 872488965)) (node (lf 91277957943850287122137102) (lf 1071978764487606352) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 1843297) (lf 3522875)) (node (node (lf 2080579607) (lf 7248412684) (lf 2080579607) (lf 2080579607)) (lf 16711622837) (lf 110620845065368920025317422) (lf 3375485)) (node (node (lf 52229017165851) (lf 7305757414586021543962) (lf 52229017165851) (lf 52229017165851)) (lf 12819226783) (lf 17114816699) (lf 9150359765465805717532)) (node (node (lf 6912598055) (lf 11006607396) (lf 6912598055) (lf 6912598055)) (lf 184725470322766) (lf 3326211) (lf 7986610188))) (node (node (node (lf 11208302727) (lf 792711602964119564) (lf 11208302727) (lf 11208302727)) (node (lf 11215908654132681343016) (lf 140752387571806) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 70925010313249) (lf 3293515)) (node (node (lf 204809) (lf 693632415188598798) (lf 204809) (lf 204809)) (lf 1126004372998078618) (lf 70926084186193) (lf 94568200896536)) (node (node (lf 122606218076303) (lf 130852219371546) (lf 122606218076303) (lf 122606218076303)) (lf 106115557105825) (lf 2089087) (lf 9298023798844391161900)) (node (node (lf 10920724719606218145800) (lf 96764271657008) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 122609976631495) (lf 3260687) (lf 90165322604580))) (node (node (node (lf 756688309476966532) (lf 84669643309068) (lf 756688309476966532) (lf 756688309476966532)) (lf 1466531) (lf 1603345245797105700) (lf 3342685)) (node (node (lf 837756402579759250) (lf 891790796914212878) (lf 837756402579759250) (lf 837756402579759250)) (lf 68723570810909) (lf 9224480056518695862450) (lf 123156845821996)) (node (node (lf 1008911880453079196) (lf 87967104892960) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 125358554284164) (lf 70927023808625) (lf 1080973873409556526)) (node (node (lf 3288703013) (lf 8781541995173441486908) (lf 3288703013) (lf 3288703013)) (lf 1549291054145634328) (lf 3440927) (lf 2023504)))) (node (node (node (node (lf 548871) (lf 9126903816) (lf 548871) (lf 548871)) (node (lf 11812577444) (lf 8781650087062056714310) (lf 11812577444) (lf 11812577444)) (lf 105785658228184424664186958) (lf 3178801)) (node (node (lf 1204243) (lf 103360267517964) (lf 1204243) (lf 1204243)) (lf 2023615) (lf 68727060930667) (lf 3309935)) (node (node (lf 51131384602653) (lf 9530343438) (lf 51131384602653) (lf 51131384602653)) (lf 8523358271) (lf 13872528070710259515448) (lf 8265096191712208519192)) (node (node (lf 125906229469349) (lf 96768029491236) (lf 125906229469349) (lf 125906229469349)) (lf 5436465223) (lf 141304224751809) (lf 9150666047623862812768))) (node (node (node (lf 2483134469) (lf 8781541966586139164680) (lf 2483134469) (lf 2483134469)) (node (lf 131404458762415) (lf 17180917840) (lf 131404458762415) (lf 131404458762415)) (lf 53332690051105) (lf 3408193)) (node (node (lf 14429659287) (lf 753676) (lf 14429659287) (lf 14429659287)) (lf 16711622825) (lf 140203773452463) (lf 3383707)) (node (node (lf 86441664369572614550798358) (lf 8191246166121964421146) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 35738356162593) (lf 70926889492541) (lf 7084360458003596869660)) (node (node (lf 11745419427) (lf 130852890460196) (lf 11745419427) (lf 11745419427)) (lf 102157552558725185994768402) (lf 3211529) (lf 417804))) (node (node (node (lf 13355835527) (lf 78071499702284) (lf 13355835527) (lf 13355835527)) (node (lf 106114751783081) (lf 17180917868) (lf 106114751783081) (lf 106114751783081)) (lf 70925010214945) (lf 3244369)) (node (node (lf 101715631349897) (lf 6493992582353198022670) (lf 101715631349897) (lf 101715631349897)) (lf 35738222026781) (lf 141303419363505) (lf 98966515908636)) (node (node (lf 53328528793629) (lf 792721500716531744) (lf 53328528793629) (lf 53328528793629)) (lf 141300197695665) (lf 115457138711704186634616894) (lf 1117002670294368300)) (node (node (lf 97318121824393) (lf 96764271755312) (lf 97318121824393) (lf 97318121824393)) (lf 1108003719927611542) (lf 3195157) (lf 12013928496))) (node (node (node (lf 900812294652502150) (lf 87967104499724) (lf 900812294652502150) (lf 900812294652502150)) (lf 93091568025198314593337380) (lf 1892455) (lf 3293535)) (node (node (lf 1286173) (lf 891790798793261070) (lf 1286173) (lf 1286173)) (lf 95509714830349899516968988) (lf 16712114405) (lf 138550948364346)) (node (node (lf 303139) (lf 1071944679627030560) (lf 303139) (lf 303139)) (lf 12027736546106338197510) (lf 70927023743041) (lf 9298023803242437673012)) (node (node (lf 4094009381) (lf 103361341521980) (lf 4094009381) (lf 4094009381)) (lf 6241869907) (lf 3211553) (lf 2023516)))) (node (node (node (node (lf 9518817198302440767492) (lf 7305604282303086018568) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1433647) (lf 1071965570348187718) (lf 1433647) (lf 1433647)) (lf 123710025162911) (lf 3391797)) (node (node (lf 10403111059) (lf 999907975236206604) (lf 10403111059) (lf 10403111059)) (lf 4362543157) (lf 13429788193594314408036) (lf 3424627)) (node (node (lf 51131384569869) (lf 7305631313796454940698) (lf 51131384569869) (lf 51131384569869)) (lf 4228243487) (lf 136905708437688) (lf 9150593950447406153752)) (node (node (lf 8412526040113757855906) (lf 891802892347424804) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 6375989319) (lf 9482770506747171700928) (lf 9372063005305799114848))) (node (node (node (lf 1351813) (lf 9127460872) (lf 1351813) (lf 1351813)) (node (lf 855780697969049742) (lf 14898937948) (lf 855780697969049742) (lf 855780697969049742)) (lf 70925010329681) (lf 3211591)) (node (node (lf 14429708439) (lf 14898937868) (lf 14429708439) (lf 14429708439)) (lf 4094124059) (lf 1144046262788341934) (lf 3309953)) (node (node (lf 105014166282395) (lf 999883785980477466) (lf 105014166282395) (lf 105014166282395)) (lf 70922862469153) (lf 114852675792889672658419772) (lf 9298239962830412316700)) (node (node (lf 8486285992611741450374) (lf 891809488611885104) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1744981) (lf 3195149) (lf 16576774156))) (node (node (node (lf 22541666164743) (lf 1152999578522468364) (lf 22541666164743) (lf 22541666164743)) (lf 1080969475564880040) (lf 140752589668512) (lf 3277139)) (node (node (lf 828750302635278472) (lf 7305703364793423233038) (lf 828750302635278472) (lf 828750302635278472)) (lf 68723570860085) (lf 17181843632) (lf 136349911810076)) (node (node (lf 10625756967207516209176) (lf 103364830920736) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 9445602264933595480224) (lf 140203773386943) (lf 8265105209906579554348)) (node (node (lf 101716705222793) (lf 130853695766576) (lf 101716705222793) (lf 101716705222793)) (lf 5839167513) (lf 3326229) (lf 1112511167039520838))) (node (node (node (lf 147337511141389) (lf 891802890870751244) (lf 147337511141389) (lf 147337511141389)) (lf 1098981675520925874) (lf 13208400238163494748198) (lf 3375461)) (node (node (lf 51129505521691) (lf 999877188910710798) (lf 51129505521691) (lf 51129505521691)) (lf 139100906021021) (lf 16980549845) (lf 138554572243056)) (node (node (lf 15235063971) (lf 87968178733088) (lf 15235063971) (lf 15235063971)) (lf 117661167575174) (lf 70926889525345) (lf 9298167925027583557696)) (node (node (lf 7315365933) (lf 140750105870396) (lf 7315365933) (lf 7315365933)) (lf 6376087579) (lf 3195173) (lf 16577708126)))) (node (node (node (node (lf 1204359) (lf 87970057289736) (lf 1204359) (lf 1204359)) (node (lf 61026184060943) (lf 130849266434128) (lf 61026184060943) (lf 61026184060943)) (lf 123160269340830) (lf 3424567)) (node (node (lf 10182981046451145162756) (lf 1153030364848504844) (lf 10182981046451145162756) (lf 10182981046451145162756)) (lf 8120705081) (lf 13429788193594314358828) (lf 3424633)) (node (node (lf 12617752730) (lf 90170288537626) (lf 12617752730) (lf 12617752730)) (lf 17114341567) (lf 8523833435) (lf 900814493943431196)) (node (node (lf 2751782947) (lf 999889283538616356) (lf 2751782947) (lf 2751782947)) (lf 6375989263) (lf 9482761497348356702400) (lf 98416625664012))) (node (node (node (lf 1543626759) (lf 9127559176) (lf 1543626759) (lf 1543626759)) (node (lf 8781505959783715618958) (lf 15972810844) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 8657838173) (lf 3162443)) (node (node (lf 204823) (lf 15972810764) (lf 204823) (lf 204823)) (lf 138001528610971) (lf 62129856946257) (lf 1008889885857701912)) (node (node (lf 122606352326799) (lf 1153006175592775706) (lf 122606352326799) (lf 122606352326799)) (lf 141300197744817) (lf 140754468946164) (lf 9297969755648862617644)) (node (node (lf 26940786647049) (lf 891809490490933296) (lf 26940786647049) (lf 26940786647049)) (lf 958549) (lf 3326221) (lf 16577052686))) (node (node (node (lf 1188972293469052932) (lf 84667764260876) (lf 1188972293469052932) (lf 1188972293469052932)) (lf 417827) (lf 15504007331) (lf 3195229)) (node (node (lf 10404368998033204142098) (lf 8781442890692871716878) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 68723839311925) (lf 2007251) (lf 138549740404776)) (node (node (lf 123705863938201) (lf 108862389141536) (lf 123705863938201) (lf 123705863938201)) (lf 680003) (lf 9445881518900173848766) (lf 9298239971626505338924)) (node (node (lf 1342130966965370924) (lf 891816086486958140) (lf 1342130966965370924) (lf 1342130966965370924)) (lf 8120967253) (lf 3277083) (lf 135804584968272))) (node (node (node (lf 1216014783430647814) (lf 1071946878649925644) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 93696104730989123072213014) (lf 1108016365720846502) (lf 3178861)) (node (node (lf 33537051025421) (lf 1152999578523009038) (lf 33537051025421) (lf 33537051025421)) (lf 7084401006900703232156) (lf 991351) (lf 7822194189957278826520)) (node (node (lf 88253503491431971867082756) (lf 8781650066171335786528) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 13490512009) (lf 70926621089857) (lf 9372062987713613070400)) (node (node (lf 59926672416805) (lf 108858899562566) (lf 59926672416805) (lf 59926672416805)) (lf 68725987057693) (lf 3375401) (lf 16577839214))))) (node (node (node (node (node (lf 548869) (lf 74772159496200) (lf 548869) (lf 548869)) (node (lf 59926403915789) (lf 1153030364848685126) (lf 59926403915789) (lf 59926403915789)) (lf 12839492374438441811996) (lf 3309867)) (node (node (lf 11678113926) (lf 11811553292) (lf 11678113926) (lf 11678113926)) (lf 1466519) (lf 8255283307) (lf 3342701)) (node (node (lf 6241394717) (lf 1152999578523107342) (lf 6241394717) (lf 6241394717)) (lf 4362592315) (lf 2089207) (lf 1008916277895102488)) (node (node (lf 125905424130211) (lf 7305703376888051138596) (lf 125905424130211) (lf 125905424130211)) (lf 876611) (lf 141304359002361) (lf 9150548947436481200212))) (node (node (node (lf 73733) (lf 891787498379329544) (lf 73733) (lf 73733)) (node (lf 97318524477583) (lf 1153043558988234832) (lf 97318524477583) (lf 97318524477583)) (lf 6510338141) (lf 3277117)) (node (node (lf 5838725143) (lf 130849266335756) (lf 5838725143) (lf 5838725143)) (lf 12953526425) (lf 110621361578709332567638062) (lf 3416479)) (node (node (lf 34636831121423) (lf 846761398515499034) (lf 34636831121423) (lf 34636831121423)) (lf 17114325167) (lf 2072701) (lf 9297933718055750565916)) (node (node (lf 88859811084653856798556166) (lf 122056797306916) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1513271053890756686) (lf 3547567) (lf 12013240332))) (node (node (node (lf 13355786375) (lf 846754799297871884) (lf 13355786375) (lf 13355786375)) (node (lf 11216124826914795126824) (lf 1071978764487721054) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 8657838161) (lf 3342667)) (node (node (lf 31338296188937) (lf 7305631307199385174030) (lf 31338296188937) (lf 31338296188937)) (lf 1548349) (lf 70926084186161) (lf 13423018008)) (node (node (lf 122606218043535) (lf 738678305187987488) (lf 122606218043535) (lf 122606218043535)) (lf 141300197728433) (lf 70927023726687) (lf 9371810775139363586092)) (node (node (lf 10920724719606218129416) (lf 1071953475720052784) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 122609976533143) (lf 3293455) (lf 90167940087844))) (node (node (node (lf 900803497552822404) (lf 1071941381091704844) (lf 900803497552822404) (lf 900803497552822404)) (lf 1466515) (lf 15369789605) (lf 3162463)) (node (node (lf 86871888846994) (lf 891790797719519246) (lf 86871888846994) (lf 86871888846994)) (lf 68723570745373) (lf 8121131061) (lf 126455380754476)) (node (node (lf 1008911880453079192) (lf 999887084515360800) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 1630279) (lf 70927023808609) (lf 8265105211006091182126)) (node (node (lf 4094042157) (lf 9445624781828193304636) (lf 4094042157) (lf 4094042157)) (lf 12691900407449786155032) (lf 3490079) (lf 753715)))) (node (node (node (node (lf 286739) (lf 74774038544392) (lf 286739) (lf 286739)) (node (lf 12617908397) (lf 13288439878) (lf 12617908397) (lf 12617908397)) (lf 105784551419033653416149022) (lf 3211569)) (node (node (lf 188435) (lf 12616957964) (lf 188435) (lf 188435)) (lf 1368215) (lf 62129722712109) (lf 3342703)) (node (node (lf 4093878285) (lf 140747018862606) (lf 4093878285) (lf 4093878285)) (lf 4228341807) (lf 140754200477940) (lf 9150539907251877609496)) (node (node (lf 125905424130181) (lf 792723701618835492) (lf 125905424130181) (lf 125905424130181)) (lf 6376005711) (lf 141304224686273) (lf 9298240000213807661152))) (node (node (node (lf 303109) (lf 9445624753240890982408) (lf 303109) (lf 303109)) (node (lf 131403519221903) (lf 130849266565200) (lf 131403519221903) (lf 131403519221903)) (lf 6510338129) (lf 3440961)) (node (node (lf 10671546515) (lf 7248510988) (lf 10671546515) (lf 10671546515)) (lf 16711622809) (lf 139654084813030) (lf 3441023)) (node (node (lf 86441664369572614550765582) (lf 108861986488346) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 35738221944865) (lf 70926889361469) (lf 7084387479601361141788)) (node (node (lf 15503515811) (lf 140748495257636) (lf 15503515811) (lf 15503515811)) (lf 14430150867) (lf 3227913) (lf 1466380))) (node (node (node (lf 13355901063) (lf 999877188910170124) (lf 13355901063) (lf 13355901063)) (lf 132503030833321) (lf 141302345490593) (lf 3260753)) (node (node (lf 87971199107208) (lf 7305649321597894688782) (lf 87971199107208) (lf 87971199107208)) (lf 68723839311931) (lf 17181843694) (lf 102265050841116)) (node (node (lf 10625612834976808796184) (lf 96767761055776) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 141300197695649) (lf 141304358887647) (lf 7896161321232462676012)) (node (node (lf 101716705222821) (lf 122057602613296) (lf 101716705222821) (lf 101716705222821)) (lf 1108007568553853078) (lf 3227925) (lf 135801498075184))) (node (node (node (lf 900812294652502148) (lf 10737680396) (lf 900812294652502148) (lf 900812294652502148)) (lf 103916265447589) (lf 61029808365639) (lf 3318163)) (node (node (lf 2214830107) (lf 8781541969884674048014) (lf 2214830107) (lf 2214830107)) (lf 106115557187765) (lf 16712114389) (lf 131954281152576)) (node (node (lf 319523) (lf 1153009474127659040) (lf 319523) (lf 319523)) (lf 98531217821735768159698950) (lf 70927023611969) (lf 8265105220901695832128)) (node (node (lf 3020201997) (lf 122058407919676) (lf 3020201997) (lf 3020201997)) (lf 8255152219) (lf 3277089) (lf 16576774236)))) (node (node (node (node (lf 1106053) (lf 693629114774667272) (lf 1106053) (lf 1106053)) (node (lf 4228259887) (lf 122052099670096) (lf 4228259887) (lf 4228259887)) (lf 140202833862815) (lf 3424565)) (node (node (lf 14161240211) (lf 13288128524) (lf 14161240211) (lf 14161240211)) (lf 3825639449) (lf 13429734148749317144620) (lf 3539315)) (node (node (lf 103914654638235) (lf 87971265249306) (lf 103914654638235) (lf 103914654638235)) (lf 8523341855) (lf 140754200477880) (lf 6641602571436743295004)) (node (node (lf 8412490009117514285188) (lf 108862657576996) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 7449731143) (lf 9482770506747171569856) (lf 9372063014101892137072))) (node (node (node (lf 1105927) (lf 74774039101448) (lf 1105927) (lf 1105927)) (node (lf 1071961176731410598) (lf 1071978764487606364) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 53332689952801) (lf 3227975)) (node (node (lf 14429642887) (lf 122053039210508) (lf 14429642887) (lf 14429642887)) (lf 94905178124558541550665754) (lf 139654017630382) (lf 10469531676)) (node (node (lf 122606352326811) (lf 10335420442) (lf 122606352326811) (lf 122606352326811)) (lf 96718788228421268288241712) (lf 114852675792889672658288700) (lf 8265105207707556298792)) (node (node (lf 1384489) (lf 891809489417191472) (lf 1384489) (lf 1384489)) (lf 6241820755) (lf 3244301) (lf 140754065293324))) (node (node (node (lf 9740061028098481635332) (lf 792718200033984524) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 1080969475564863656) (lf 17181712544) (lf 3227993)) (node (node (lf 101165808427144) (lf 792711605111881742) (lf 101165808427144) (lf 101165808427144)) (lf 33539064438813) (lf 111830139851395718072385586) (lf 138548935098396)) (node (node (lf 88521357631641) (lf 891800692518862880) (lf 88521357631641) (lf 88521357631641)) (lf 9445602264933327044768) (lf 9445881521099734106334) (lf 9150548925446248644652)) (node (node (lf 828759099802173604) (lf 140749300564016) (lf 828759099802173604) (lf 828759099802173604)) (lf 8120967255) (lf 3162395) (lf 16577511494))) (node (node (node (lf 1206988891270258692) (lf 90165322481676) (lf 1206988891270258692) (lf 1206988891270258692)) (lf 1098979476296319140) (lf 131407143526599) (lf 3391845)) (node (node (lf 1946378253) (lf 9530114062) (lf 1946378253) (lf 1946378253)) (lf 106115557073053) (lf 16980549813) (lf 139654083887216)) (node (node (lf 1017911383462019235) (lf 1071944679627128864) (lf 1017911383462019235) (lf 1017911383462019235)) (lf 126457260597382) (lf 70926889525313) (lf 9371954901322555981888)) (node (node (lf 7315234829) (lf 108857825820742) (lf 7315234829) (lf 7315234829)) (lf 6107586587) (lf 3309861) (lf 135804585082974)))) (node (node (node (node (lf 1335431) (lf 720650714417987592) (lf 1335431) (lf 1335431)) (node (lf 3154436111) (lf 140746079043664) (lf 3154436111) (lf 3154436111)) (lf 139653010940062) (lf 3359035)) (node (node (lf 10182981059645553180690) (lf 6174670860) (lf 10182981059645553180690) (lf 10182981059645553180690)) (lf 3825541145) (lf 1957999) (lf 3449251)) (node (node (lf 12617777309) (lf 8781388854094412939290) (lf 12617777309) (lf 12617777309)) (lf 12819325103) (lf 8523833403) (lf 7822194192156302082076)) (node (node (lf 3154452519) (lf 11006509092) (lf 3154452519) (lf 3154452519)) (lf 7449731087) (lf 3162371) (lf 135800021008396))) (node (node (node (lf 4764852231) (lf 122054918258696) (lf 4764852231) (lf 4764852231)) (node (lf 1071961176664227982) (lf 17180917852) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 6510321697) (lf 3195211)) (node (node (lf 18143619768329) (lf 17180917772) (lf 18143619768329) (lf 18143619768329)) (lf 855787295844221082) (lf 62129856946225) (lf 1144000075715338268)) (node (node (lf 122608365609119) (lf 10335518746) (lf 122608365609119) (lf 122608365609119)) (lf 141300197744801) (lf 140754468946108) (lf 7084387488397454164012)) (node (node (lf 10920724719606218145828) (lf 96763197915184) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 16376307922) (lf 3162383) (lf 1153057303823384590))) (node (node (node (lf 110511187370119) (lf 84668569567244) (lf 110511187370119) (lf 110511187370119)) (lf 417811) (lf 1876069) (lf 3244381)) (node (node (lf 10404369013426501156891) (lf 7305757407988951777294) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 35738221912093) (lf 2056419) (lf 102266124582956)) (node (node (lf 123708011454617) (lf 891800694397911072) (lf 123708011454617) (lf 123708011454617)) (lf 811075) (lf 2105473) (lf 9298276000423524368428)) (node (node (lf 1342130966965354530) (lf 8191246184813662093372) (lf 1342130966965354530) (lf 1342130966965354530)) (lf 6510256153) (lf 3293467) (lf 655411))) (node (node (node (lf 1216014783430770703) (lf 891809487940616204) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 1564857) (lf 1108012517094375590) (lf 3195245)) (node (node (lf 51129237069837) (lf 999877188910809102) (lf 51129237069837) (lf 51129237069837)) (lf 9298023808194401697964) (lf 1040503) (lf 7895981166252251250712)) (node (node (lf 88255274378863047984037892) (lf 9445732852826087604256) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 13490503816) (lf 70926620958785) (lf 1008923977697722454)) (node (node (lf 33538393350157) (lf 1071965570347958342) (lf 33538393350157) (lf 33538393350157)) (lf 12839492374438441861204) (lf 3424553) (lf 639585914816921608))))))
set_option maxRecDepth 524288 in
private def p18246 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x54a071c82d02420e3c0a7813d0266277c56c892d0cfa1a842eb838101c5053e416812115d60e3c0a789df13c625440a289250706126433e86a10bae03bc300c3811529053e575838f0c02256c56c832f0cfe1a8c3078249042a053c41488158082021a0a7c601071e256c56c832f0cfe1a8c2f6882d0242053a2f7c68b0bdd18064788aeb105a04840a28819065e20540798600902b0e0c49888150932010433f80870d460854306c60f049118061978383105e12644158041010e085457782490c021a84306482f865e20ba40ccaeb105a257c40c89150cfa0104350860115de021a4b0c6a30cb923c64168aeb070623c424c8a0e91e3048433e867f0d421a8c2f688f1065e053e08280c1029d23c62eb812107022454071c2b50122038a477c017003e0bb2417c67f0d4617b40a9c44902a520b61c9839115d60e3c1c18ad7105a23bc47688e911e2237c2a7849911ce1a0c3458661105e258446349dd836e0192417c38115d120b61c88aeb15ae0e3c1c1882d13be279c4f189e509321a0c4ee868b0cc220bc4a88961889e107a417c3810886041c201482d87222bac56b838f12c22b8450a8829105a20bc578c44f159928561c78af1142a2822578c2410a7e135437a4a1595d625842278a14879b142c1e64a1587222b3450a8ae511352b763258449075525864b0838315d62b74578849895bb280c2218adc95e30e04341868b0cc22804574c44315d12b7656e8a0292c71a0c303840292c30e445758ad7071e258c4af895b12c2153c33f86a30c96107c21283aa95df0e0c10a8aed856a0772575c1e703d6278a574c10d08052b5e1c18ad7093219fc3518ae78c962b8a572c025140d2b5e1c988ed13c60cc44f1824111322b5c351860f0492092c10a81b70116005c00f8041105600940de8073133216ec337862905da045450142ed85da09a4107819295c7111c1d54ad795ae2b86020808495bf042403a4add93c6044c1c084030cc21a2c32783aa95b701d42de862b0ca60eaa4f2c9e70a9e279256cc38314162b644ef495f8706257c4a88ad98402126256bc5b50cfe0e0c24c882b11322b2601280729573192c1d54a0787062b124acc50b0a0e108a20dc50b0a0e106a06bc44912b20e4c06b8ab90876281c4ac804d158e111c4bc4a07887625641c68447140d2816012805a92b32ae4564843b12b1245609e8145122925661c683910726109450288e70a9e107c09e844912b1177634585dc95ab13342594ad380ea2b462d986a10bae2b3e15a80de959b153c20f4ac9872610ec56489008a7314e429d84e49597011c1be83769593109455c843b1592153c20f813d089225ca564c04d07222ae421d844912ee2b1e09e8084958b2afc0394ac384160942529c533041204541a7c49914a601d219fc33f069e0a4a560c26704ca008a55fca5309312af621d844912e12ae61c78ab8957710ec4554ab9887628d255bc66f0c212ad6329866507460e04200443188622ad4217843b14712ad62188a1f084e289a218c431088e10f450b4ab385ea0dda558c02b020601c2557c06900ce0aac0684aad827204ec1494aab834611ca554c44307552a9e015807714a6125a552c66f0d092a8e15580d48b7f02c41e5455b8a0e156a2d5c0590b7e1a842d54aa180e616d435185ad00b1191e323838a953f01cc54ec3a3153716f431586528b5f1a642d7460b8a0a182a28bc5050a2d2a66351867e8a270abc28942b784b60ada355c6ad0d5518b631683368a2314141568510952f0fd409580dc86af0a2c1ab4a9581220372549c0dd1523295c2d945c38c6e1a642e146178d3e185a30fc6ad0c3d2a3e2828510950f14142894a67837e09f453385fc8c33044c42f45a78b4e186234ec5070a42155a34dc509150d18be317869f0d3909e613082788c2b185434d4a8d82a216d4545c6a30bd92a2649f88ad01e225ca348c50509e20a9428845a98b521a4426b4a8788b611fa316c62d0c2b1a9c30a461b8b52186c13e45ff8c5e1a7c2ff427784c209da439c1ef03e2222211dc98f03ee21ca11cc239051208ea1eec70307ba1bf22e8c1730369150e34585d084e70984139453f8a86136429f4a858a1602b41d783ca95071414276870e89bf137c23542bf84c60afa38ac5050e291c46282871091fb14240d7845d08f90d6626c84e1077d035e1ac8907087623f2067c0d70506033a1acc447087a23ca1aac35904fe0d5238ac2ad09de1452389c7770f2215f43ca434d869a0cf4149460b8552145a112c22504fa182c34f861c890314141568516835706ac240470f855a1452386c70d0e1e1c4c1e8871495030abc28b4711855e1452386c70b0e220f4c386470b87ae0f743854a7f89da143a53ec2470b6a1a8c3074a7b810a021c0348067016a0c9415582f494f31a843004a778b72181e34586608b47168c30345f78cde17da301c6a30c0529d610e807c94ab29543014a73837a00ec02d4a718916086c0ed451389d6144a537c06900ce0aac0eb46338d4218ca536c4bf092d29ae244849694d309f43098a678d5a186a532c1d100d1298e060815094c3180435085b294bf00fc03e4a5d8b66296e35085be94b3032c1494a578d42175a52ac6a30b81294e342866f0b750bd628481ab0525063e17a811e830f061c0c7802294a306ac23e4a4f815a0f2a239c45908e5) (ReplayFast.packedGroup 6 0x162577c1d100c92bb60128070955708bc0434a9387861a7a540c3f50ced29fe00981da94f7080c5644a5f84061ad240cc22f01111d06026808a8e17170434986b5805601ca356c48904320772292c52506460b02353c21d0a251a8e0958a970d43002403d41d58906087425341cd839a0754149469f807e0daa34cc04d01091a5e03e800b03b51a5652d868b8432144a344c21900f919e60208a7a8cef00ac5494673871a0e92337c501155515360f288728a1b0f8c38544738a0211ca23ac50108e913f627e850c89ff13fc2a6454b89fe152a1b7c35b06dd0da61ad836886db0d6c1b6426d84b209b21b5c35b06d518c63a0838d1031189631886248bd318c42f4463f8d3e18fa13ec69f04f918ae34f8678802b18ac00a46098c5618222fcc62b0bf1178631585e08bab18ac2ea45c98c56172230ec6a30c3917d635185f48ccf1a9c33946598d4e19da2f1c6ad0bc5195e33786b48c5319bc31443ad8d160eb232ac68b0cb1191634c86568c6f1a6431b45a58d4216920d3c6a1034d167e350859e8c871a8434446418d42199a26bc69709ad18fe34a84d6875b19541d6438b8c860e2a31ec6410715187631f838a8bf719141c545a58c7a0e2a13ec61d04f9069e2fd81a6802b169400a45a18b4200522cfc59f0029144e1cc8a5e8a0b141428945918b22182a2dfc3b30b7d29462828a808e1f141453f45578a0a1c3a0d5c50903550b16283855684c7098c16245598a0e156228ac5050a29143e282850e8abb141c2ae409984ce026213ac26104e911fe284847e88f7142423d447d8a122942132c50908f905de1328176949f142c52743c98a160f221e5c50b07950f3e28583ce8cd71a2c3354a9381ee0244549807695d7011c01881d115d30df40344ae5804a00e402c85b50b592b7e06681d500c92b6e1e1838b06d618fc35186348ba3089c2e84ad9844e0a4a346c66f0d192b5e24481f7154d16d635185b515a52b460218ad095a707dc0394ad1808a0a4a567c64b159b1a8c2da81f700e92a2e2d98a1494cf120c2534a33853e299a50ac1f700ed01b6013806c941b031432980590b6318ac2d845bd8b7a18ac32983a4940b192c349807080df01c42da86a30b5a01b60628058802f01b400b806e92c714cc201419b807628120cac03b06a9006e0cd801b032923c60258231010d23be0a082928ebb003c070474191e20e541cb8a248bb31a8c2ec465d9516197233fc1450cfd1c8e2d686938d4616d2342c02706a919fe0738627803a0212308c5330931175e1dd809c8b27083c3ae432188be0662161c26306420b0a1aac0c900b10cc61c183810a661a4a174c4450805092e2eb809d0d42172a071c0e30d0a038c1cc838d049623e4425838314a623ca125c2e901c60e541c6824b024204f4099893503ce228407e838115a5092e071838d04960bb60878113113d092e57080e3071a0e0c1aa80e3071a079c1ca824b142e2284511853315c9092e0718331071a079c1208627114a01d42dd866f0c2218a4124824b042a06dc0de808b1342005c00f859305d9189e07182e906620e3439181e704820e0c313838d0a5a14cc48a8a1e8c4f2b9424c867f0d061a8c345860f0c4e09241258215036e06f404588ef10ed0cc657080e3071a0e0c1988355900e20c452988368663038c1c6839507060d5407182e90e460e340f383310b261d0448a8a308e83038c1c68ae51145164e1c685930a6628a2391c383071a0e5c5678a2e8d27258c24c4685871a27a2174c0e3071a0ba44f446738d26135a300ca1501c1164e1c68a1885d3038c1ca838d07060ba41aaca171142294c51142e981c60e641c6838305d2212c4798a5311f10ba6071838d14660cbc3a080e3071a28cc1c1820105d204840a283550a66126433e86850d4219bc2eb85bb0c010d5644f8a0d12650ba6071838d1466080456b832f0482083c174859306aa14fc3a2852d0a66287a2c9c11f0e36164c39145e78ce6179a174c38d072e28cc5688acd05d12b5e084810d113d2b461c18acf943a294c4534a33870625ac4b28a5310d5285600781de8e8322940ff8adf0b7619bc3088249042a02240908145141a24e2174c32f071a0e0c10087410242051450a852d09321a0c342868b0cde189c2dd8adf10ba03cc1744a159152283449e474184020cbc1208397071a0e0c044841f042a1d0429684990cfe1a8c306474186aa1d045194a0d81e60e040ff8ad115bd180656f885d01e618024f3c3bb0801279620089e392c2192a4efc67f0d46192a071c0e313c1276e221810b15b5257e35185b512b7043c03a45cd8d461732071ca0f01c614cc50049518b7217bc0aa492d818602722e7c6990b9d249604880e080bb0314013805c8583098c16045eb8bae1a842f545f38c5617ca48ac13d15e123c640c89ff073627e240cc391071e28323a0c4ab041e1d02071c0e31032276a414c1eb0931206640c80e3105123b62aa841e918f153c25948299122043c41448c1854e0d4a417c42b080520b61c18aec8cc31a2c33083bb080920ae10a81da90530e0c4fe834f1121206610081ff11310ba615a82e8829f18ac2de40e387060e4c575882d01c623b446f84990cfa1a842eb8393071e23a40a788c7026e230407c8393071e23a409b88c102420e04567415381fa01d20a7c105065e19fc35185ed0242)) (q (ReplayFast.packedGroup 6 0x26420e2c3090486067c0e246a98d521c1438383d70e111c161ed83d90f051aa63bf870507c61e0203fc39300fd020601f83990101193e21783a9871e0ea227ec4e709f9169e2d386a88a1b0e4c46a44938072016a248c70d0922124c1ec83d50f11124e3c383df0f1512461f0850d07b61e12247c99f134a2ec44a48443091e2ae43278490891f26944cf8bb11292110c3278493134e123c4d588790972131425e84c9135e26b44c6854f083e12cc0908215045e234c0fb8393165601fa5d8c9a5133e10ec5d889a510f217fc349864b1356267c1c083eb07e20e9c4d3891d098a12f409b89af15e226b25d8c9a510f22b9e1dd8bf095ab120c1c885a4959f13241d3448f90f22694088848e959b153c56a448f935621e4567848f084a26ac43c899f159a26bc57384b9097a13244d6898d0a9e12cc10a822f11a612240fb83930d2e01d2573c3ab133d2b36566855f08ad2b3624789ab133e113c4d784c515ce12464d58acd10f1123e21289ab10f226944cf89a7071e0fac327848f08062a74248464f90f204444d24493934a0fac4cf887913560e3c2478403179212460388075000e124c2488bb1074d123e32d86650c0e053c327807100ea0e9c003848f0b492fd610184bf09312fce090841c97e304442ff8a7708012fbe32583a497db0fac1c7861c97d700fc1b64be988760e8a55fcabf00ed2f9e09b841c97cb07dc5404be3932e19e6019837d0cf12c6e1f88b1a97c30eec58a4bdf8106089c52c4bdd95360e9a2e3c5bb0b8e01cc000807a97b712240ef4a8f8c961a4c2ffc02b022201c20e2c29b0389070e0d181c284ff1574162827f09b22a3a132c1b104c906b60118ac1035a0a4a0e2c1c5067317fc19c4bd9846604ec0444a838436077238aca830e2a0d922abc59b0b3213ac2ab45898a42162429e4bd7809a021a2a5c5190a95156e26c84dd08260f2c145855a97ab13243394bd387260e945d9807c97a314842ad482f87d620ba5e7c02d040e01ca5e6c00100e128160858a05175d130622084c107412f2e2d2867d093106960b781a503b52d2e5a5864a97932a6c5d74bc7829e2ad25e2c0251787042c0384bc18b5e06525dbc025176d2efe5d583a2977b16bc0364bbb805603dc04880710b6616dc31985cf06d60f441ec809c976f01cc3498bb70c960e8a5dbc03b0b6616dc31985af176d28360138a0c9773031404e4bb780b20f641b54bb586a2095a5d9c5c90ca52ec62d28648802b02441f88014975f110c1d145f98bf21a1a5d6c64907412eae2d8865282ff05b40bf46378c6e19325d4c9e3080d2e9e3398ba5953601ca5d1c3f10c392e8609e881886ab009c1aa4b9f80162e2a5ceca5b17252e6e2e48646861f0f0c2074225861e089259cc39716712e6656c8147828e02125cbc1ad02ed2e5624485a4972700fc1cc807a8c7b18dc31e45ed953217b25c8c5c9169d2e3e244861c971b103c1e08374971712240f581da971312240ed4679808e19e25c3c00f03b529d61cf8a74970b14ac22284069707296c5c044fd853213f25c0c2230a252dfe09080dc96c7027400480588cab02445b146398caa18e25bec3af077d2dee1e0854f08452de604885d696ef181c1c54b0b9616295428946698bb219a21e8c3d106d511760d7845d02ed19e61ba867906ed2dd61e1875496e702d41e74a6d890629b2588ca57162113ce279846a96e30fd45b7c39b0b492b660428ad9010d2db62ea866495df01045774ad9864a2b625b5c031008229925b4c3b307992d9e0908084964310b45904b6580120272312c1210d3116b601285ad0329135e15b862509ad2d8e09283f501b92d8624581da96bf0124025829291df050c4774b5d8a4a03aa2f5c3f1024603742f581508b8b0fc409185c501b92d6e00f81988c37186c2fe81c496b3153c22b4b57811a24b61dd892c96ab00c40334b5380a20a4a5a7c39d169d2d46048809c969f04a403d40f1807e0e6409180f114bb01ec52e8070969b023407545ad8b5a2d2e3498ab086ab16bc1aa45a18b4616825a4c5430b71176e2e785da968f07ec03942c38a460b0a5a2c13d15c12d0e4788aad15c12d0610c85130b821a4c0f48afa967f18dc32f4b3d87860daa585c48b02da2c2a59dc1fb02222cba59cc48b0c392cce1ce8b328e4700840cb419b83f606f4391819a8b870db42e18512966f1a4c59ac1e900e52a5607b8a9480df00ec012811100dd1c8e3918ac8966704ac03d46958d2a16ca334c669081d2c760198b1c9663073403246978b7616cc2d18a5b0d2d2cbe016816d00ee29845384b2d8d162cae2e0869300e92ca62d98076964f116c1324b25810a01241494b238bba0e2a590c3eb080129660668a58962b0fac58a4b1f829e01c2335c40f0cd618e2358c5e70d6213fa58ec37d008e019a58dc09101f60372059c0af0166008a2e2c5dd0b8a01ea58cc52b098e127258bc16d03b52c562138400962714ac2638498950b2a141ba4015891205b400a8646961f2c3c0ed4b118cb61002568cad100c92c3e3048646961b0d440b34b0b8446076a1b7c4b7084211b41e0836e961305cc0114b0786a2133412a4b0589322c0e1c4840288cf119c23484e49603153c2cc4aff8aa22bf606581cc95d300cc0238ae895f7044403a4af984fa1aba57bc3bb080d2bd61f8892495df00c45774af38072) (ReplayFast.packedGroup 6 0x28aa633cc670b75323e19a8154991b05d40114c878722321a4ccc1fb1331322e0058b889913031407d809c990f120c2524c85879a108a641c43b18e22eb625e83911759320631b875c98ff277c1d04c7d840214cc24e4c7b8436122c0b68b0e955b192c35241ad97ae1a6409d8aad035a06c42df837a988b00c40668c448b4b120c1cb85a49647120c1cb861c865f0cbc0618b22863b0c742ae4c7987e22e3a63bc2151715317e0fa8c5e905312244144199836e066263ac43b075531ce2d18b16960b120c24c466f840214cc0868b048ccf199c33d866e98630fac6184c7187e22b52637c2dd053131b6147828101a131ae0e981cb052531a624481f1162d319e3468c5a87170fc4080838a93ab12f44ea4c658986292a11bc31f046d316e2458c5a82930524119874098c708043084627828a189c0754c5f8a5a1262614c5bf004529ae0f58a6a838730a40e145f987e2317a0bfc48902fe17e424d465d82aa19742034c618436129a62fc0f50801317604a80ea989331243244b23820a0552092c12507ea103a077c3f5164603ba62dc21b09491c8e02080311581006600c872298b3042408a8964828f01240a34c5787e203fc2014c55809a1a6409c8ad898a71424285804d06f5254e088810f12a531460f78996989f08ac09d8082974b2e941d2497f885211044bf4c4d822225ca625c50906f52d860b68b609643042c5904c4987ea16925b7c3eb09162dba5f5c1cf17d52e661f883eb126928e60208b98886f10dc2268a38988f05140424c4583a60192621c64b075109d627b8274988318243294c3f97ba01c261ec073072216f261dc13d01112fae137801a964b2ab45924b2f8a1602d4149476b869a094a2e2c0f50b8917ae07a85ea89e303fc278436b872a0daa335c3990cd50b4e3b582d28e130e345d7455381ee1c22260c3910981139e0f48b2e83ab12fc0ea42998532139a1c2c44f0aa5004e009838495270e6454941538412054a382c2030e090eb61ae83ac8d5b07ac356451f861a147a189c39917d509de1898276987304dc5784af581f62bd22dfc50b0b7d14462768510986f0d1412b4afd88921e2a2c6c4bf0949116e1f5840e86db116c23e40e58b461632022c38d06d9010e08b82b9026a039200bc01700ce2bf40344017808a010c52c81cd002d30d609b811701cd30ce332814f0bfd30c621983c3072a103a532c03114c930be3258c2d87262fa2608c44918212e7e3248a5b0c96180c10c8b9f0d11263e5c7864a8d4b0e3c21483a28cab0e3c4c745378b521a9429b40ef81de19522d8cab50b6217545b14b5181de2d42603c391097a0e925e3c1f7176f0e345db45b587220e942da864a977b0d6c1f583950b492cf601d875c96132ef42db405d97560172548c43b0bfe04441dd8bc68bbf04a41ce842d07d6177a30ac393175d139e273861509f92a1e0288b088ebb0e5459e458d8b7601ca273c4e704d90aa62c682a9150d143e275850e864f0c9c2ae451f8ac6146628c84fe89f30c7c1314015805e00520ecca7914ae07740ec83890eb913c61f88c07152201d213bc51f09fd063615084f9031a09da152c4f105490ce604880a0837f0a6c19c81be854b0a9428a4c2b93be1262614c6ab0bf92cb60f48b2c984f130c1d54c25820601d211ec1b10479154e2a9813f083d177e2ef840e85570aac1494c2388e61922187c3eb061d30860858074832700c413781d30325307e123829b049130760158b34983707fc08a8074983310ec1d34b4782da29c259bc02d168d037659b864a8127024c05280dc982f110c1d34c158ca617cc609c10714c52a0e2458a82854708641234273854609ca608c0c302a1303e1178814981b0eec1f240e187e203824f1c9e30805302e1178bd698132d2c1d5401f803e23f41bb468f8c121a3a53ec04706ed19c622d847a8bbf19c42e4807a86ab0d54326438794fa01d21c2c38500220e1c07082b50bbe168c0ef40e1856a04040704c0781fe0372602c403180729dc03a4c0197ba17fa1d4c4290751035e1d280d707552ffe019836488eb116423a42f985f214fa5fec04d08ee0dda5c8c391097a0e9a239c39908e517761c883a4871712240fa82b5071617ec2ee85a301c2003c5ed466b952600fc5c8863a86d700ec1e1866b06d52fce1f880f501b92e360f584c909120e9c4ef8496969f111c1d1469f87d6190452d842d169e04a401b8b8c88e718cc52d803f0d3e01ec1e08bf2834b0694239436d80760db25fdc20300e52fe6099869897ef02b45574bbf88062c7e58f866496a704f434c4225844a077a027c04f16a52ec60158071153619ca0fcc26b03f21c5a351c0fd0d452d6e3ad83e10ea12a7654e8070965701341ba4ab980720e4c02ccbbf00b12a862248150935f0e4426183a4935b009455049ab871a269622483a2931f10dc1d1498d96b601924c2c3c111a70e6434f478b87260e8a3c4c20500ed1e1e27a853c8f0b0ddc1e6476b85be0b8c16b876a8e331c64169871705921c6a169c719059a0b4c39d473f83ee07cc4f84739871e10bc1d14709812200ac38480e08e331c6439c82db0e7d1e0e1c9807c8b570e4c01c85ab00f91a8e52b8a5b073a1a8a3c0c03f17a51dfe05880228e1b066426d82748e131774383c5b900ed1c1610482071309090e12189b3040a263a121c1ff03f6))) (q (q (ReplayFast.packedGroup 6 0x3945b58c0f06fa2842077c0d1181e22f4077815901a2303c3b3898281df146c068c0ef18a61f5c07787fb035a12f4241835b01a22d1407787f50a6e193a0d6c7e501dd03460778285052203940688aee81df03bc0acc0e515de032c0d68041188a313c0e8803116d6303c03085d1044e05cc338847b15861c32077c15910de03bc0ac88ba81df05640778041049a2c5a077c35b064212f424180e500820e440ac8aef01761eb43d884490742192c32886490c9a180c591868d0c66191440a8215190e129c23780ef116a311c4318c71115903be28e835b090603bc1e183f30eba15241f2800b077a07845c4863f03ea188415b432182b2228a0c9c321171105660c9898119c205620c9c19302b212f4020824d06d225ec51c8041102a08540728c47005607dc48b80f7193e2b5c664895486d307dc1fb8972832733140acc04102b20934620415982b2010412680e512d228842458c471472205449b8103042a00ac51481f7142a327c2dd89e90b46082c64d819282b301044b4815903ee28a20acc433184a122c2dd85b302b2168c31981210eba020c005882a82b3122c1e183970b7616cc2d186330c821d741b48411001612840ed40e5981e056407287fc8a6f192c5f687ec81cb05643d981590f9200b40ac881519b2085407241598082093429b8159181e19e450845378a6e303c0ac88bc8a6f14dc0208b61181e0d9c5a2863102b219a44d189a9123e10bc1e18b670ca919a6015804116c2303c5a281590cd2250c0f780f700ee16ec2d985a314ae1cdc041821518d2291a39bcb45181e048458d8a368cd305640208b6103de19a45b38a808cd3303c4a2465587ea19a454a453782b2303c29b89a30ece252a29bc1590a6e00b40208c0f0e6e25f46238815010a246410a812101ee195239bc1030e6e1d9e55886930c9626aa39bc02d0082303c5128c47102a021449d8215024219560f780770cee16ec1c48c728a6f056429b8c0f130514de28d8ab10d26192c32a451b981e28aa1fbc11115f609463cf85b882b301040ac824d80662b020e2c02d0f1105660ac8b1717c600b44a48b4500822d8433c8a0918a224bc2458a8101ee048403b80830b760854639416782422a020acc949168a0d6c1cb8159133e269c2178b61074624742458c4882b305640208949189e2d14607803316c2059c0418215044e2964032824d02c203b40e281ef11750716017839706b60714530816d161d0716530886282cf010462781391662033456c4159929219e45b08159132e247443c899f01ee12f45d8415992922d8433c8b4502b22c5c6208a09125e081c01684bd0c9e03dc54d415986b6056425e8b2882b30d6c0208949189e00cc6078b450cf218c45948159010608541138a5900ca09340b384250742192c3018c6882b325240198b6106b62ca433c8041189e2d140a58c0f00a6048409c8b73039a2cc452c8cdf02b2056c11384cf04a2157c0f18211058e120c01781c50fe622d43f8894101ee19dc5538abf0a360fdc1f8846308c214da0e2c42f07861dbc39b81c50ecd2d860208cdc9653120c4a48b45114628840fb802d16e224dc5ef8b2913d12c5e33c889692932d8445d8b1717c62c5c1cb8949133e2c5e0f78b16988319e44fd4b17962e2d8445d4b17962e31041c88949934a2522620cb61162e2604016839117e733540394b1796c228a2072c48b01ca2c5a5b0cb6103e207dc43c4b6196c221e44cf802b18792d860208087042a2fcc1c884bd18822d844374c41897a0e440168ba497e7228c0168bf296c311245b08c4107412f7e1a28041189e04cc5ef8cb099bf01046278a59044e337a670c391134933563498cd4934b2d2c4d24ca793be329a3cfc60717c11e763cf879d0525330e22683a0961f22d458788bc924f03dc493450582221412658c133198501860308cb099bf0104041815904a92c3e2458b0e864305ac1904cdd8266021266dc0eb01ce045c1604cd983de1f22530c07714c22d825f9ca2912d2267c0818a1514c231a221bc443086d27b62228a1693230b7439346d997ba01ca350c1f70d41037e36986d10ada1b6206dc0db01be003c1c481de8d4307cc4c841cf811a30d20e4c1cf03920a4a04dc1230d422fca02ac17d0012015404d4505821e27b2154c505055205a266bc215162d335632589a4932307bc4c84cd382462fca668c1291725333e15780d0999708a46654257868e095a666c1211725332e1168292869b0d3412a4cc988be2faa663c1f71879094e1a38252998b2d2c6034cc3822e0582660c11d02d103f608a80fd12652ca65108a1916de04545944b0f87ea2c3a5f5c20b17d52b0e1a28ac2897714ac25d4cbf842a1a5a65ec607080932ee08789f49973141c25a4cb787120ffa65ac52d0de932ce2628cae960b111c26283a0897712ec5824ca1868a328254dca9b00ed32c65608a58995f0e4c5d24cad8a4e32ae2a285989953120c25e8498994f120c25e8496994b088c34bc69700e5322e03985bb0b66168c52d8c8b00f902060908080994729645684ca18416095a64fc2b501fa07645944c9d82160ba629582e8987b12f461e4b7181ee2dc459441ad808231140188b4518a61c8c0d64125873604925a1c041188a2d0a64dc16b03b532660888c978a562afa64ac9331502285a649c9fb12d216b441a4c91897e) (ReplayFast.packedGroup 6 0xb7413640b7816e1dfa3c2c3af0f092bbe1a8872c95b3120c113464789160e5c32345eb812217aa56bc223005a07bc34b4ad587e22b9a560c13310311296244846d072212f42524abd804a2ae63c48ab38b6e2ab62e78a6181222982354c37f0d51263e0908be48d4b1a941f5898e82d30bec0b4467b88b2196633d865908c92a7652a87828fc300ac50387e88cab19543f0471987261c624efc02b174d1cd64ef8ace8e67111c4eb473183e222ea1fdc7310e660fec39a4a9b898e13144df4173806205ca54bc0fb10ad08ee0f5823a950300ac54041cb83d208ea0b9c1cb02e52a265448a9710c6042c48b4a97951203d407f886e950b012c0424a81822217fc5a480a28107010404141e793e2079c4444a77885e2af2493c9b1022a040442b4235810a08d23e4c1f3193d05ce0b981968c3318643e48111124d1f2630c87c88f5f27c43d789e88c33043c07c861894e712f451e4727841214cc393437186e20f32530c02707763222523c04100c928e61f88a9708522c42513c38115cd2836295882e93cf00ec50645df873a177a4a8cbc502162542246c393173e2b3a155c3930246171403d80110b82296c324848c80cf0104478806700d20c9405482aa93ab2e4c469840b074526ce3498716935f335c25949ad88862ea45d7494b8d32021402483ce89bf136426f456d92c22a642b64227872a089a4a1c55704a90dce2df802306e602dc1e740d580a60352439c207153d1db625984af036211fa39ec65117d11cee3498aac8c5f2b545d644fd967e2f82173c09107e2009c4a140e181c2172a172cca717210b8e08385b080b300ec02c42e18466022a16dc5b70b5e173c4a542a185420b6c17382e30ed90b6e150874505ca1cea150c2df05c20b6c39e426184c20a841494337866e18bc27e423b90e608ea4d5c02914e526a6019837d008e01aa4d3c1bd091d21e60f98878934b1324648499f899231924ccc4c913a925fe221897e932f314c62a497d86b62ce20eac39f03a907960f28b468cf3175c33c40b181622da24bdc04f1565252e0138b62929316dc2d785cf16ca015a4a2c0c307d1250e1dd869f16da322234fc43b13cd177e34f85df0b662f324a0c0270876031455c45c3807e153c25984af042a11b42e14637872618da3fac42f0fe9247e25e8c868b1b120c1cd858c8b4b0d6c2d2491d8d26192c63a49198d2630ba43cc1f703d226ca2e8c5d106e921665428bfe80b30e3402c45b1804e10ec06285b09057138c235481f89062fd240ac4e309b60efa0b1c1f71949034e0b180d302c9201610189988ffb0444602470583ee0fda121c705048509462ff811104a11fd664083a281bb00ac06e83a68c6f10bc1d1863715251fce070865a8fe308bc58344b1896e12c42a784d48fdb0acc54147e98406086464547d7823e03a22d8c3bb0b611e560208c4686db011c1bb836d00d117862f086468efb311c0a28627009608dc0444777890612fc631472f828a107a396c44f16011cae0f480748e332e7c1d2466f8886132460b864b12c22a643374667840630842dd85b9154a181c58983891939034e15380d28b0303fc576457b87222fa22b6cb03093515ae0f28c7a8acb13bc5be45018ae631ba16cc50108b2199a169c0ff16590b4638c82d305a21cac165872c85a30b64168872e815702ac2b287730ada1e522b2c56b0b021df2055c57d0af615943bb40a9815202ac04247c9911a03ec42c47af898a27d2192c087064a02123cfc79f189a21ba3cfc107020622b23c4c0ff00e11dbe2228c8e8c130ecc05880988c0307a461045e18bc218243004737805a32ba253c1f7094d1c5e0fb86b48e1b01341bb46c7935e130c3258ba50c061af60028a708d0b2ecc5c045ab8432015601380c50b55002e0058054876f0edc31f46758712101216ac2d517b516862d08bda8c3b07dc5c4448d92c20e4c22180f507e2305c30e848d080519c65ce85b28cd319245f446558fd22a443d7463d86fe1b1a312c02b15390d561c6803b06aa2eba2ebc0410499038652b80e08ba3007c61445a9801a2b5229bc67d0cb6125c200851d88be0ed41b240ef821a03ba216c4690e21092e14280d1049610b428e8cc510091476216824b07220a1466280c1004e112403683a30012192c2e68893020e175a216c0d1085a092c662880c885b092c6628449085a041c456442d9722194c2f980c10a35092e0688835050a27ec01380c10a6e227c083842d07761a64090814510ba02441258b1a885b227c083848301a22284216851c8a6f030408185370d32034406781450a93046436145378182034406784530d9210cc21f8a168a3b0e6c1f580cf08a61af45bb8be08a3718940a844f7943e10b451340198032039a260caa50ca2306225dca77080d129e0128c3c8943000403b41ab835619c447e819688df2fb46214285850a11bc451447b828a022a237c28506ce03446494411807603144d643f3828a1072142c0d1050a0fcc406803b072e1a142d7864d175e22b21f9c28510dd0ef62d4867508c90a1614280d1077a207c0158cc6877b0094663898086d313044ef84ba80db01b45d58c06864303444064285872e269213cc2b301d509ce15981211699089e1ad83eb03c318f459e41ad8df209cc38b4159822603be299840681cb13dc13c40d1981e03443fe80ef01a2)) (q (ReplayFast.packedGroup 6 0x22f43238850817f0d6c0cb80bf115a110c11288bd172219245b788b4844b065c4568443017e22f445a83eb050a2224613897d0c9502fe1c6835b032e22b405f88bd101a2ebc245864b17461e5443140bf832e0d54456405b88920e341d1864b12c203bc3268645020e030c5c2846305320fa202cc19700b222ec45680bf00b619ac45a405b80b6085e10b8215159a115c6118c2c842f137c289405b807e110c106823b0dca30b4229845700b62c5a05fc059032e22ec4568217007e0aac05f8c2d02da07c42448b170c9604842e6860303be0acc12e42178a2221f2063c4c50a5630ac60b40bf9616219a02dc6490a9e04843198985084501661c68197117622b4221848f0f621eb44288059101a034410b888680b321443d8844306b600ec38485f50052192c324864d110e016430186330b5e0a1406380bf008a016c0d1822484bb0974075466f811a093a10bc66f042d0976046802f049d085e1c6835b09922b3c10b864a844b0974112417d871a05f43c544d7871a0d6c1f58b9b19a1118e22183bb01862ad42ea809e842f180c54c81fd02da1224535882918d22e3c5ed8ba308c2118c294821707da135a32cc21b1715191e3428bae8c7b09ac04f463988ba008a2fac709175626aa2f3c3931801065e0cb895c898310ec60042578416095a0cbc4c1032e034443788cb12e62a3c61645c58416094a2e1c38d1601169e2178a9e8b130e340398a9f0b661094239455b898a156a072c6d701ca1b322adc441187d0dbe090821506dd13064a7886f03d213044ef455983d21b1a2aac54f08a514d626481e913bd14864bf897885b31a4c30186bc8303085425c8bd282fb09ac017816d03ea0d6c32586490bea2e3c0c0863302fa0fbc1f6846305b20c4a288cb811766301a27dc489071a0d6c1d1864b0c92180c5c78bed14b618cc0ef83ef1726234c05385e689df192c4b0869e89d7188c4f844e58d16137e52d8649185913062648980894b1304308449389922e3c5f7446b80260e2a0cbc1971039119e32f85cf013d11662848cb8883b2d6421141a588b219640d2422582da07c4244822518d10f9621d80c500b10efe08a896285ab14cc24c833118fd0606244816d153217d4301849b05aa060212fc121028a2c6c48b407b80720e4c324864d14b616bc03e807b09262bcc110821f014a28ca0cbc053019e031431e4175832e006c0ba84fb09c9097612e825f0b3d06ce600838117e1028e1da8bfe813f028c001809e81e300fc1cc85c5000603c20d7c1af0366008a1d8c02b01ee01da1bbc35b07d62b6a1b6c7610b390d5e10a8780866f01345eb8215094a0dea180c37d16550b7616e830086471544259431f8212082403a430189d206b42d3853485eb26644e942e78436088c46b42bd899a2bba150c35b0c8d0a36023837484f703ec17340618732170a005c0010015017e02f806084cf00ac64c424f820e24b2125c14b0495071e27585210a7907060e3827b038106b614a877e83530e642a6419189920c220c6c3f10b49062e14a8336831307a4385868882ff07343b5415f83120644011415d85060d5a0adc63907c9032e42e80fb113d025e32a81cc80d3032c05d8b450066007417a815d02b6057c22780690352025c1b283b106b220543c383bf09f613bc04c80e906460ae418f84230f0a11f4259855b14ca093c0bf86a10e62123a0bfc71913ea0a8438d89910359025e019801d00d206dc0c68511012e026430484dd09c6108c2c4855506460c0422f806908d629940c582d106d9025e22f828d04ce03a404b82bd06460ae42338211091e0ddc44788bb117e00bc0f6852d02fd0dde29f86a10e3228fc65d8a4d0e4e27d21b6c9f11362223c4718b1113e50bd600e803305ea04fc476841d01620ddc034836d06ca205423e42f58836099c00e80cb019a00cc034897b18d602c45f3809909ba138c1d8846b06c906a6133801d01960334019806905ea06a42118a7d016106a60658267019a00cc00e806905ea113c283841314b2005c63581a909621d242ac84df06c91d2620e8423089e0d642ac43d78e961d241eb874c8d3f0fc407d869e88ff045c33f43e3822e04dc074410587c6041423f4953986610123f4c22d1599156e2ad84d509651d0e54c8961088214ac65b8b128e6b03dc54b888287c7254c23f811310d90f7e31188ca87bb0f741ef83e30ea5186e0fb896a88ff11fc0818107111911fe4a9886886370df423f431986360c6404445bd852a05ec3bf43098b7a01d214dcb5f011506c628481b10525067e184819f0536186a2a6c20304321fa424480050002076c52a8688839708ec0e5854d10f51c663a187188333110439a8b1882d705ac0cc46d987261b622b9c78d0f1e15cc3b8476397ba2cda3b0c4a90b2d1d7e264820317491d1e1c7842f03ee2a7a07bc11101ee24fa3a2c1f7195d1d0e3a387450ac21d0a3a3c5690ac61d7a38cc7630e8e15cc3b0462389921c622f3c311056e04b42f38622962f0e4c03d8bb30c292c2e11181f116152a76241839303ee088c34b800500022a745c44b11840629b433e868714b6053c53a800117f52c3e2148c0093cb27945674479967a2cfc58a405180a211e41bb4b0398ce2cd2580c43b153d184624481f50c2101b601c806c94d30d1c2ca46bd83d21af459a425984b20c2c534877f89d2) (ReplayFast.packedGroup 6 0x154a022c13f11d900a627e8a92803300640148bc700c228ea014c01902721c5c1c6819b0746109402280290b661a4c23983e5107d01160cd838d0746011421d81228337192c09c89b30031011601480450d26192c33981390992208a09cc0291081011602280190d6a07dc00c40458052006460e88248053011400c83670272066c08181970e7e00a435a418183a22b0a02dcbc9063d01160cd81390302006439f8075005316cc52d8513042a1a4c325802900b60744022838d0c6e2c1433983a30972109412a835108e6291209cc19b007e0604014813900b5066e02d805300322a44091418186ce065c00c8045005607dc26b413983a2082c61b81811585016e02d8139003204444e541898b9e09a404f4139827207ec00c4139808a097400c405b808a14d400c404580b60344022801902720064486802b00e22e0c2d9405b80b6274a09cc111147503ce08a89b080b7011400c838d0ab1011602d8019008a0444520404586ce0064022805b0206065c014850503a22b0c10a820b186e12e4339864914b6144c079405b80b6006401580710d26192c520804501a230b4488405b8052011406881d100320e341b3805b032e04e40c489f100562ec403884b90d26192c5a781f3064106260148357194104e60148019071a00ac3128bb1085e111c25c890b122632845838c3913e208543e488c480c32a4400c404593a601140308a4a81e71fe40818111032e240c3f78b4280c31fe400c8029071a0d9c0158a3b0ff624345028b43032d016e3b38018808b00fc00c838d031100de087830880330d9c00c814b00b500660228037117611fc00c8673043e12e42628061185a22ca022c037008a11fc1b38197116a2e84428401993ce0062053c4c5117d00de31b847f008a03cc01b8aab10a100660cd88bb005201141b38197071a006401f813903a2088405388b309122c14262864b17a62a6410a8ac318be2232053c38d00520d9c0cb80451176006401f813903a2066c110829d048230b421d86510c92195c52d86330a262e4c469821502420c5405383c10a062b0c211853f0a8a14940e084c50a561b74376858504b6067a0e0c8bb005201141208179071a0d6c4fa853307161b740e0812d0bc617f214ec8ab117213145e984a5042a2b0c4f74221808a11fc1b38197099a2c1c10a851314b61924030821f985a22aa09cc019033622ec1b38197071a0d6c3cd8799101213ec244843b185a192c32886491746195c52d8633081620042898b9311a6204409b821f04420f0405384c50a56108c09685450bca160c2c2829d04f900660cd88bb008a1954014847f06ce065c1c6835b0b120d5406881d10272122421d83a30c96258454c8ba3108604dc61c85a7077613142958407092a1264076845f03c600621aac7ff1742202a0cdc8bb005211fc1b38197071a0d6c31b86a50b1104e642787ab1685011609c88ad110e00a445d847f093e05e4022413986aa11fc1b381970052170c09c87cd0f4221145a18802827313240148367032e11fc2c4838d06b60e943258a990a2204e424481eb08de2c4c5d1819b109d04e60208ae116c223c45ec8c45027231e43ce451189920e9432585110ffd170e23f8367032e00a43fc8853101e1ed45a145a790aa1edc5a145898f521e9c2c44511953212240f58511162624544084589909a2d0c404447f88fe22f2288c80917da202a15dc117057603a223fc367032e11fc4288511117511fe1c6835b117622b425e83a51906192c3248863153218445b7888f08fe22d21abcac309720d5a26fc48b18c112d61dd89448817113c23943e5871a170431a864b13a90ca6325869314bd0c863fc838d00e62a7c2c485b3084a296c319851317260c4c46982150242102c2368a490fee169c25a42e18aae2ed202cc32905c100a626f8059091e00a41f288ac81f3024407c80a08337215461c884282fb11443784059891e016426f88ba80b3066c26f832106ce137c02c814b071a0d6c3d68851115a10ec616864b03e22c2c2448ba302f9137e24781ef033600b42ee85c309be162451a45dd8b862edc09145a7960e2bfc586450181ee30fa27dc637101513be54785dc89af0e345f944638a6619d452942ab953225842998c63022619d20cdc463033607ee54889ca8337118c155848f03f6066c016838d06ce135c26f8a9f087611240cb8b451469135e1c68a9f087620f2155c4630556135a272c02b0ebd135e1c684d7005a07ec580890089bf0e342d344d795222342231c2ab110e0d9c02c8851091e22b41c6843b0746192432686410b5e26ac4068b4515c222d4090830e87f31314661436f81fe156a155c35506de272c155848e87d30acc5a6436f95220d5644384e5115901f601f8a5b0c6601f41b78b9283331104567864b03321d0c22f80a285571a5459b429992322f3a12ec38d0323080c0c8423b87d610a44f183a882fb05b40be84fa842f110c0cb41a589de0e92091c90101a220f2079c38d0fe9036e09182b501e6036a05fc533196e318a022c04517a9016e02c8197017e22b40d2805b01a2214445d848909ae085c45a405b910e05e41c6835b175e192c54c88bb09922e3c41483f900b50696456819706aa2032022c4c90c96122454c8a6b105207ac29886490c66192c30181a5008908962808154817f02fc1c68197115a)))) (q (q (q (ReplayFast.packedGroup 6 0x97607f84f10006097214ec62310a90a5e10084c9022a294c136c383061103ee07d893883ab0eec5dd8bf080c3018444081d5022226fa0eac32900c2275c44089c503aa2d1446b89c7073e120c0fb802b05ce1a5a11cc349089e0a5a0eac9bf0f961f340ea80fd889e0df407e8051008a29620eacc3912420fc444081d506921cb429383bb12a507565a288d7136a0e641ad8c39124227141c589e880c3018445140fd8a9e011c227837d13520dd40288557078e0cfa030ca2d0652018407e8a2f168a0b6207ec06106522d1407e823911e60ca403080fd03aa09b407b82d30b76297a136c3490472080c22780750b762a943468555143907564f4810f01fa08e4101844f00ea16ec5528ab70d1a287425f821d103e075414e824884732d142a288fb047204441364297826e059608b816484db27a41a484bf168a1ee43dd8203089e10240a580750b7616cc2db85b9154a295c2e7881f14da149c29885290b3a0fec46183f100560eec0488b1b15ea2b9c050809d06220a5c1ec80bd025e0eb42f286170c7e118413643fb822e2f9c2b283fa8a8b044411c89e90692080c22780750b762a9434682d30a8a155640f8cad03a9151610180750b72181c2db85cf047227a41a4844f12760fc401583bb0122101404e852701761674019837d0e2a26a2169c5a307c60acc35642398406045403a85b90c0e0eec4d2846281fb2d1420780fd0222113c5a282d3047212fc2c242d3840601d41a485450b0908e608b82390b0a0b9c39440fd968a27a408a82030aaa01d2030ca190652153c227806101fa0d241aa872d0aae14ec38889a881fb27a40ff832900c2083c1be86e280c330e45a2806111f227f4169893880c330e4101806106921cb429380fd035224ac1f880ff00ea19842dc40fd968a23da030c20318722d144f480fd00c2239449580750b76168c2b08219105901864f48c3901fa080c5a2859511860fc403045958b0616260908af085b30b6447c45558aaa161651789ff035223ea2a2c5bb0d1a2a942d9881f0a4e16642a281d511ca063446145558b66296c2dd8aa50eee23e435389fc881f286c4df89f711e60e642aa42d9843a0e7c24581e905b21a5c2e0840e8b0719c403a457f938a00644de45718032261a289c0191375142625e85708653144c1948509110d15d600c887e8a1309444e544a18bb62a521bcc50906f10efe08a83eb0cf226d421383bf0cb61994319814f09421d722b9c3eb085207ea11dc019136226dc0798533047515c6360862e8adf31ac15841538d4616cc0a94569803221220f0c39503c1103e0008a74866f103c1e083368acf0064507455d843a1d92194c55d065222ec5488a3a891b12344674563891a23aa272c019112d02fe1dd80be89272dcc4a543298aba144c2498425065222b41c784c9084a2b3c32583eb0d762e3a194c38f06522b3a249c55d0a260ebc456838f099210a41f586c109250ebe1c784e4853b149c14e428d875e0a32151c1e905451266135899a83f7045424c41af86fa011c0198375159616fc0d781fb075e04d45ff41fb949e07ea2b0c9f708d624aa24ccc03077d0ae624c8890826b137441540e9826a0ae407445558aaa227a2aec5131432094445142d785fa0b5a2acca6116da2f822aac54d11e515461fb88f2892b12542a6453583fa080c43b4513939e290c5108513116a20fc53d86930c96132463a8a348a27288452180190a25148622e83728a27282445a8679121214461c9854c8a0b00cc023837d163a2fdc1ba4503923a29ea280c19f0a9a23a227ec1b715d113ee10187e087472a94414431d91421f7426b88f505bf289c2a6427f8abe1e3c13f82df0ac2182c3c6427f8abe1e4418e869d04fd0b7e2af82df04ff09fc1d14327843607a416c860c82770e045df40838aba0c9c09d8082886b182431c41c191061cd40e043dd87ba10d219ec1e907ed02ae055833d09f615fc2b7879689f70cf4055877b0ace1de2074c11701d113de2188451067912d621f84b484bf04f412f44398e1e10e226bc7231685067e1c6819e84b30a5412c449987ee27da24ac19f13f20e744724437822210da23fc19712ad0c9609e8c8483070104042832500620a0c14880a90166060c56840f390fe03cc4db444d81ee10de44980fb10b510d65ad870086570cac21a843713da259a158c04706ae014452c806a819b074c1378341019a0ac2205c78d08161e3a21cc6910902006a195c32b09ee25ba21bc4390856259221ac44d12fe10d44b844218de61bdc2b086f485bf1e443c785630ee10b5e16889e8859b16742aa859485970b2c16682df05ae1baa166c6df059a1b82165c6cf0d960b2c368440b8ac21e421f2c2ed13d10ee65488886809f014402743b7826a013a1d1c57307461e4c2be8774874715dc2ba85710ee50d5e2858c4a8203111c21d8a3e81fb27a407e8101113d0d562a7844f0b350cf605587130f1a15a43b8404f965e013c1ba432b886e148202ec05d07550c8e2af8450864300ac280431584f6218a14ec32b195509760048a5c82ff0c8c0bf425b818617aa110c02d17e5087e0ff8cae83f726a40eb828307950706422888510ae024451c41238122048a0cfc38f072623a20cdc22d0aa20cf44a1413f89c2026209cc3b9076d048e3f9869e8103085404084208203040442e4061856a) (ReplayFast.packedGroup 6 0xfdc64a40618006016426a807d01ba018404088f911e6230c10183f10b1219da040c03f073202041018a1b12720fc40ea4081810202aa06ec23900c102ae61c88f301ee1652040cc390b2a06a407d407d86ce103c0f48b410aa1018651181a911e900de095825c80530064500400380b2000c5a28679097200a44d8857f01022d144df8881138207d41df40298006083c5b080610c320474365400380b2134402c84d5000600a44d8865509722b2c254803701c600c4055807d10ae048c44140ab830e2ba203ec9b100fa23644e6892302a6272203ec8791362249c03a85bb0d262a9432583a90c22274201bc00306fa00a44d8803300b212e44df89c5110214cc0fb81150056256c55f85bb0b720e245528607093a1474202400383ce00a402c84d5136212e42bf80371872000c06e807d1106215c60c8533124e10ec1f889e280fb07dc00c89b1136e03cc055400380b2135401480370a9e30e4227857f1362235c4df89b507ca2204490803f0a660e640fb83f100fa16cc32d8077080a315c00183d10c6a107c2ec8b7e806f00a42bf8059097200dc02c80290972020600c8080806f26c44df89c51382220421381f7006d020611d89b88053079c01481d30102016432a84b909aa2b2c254819901c60184018817c833323840d9884682fb05f414e884d094a214a0bec17d09fa06620bec17d11fd074e0e981e789a201620e9c0810052016432a84d5159612a427580e300c200c4107837d15d2061c30c811d0e39061e0e9837d008e0dd42df835700a200cc1db818706ca0a341ac83cb0516336a071cacb008e0d5c1be837500a200cc0d78213089e30e41e3841f023a0e1419f82b104c2099c16882c306d902fe13385968103016426889e900520df4023803300b2195425c805106ea13541ab82ed0102229450d825114460f1c61c8385006204741588261042607e44d040818102228a018c37d008e0dd41e383850061020610082ed06fa00cc03a85bb0b722a9430381e7143100de529838903f500a602c84d100b212e401b8029010215a2055c53308760872040c0191126222c44c8c2d0876192c4b08a99017d01f652d86330626234c23683c1010212c2014c037114a27a401b82ed1122212c02c84b9006e27a407184d5113e00a4450844f1872153c42e83f10a6600fc03e865b080a100c1e8863b083e1724666403780b212e407181e9043e006401b88df005602aa01bc4b9006d087e20789e903d2016426a84b9022a01d42d985b90c66181c10f83bb08c5087e47c89fd0b2a2a4c51141e7822a31f428e846283330a5c60d85bb0d262adc32583a90546242a0bec64f12be192a06ec38d0a1902ae1c9875f043d00c60238357006215ba041c02309c605da030c1eb10f2079a02cc05913a6016403080ab0cf2020c45d84cb121a0e4c22380dc8157020c02c8566810728a402cc06100b2020c29589ca810701842af81990106131437a853f02fa02ac574417d80b2144c041c9c300b3066401980610abe131c02c80830a4e14ac155823d008e0df4223817d0de108f6030855f098e111c11e8b4508a209fc205850709ad08f600c82d282fb157c228842108260dd2041c0610abe0664041817d15d202ac16a417d80c2157c02c84c7088e05f400c856281570df402380ab17fe11a40c383750a7a16fc304852307c502ae27a83590a79020e03084c70abe14fc0f5859280b3018402c852b1431016611e8061098e157c16a850f03d60aa40208b45086211443ac82f905f613dc055805901050aa6154806085ab131c37a42ab94a21a44240870f13190aa626388a309f623da11ec061098e08f210ec2d506620e244f183a083330664443821d033201842af8733055219e426282ab1316179c46642ab8cf21314103802d0db22364295802d040e2f3c5038bdc855308740cc8575043a06642b8821d033201842af8733098a081c01686d900c2157c399801911aa05f65a2817c843b06644e141fd8b72181c0888af68333123c154821d00c20aac33c81fd115a0df40cc839310a10aae15484e504390aa610e8061091e2cdc349864b098e2b8a14ec393071e213a10eca190a6a0184263821d1145099e01987148157157c15482f917a202aa126c1110a562bec13385b9071232f211ec55f13d214fc65a421d887a099c1c48ae681fb0064508406180c20ca45a2821d13ae1f3412688db0f9e00644de837d159603f44ec8385047a0bd41118764849b08740308329110e1f344eb8b450a26011c1ab80fd1332093446e802b0b69093628987cd008e0d5c07e802b13321d1210ec061065208743fc88bb0ace29341be8047159611b41ab8b4501fa0e1411e899f049a24440158340849b267c0d9855d1481087e10f89f0843b01841948383055608745a2829c843b2b2c5a28385049a08f410e8623109908765a2885109920934227843b0ed2087445e42ab80322d14424889d07260e2c44d8893089e0064264843b07762e44284864b07e20aac42d823911150e2e00c8c3910b6224c00c843b077610dc1f889e4870701842648329168a14441c181b3120d0e0e19480610a2213245a28309159611b419d824d005624141a0c391160509360238357049a03f219dc4c903650c2600c84c9168a239c0d9c3bb087606ca16cc34106760a4a0c8c39303210b4e449851111cd)) (q (ReplayFast.packedGroup 6 0x1ce039803701ba06440c6864b0d2629ec0adc62310a101ce01b869902420374264807310de140c4b94073832600dc06e84c9115a080c012815b00e5064e01b80dd0992110c60a8aa8808b284c5048c390089064601b83df01b9063601b80dd09920e945548393120101165008045125d017601b80dd099201720bec3910032037401b84c9171a086c4148b8b18b614c40b7813b8cf611d206ec01901ba22645488a0281bb210406e80370b56243206ec03701ba22ec521813b004a07a40be40dd96a604ac06e41679512152202ec43b00b903be5b3815080ab0d7c1ae83bc806f015401b89ca80ab00dc02a883c80f708244ad405580aa01ec01b80ee82b71a4c56e40ef981600a203dc03700aa056c51d80ef02ce05e401289010fd61f9c51a807b0e71059e0128901146a123c1c9816681df0094480839303ee03bc6598a3e82b700dc4564055806e015401440ff8786056a02ac055006e03fa0c3c24b117905f61c78a9e81ff28ec07f802502fa061c3a38a36830f00945a9897708922b4c349864b14e60eaa0bec4a701ff22c4125886d16a62fe4455885f07ea1a6409088ab097a0e4407f864f0ca219243468641066d055e00c88ea80ab00dc480803702ae01520b3c42f10e5057e2858378827f2c2409f4157844628f209fc0f715d904ee2178a4281ff10bc55d40fb986a04ea01bc0370771037608c8a89019e03ea009c0ff07e2004a01bc03701b904ae0a28698820b051433780e68027122c0f982b500261782072c11514a6082413640dd9522203205fc1f70499010e2458ad6806f010c05f80370caa037401b80bf01ca0b8c34c857b0c96176412f40fb818a1b0a072c655006e02fc072845314ee033c06286c881cb2d4c4cb8283093e2fe45eb804d01f60f2c27185bf042a0e4407281050e1a11b448f868d0e7903ee0268b2b06f6099447e84e301320d8c01140e596a61a640908391078203ec08880e517d10416140836306c2008c5f5817681f72fe409540e58c961924349864115da03ec45b40dd81ba04142d840dd97f2013462782bf132e0d2c5a983910c32047435b80dd13de2dbc33440dd8da21b3c14182cb05920b3c36680e50dae09c40af813f0a8101b625e84ee806f05f425e803707220374036817d0496065c01b816702ad05f601b88ba82cf059c09e8085003a30d418a41678916089c45a4157806e225a0a9c48b044d04ee09e8085003a051c3138cdb0a4a1384192412b84f62192036c567006e006403688488247006444c4037806e17fa021c0bf0086048c1718982824702fc60580bf00860b8c0cb40438086048a027c35b009d048e548812317f209ec43341239522006444d40fb871e10a422d40438caa03ec40c813302422e846058042808b01144f04043912e218c02188b481f720640998aab00922e845ec8c0b045e03ec091812b099a1fc422c81c88257009400c8a09125e284c1c7836e824700646288ac90d26192c39c8a0881f7006440c81331742302c50589310e76160205fc941017d03ce14c848e81df12240fb869701c7085456640dd894a223a05fca9110a102ae220852b0276156a040c4cd117d01862fc8b6d16a10166083846701dd013e24481e0808b07d4235404387e210a41b540378d26192c2bd4031831a16ca001c0590972000c01b804f00862d1426a823900c2195426880310089018600c88931092216c1c981a48087013c01b800300b2195425c8061008e19e41be81af09a2010c1ba83c10102220c1dd81c0810302044268623115d020614e8081034a2182040c42907521924320845b010204ac3118864810306944214061806e1394027c05909a200dc02c84b9009e06cc4e5404f806e013c02c84d50006195425c80610cf200c4021808114860e3c2178320810306cc1d7851111fd010e1be804706ea16fc01981870085018601b8019009e01845a284d70fa60cf43ea4061806e006402c84d500c230e42b3844d03220c22030c059006e006425c819f00c2280c5878a0a80c300dc00c83af0a01013e001805909aa01140278513006d011602383570089013e01b8019100a016401984b9009e01045b0820d010e2b8422686cb042a055c4ee8386809f00dc00c880500b212e40278a0f00c20c241c984c080c3265439b88e6809f00640cf8a0f00c210bc027406180322822027c0190ec6123201bc03711450116565847709520df40238375069200cc32a81af089e0f1420f8539008a013c1b682ad056100de03080370cf22d144fc89b516c207a45708167125500de4e1805909a202ac030800300b213541a480330caa12e401b844f1872153c01881e911ca27f44fb892b09f603fc10c852700ea0e1c2cb85bb036e0a9455285a3032629aa01bc00300b2018405581e909aa0d2401984b90102011c1be8375159612a401b88f51446285c27d8489063a149c1fe8425154e165c22f856506c900de0308003015607a432a80bf0aa20e742a68a1b006e24e205fc0330572011c1be8375030e16fc021c043056102ae0558a2100b213542a7844f00c2000c1a480330caa27ec3f2804706fa0dd456583c508ee011429c80bf056102ae0308409035e0206472849513f901864518061138501f65ca8a8a80c301642688061168a2d840f48ae1024201f450b8935173219da03ec061168a2d84570812103d2) (ReplayFast.packedGroup 6 0xd5400a853b0e21016601b80d102ae011601b805d15d60112021c477099a0d1c0218252808b001402e803703a201640068019072612240fb8045032e031c4ed84b90416284c051825281370df4023809b06e9017600680f300b3001400680370caa001c040805903a2082c014837d008e0dd40af89a9159601cc23b897308be11a424481f70e22017425c84c5147e0d1c2e28043895a166c02182cc80bb017424b40a3805632fa02cc081001a0e4c01b8007006601641be804706ea123c5658973005a081c5e7848908ba1a5c34982150c960fe405b8023147e0ecc04dc4cd118e0f2a02cc00d00323144040819707260162040c037000e00a402dc37d008e01441ba8acb08ee016a039c0dd02b500fe10581d101a200cc0c0803f045a08a415580cd19461efc034c3bb017d01761c98687154a053c32885c700ea05341d340458302085424481f700561a5a002c00d006e0344022805d0e7e001403488e2800b003401b8007008a0df4028804706ea2b2c23b805b0e7e01741e0839300d2255424484430216276c61085df09721ebc2dd85b30b6e16e44f7854f0b46296c52b85cf0bde026c494807316aa02ec0a881210fae0acc5ed800500ff003c1274073935e123a034c03706fa045429980750b7616e42448aa50c0e126c21d845f0146101a02ec03701a224040038045006e2b2c23b804706fa0dd4028800d07261cfc02d805d16aa02ec4f58973063e04242dd85b30b721a4c2d18a570bde192c06d83f9127e28fc550848912e604840948a350fae0acc07181dc80bb00dc003800d008a0df4028804706ea2b2c23b805b0e7e0e4c0af865500660844247817712e600b45e784890d2e1a4c05b82150c960fe451f84cd02fd016e023837d0066299458e817700d1011601b80d1003223ac00c89e1001a0e4c00c8029000e082402d857300ba065c262804480bb039400640598442123a01fc4cd1769003600688ba802b00f41a282bd089e05a2006c03700b21954003800d00ba00540e888ad0f6613941be804706ea26a456580ad08ee00fc25c80a70b8a0d1c11684ad03620abc534859b008714e41e28452807f00dc0e880d100b213944d480bb008e0df41ba83c110a20e4c43782c704820e9c325864d0ca625842e686450be61e7c1dd8c1102aa0f9c5c2809f024e062a00ac03700b2003432a80d1000e00cc272837d008e01441ba815f159611dc456845d016e008c1b983b3091e21bc42881f10726122406388bf01020d1c3f48539039a0a4c16682af1351003601b80590caa001c019801503a2082c0c0800d087208b411480cd0f66328a00ac03700b219540038033002a0df4023805106ea2c740af8acb14b203a421a4015802a00dc0688851006e03440cf88ad112e010c45a4015915a00dc02c80d1091e214444b839306b600fc0b681f1005e005443183e3186a0acc04685a080b300dc02c81d100e6034402e807f115e214c091837d008e0dd44d483c1017603f4616407f80e600dc02c805d03a2034445684e506fa011c1ba89a9078202ec03f884710d22bf407ec64d0c8a303203fc03701a2214401b8073115a21bc272837d00ba0e4c0868533006e18544d6864b076a2ffc22f81f50ad901661088073006e016445789f110e221ec086812303da0df408f871c80b3223c039805d115a123c43783bb04d6030c02c4073806e00cc272837d008e2bac58e837515961174034c02300d20dca036c1d1099a30e41a8844f160e106c0cd822914b23302021c03f09120dda01ec4cd06a2153c22782e0801b133412b40078032001c0398a00800f00640398a11003201cc0038037007a034400683910006085c600403d80e6225a003c073000e00a2006c4c31375001e03980fd00e6159c00c8073000e01b44244007887601cc0ba8197006e000c0198b910c961944324868d02e6078c0038043001a00640fa817c801b00dc0e88a5b097a120c1c88181186e08542678a670f0601fc2af800d007a16a418b846f025a0fbc35840079722192452d864b0d2612f400c83f118e216a400386bb0d722ccc3c484cf089e22520b9cb910c962a6400c8197006e0da41728ca90a66010c0b9817d953a222a0b9c45f03a205e41208345041606040d581730dc21b6c11f86e703460c140df40438c060e4400c8043153a21d20bac17500e603f20bac175097a01cc2b3417580e60e442218c0109c9010e111804318d22262039c073006e0df4023815f0066000c32a801715d20a245658b2708fa20545ff407380e600dc023837d006617420adc04706fa2162080cb57004503761be804706ea0f140af803317fe0d640ba405d8876017206bca790a6d01ce01b837d008e0dd41e38033155d0176224886c80ab003c5c5403780aa20f401b805d0676037202ec80d00ab015401b801901ba132444b8a7b0d26192c06b405580aa017406e803714f61a4c32580250406132465783ab0876240202ec15b00ab015401b80dd099229ec349864b075600941018ba5071e30f4039810100ba05f448a8a3482fb037401b84c90a06015202ecc751479015603988ad00ba05f445e803701ba132463a864b153205e43d687b103d612244148a6b162614c429488bf122a22d402a846e82fb00dc06e84c918ea1944346864b0c062a6421d817902f9017601b89a700b9056e01b815b01b9))) (q (q (ReplayFast.packedGroup 6 0x1a042e7826c801708ec001824300560994005816101f202da005c02b03a603ac05f826700ee06f406285bb0b6e17dc2d785cf0016015a0b0c2650056090c11d800300ee16ec55281610eee03e40664161805603e40fa41378b9a180c5c3809c82030eec538800f0225038604880e114c1025e36982fb0de901b62448bca80bf111408040478a560052003c007008d016e2968533038100f655c8192800f001c0fd4039957a05ca010cabd02e9005e295843d002b04441dd84bb15f5001e0228007007e05642ff852b087a07f2003c015007205b40038c39027d0056003805b002a000c14a8217035204e200ac05b008a057c0b68007002a005c0fb803f02b2066c295843d07e21ff200bc00702da005400b823b007e05641dd843d00560a2200bc13712b200cc32a8345186a045c074801d004202540588161002e2b7c04b842300be332c0da84a904a9005632a803d002a01b4108405b800e09c4003805b02bd0a5600180dc84e7000c41f425b89aa0ca20efc3a30cc505de24481f7158905b60ad803f04a20112003c00700b1058e08580f0800f058c0618007039a10fc2f58193003f08a41dd8107087e030c5738a810bfe007c1f785b902f217bc303876f02aa0b742034163800e00fc21f82df008904a622986c9024f10cc21f81be82030cd4295865c800f001c02240f1951a01d2003c00703f5007e0fa81030056030c21f85ff15ce16ec2db85b90712168c2e785ef03de05b4080824e800f00fc00f8179021610fc0618ab107762a042dc85ef0c0e05540a88007170a101c14a81ad024e18b200fc03f052e007c0b18047025203c40c6829d040e0a8a0b1c02b178616cc52b8033053104a621f825b02e9007e01f8297003e011c0fb8163054604a20b1c1f700562f0c2dc85ef0b6e173c2dd85a3021610fc09680c307760274244816d0203077c1398150808f058c120401f80562f0c2db85cf021600cc1be80471596007c028847702ee19bc011401f803e0402094c02b178616cc52d8b930242190409481f70b6e173c2dd85a301b6093c244816d07d2077a151c10b1842160c2d981210c6611cc4698b7b08ad0a760ba866b03150a660238acb08ba008c0468cd303350a5e0fd815f01862b92094c129186103d607a810b04150a4e19a80c9087e2542146c44b087e0702144c1150a6612ec50a4287963e2c52140ca61031504ae3418607000d044e089827e81f704ac07d427f804e2ee213dc395061d09e61ca837683070a1c0c142718006057a135c70503610816128815a82c701140fd84830056058a0e2c3bb087a14ac0e2401197c2196c32f8b6f0b9e004404e41c587e229845b683fe81ff203445a8897167a0eec062842701fd03e61dd811104760714102826b0b7616dc1fb86290b9e09b407c80a1018a05f404681f9036214cc09b827905d5071613281c5047509b6132863d0475058e1cf8162800b001416b4267800a1262132c00507c909860028b9884bb00141734257800a186a065c0050195094e0028c58849b00145174241800a28aa11fc0050fc508f600287da847700144f44239800a1e8a11bc005114d08b600287a4845300144524227800a25b2111c0050f75088600287c4843f00143e0421d800a1f1a10cc0050f85085e002880684270014435420b800a2172104c005115107ee0028a2883f3001441b41f5800a26820f8c00513f907b60028a2283cf001451841e1800a25aa0edc0051389075600289c683a700144df41d1800a227a0e6c0051435072600287d88383001450f41bf800a285a0dbc005114106ce00289668363001441941af800a28920d5c005107106960028a1c834700144e0419f800a25320cdc005126d0666002896e832f00144b24193800a24e20c8c00512750636002891a8317001449a4181800a24ca0bfc005127905f6002881682eb00144954173800a24820b4c0051385057e002883482b700145104159800a28b20abc0050fbd053e00289fe829b00144fc4139800a209a096c0051325048e00289fa821b00144484109800a27da07ec005136903ce00287d081d7001441840e5800a20ea071c00510350376002882081b700144ce40cd800a2622063c005128d02fe002899a8177001443b40b7800a268a056c005110102ae00288fa814f001446440a3800a23da04dc00511e5020600287b880f300144094073800a212a02ec00511ad01660028968808b0014451403f800a286201bc23701d500a601587c8800f0eec0ac4005800a2a4401f8028800b00dc0038679000a159a003c005000e214a00ccacb0066011c1be852106e9003609c86ae800b00dc00c8037000a000c0cb84e5001a11242648c088087051420e83f2800f00dc00c8567000e00fe01b8019800a000c282400d803200144dd4007800e112400c8079000a158c4dd4007806e00140018505032d00160068a91000a00dc0688903010200140068975169600140408afd12e9001601b80070caa0034002804500b2017401f820b03a203443de88cb03ee00644ed88eb098a0df402383751352243c5658073085a010a01fc1d1007e12e4650405d806e0114068890080b30114006803701a2001c01981f700b20df4023837500b6123c5658901119600b4244816d179e117408580ab0b76243c2d181db004602dc10a83b3013500562668345057a) (ReplayFast.packedGroup 6 0x1340058011087e042c02b80c300a90046008800a80af03440fc824b035501565e285b90bde03ba008c04d00aa004c068822701c600941dd8111018a004462381b280ab004c02a8031006e008411b8285021900de0688036804300945e285b71782008202ac0131512034402a8213042e030c105843f0776009c030405581a20154071817d0776030c015843f00c1015602a843f178a03242dc85ef0a35015655e8916806f06ac14281388063089c142847e805f03240944029887e298a009c0d1002600a45fc8133022e19fc0178229046e085c0db8ad9021900be02f802f049a1c140d7402f82220eec01282bb00aa28542db80e900ae336a014c3450caa03440148c3b027a2d4c5428215045600c411b8217041604341f8802f14c100c6088803703f206ac0be8139005600c450a40378222009401b824d03222acc50a40378776009401b819303ee28542dd85b70b46173c5c4800f04fd00de0128a61006e150c0f187068053034401482170416032c2ac81b680530344014805f84d607e2014c11104c200a402f81ed029a0a042e585a5035d017e1dd8be108f2197c5568174805300940888699024200a41dd80c507ee00440fb824c806f0eec1f88a610b96150c2e785d514ae16e432f82a1124a0ec420280f3056607bc2938b2505fe09bc096402f8baa0a82014c261050212840c5401381a208ec0098bf9005e00a407f402f98762b1c115801d01f500a60f983f702b5004e132823b01a20474009821701c2082a009c0d1002630ec09e8147042a034c0148425089e00940f987c902fe14bc00a4013805e18c40f9801307ee06ba009c1f300260fdc0c5402f81a22d4c5eb8215005200940178036805300a40be402f804a00bc1dd80c5002101560f6815303e100de3e48190805f1f240c5400b807e002c01781db033e02b401b8041007310fc1dd80c3005601840b98107050e17fc0d185bb0b6e11ec2d185cf042a093c007861c806f02b406e802500f500be005803900de0164020801f005e08dc0158a5f04a216ec2db81af0b46173c23d824f042a0152017c00b014201bc02c8039003e12fc01980d9087e014c16381eb0776041c061805f00fe086c01780bb016e101c5f084010a520e0401b809f0ba62adc3468247183e316c0e180f8806f086c25f848304d200dc2f88155065a06b4309861f0d560adc28c81dd0d1e137a05bc6630cbe062401b402f843612fc241802f03ca04dc3028a790c1e173c33e8247013e05ec24b407f80b200e400f802b0406297c2dd85b70b46173c03f8a708073016421f8039046e2b540c8403980de016406b8033020e07ac1dd80c30072082c05b8a8104d203aa01cc0c3077600cc21f83f10bf22b9c32f81890071035e21f819315aa08a2037c0a1019e01bc06181fb02ce04a433f80bd03d61b12037c0cf0142038c062821303d2044412886c50d8602f40d94039887e03d401c820b07e2086c11c822d03d612fc241806f006e0df4180870d0cc619b429b83c108da0ba420185f914f2190c0ec8125094614a432c827702e2003201cc20b07e207ac25f8483007202ec1be80d703c903e625f82490a3e299a075c075006e16ea03dc19f015a042c21f80dd01922f142db85b90b5e17bc0ca807a817b0bcc3138118816f139c0c640a182d2028411d8213087e08a411b812b0eed028608f80a1033e00ac21f8ab104a22b9c2db81a307e2173c0828172814308ec0ff825300ea16e42f78059087e0cba03dc51b01f9002e01f800b008901be241820b021a07ac1f8835b072e00dc2fd4039841602ec08683f106b60e5c2b54037843612fc5528ab70b4629b41238a7108be05aa005c00b0006052c01b81f901ba06ac1018afb07ee16ec0d885a3027a00e40be87ed07c500e61018afb0b6e173c2d98a570b762adc1fb8483022212fc553802b157e0eec1f880910aa62c6c2d2809d01420c4409c80bd0e8204bc10a85e5048e092430b85bc806f009401b81d503b603141dd81110072004450a81a30b6e30d402bc5cf011a09fa01bc037049a29ec1dd811104a216dc0d785cf14c209fc0e78190806f015c0bc8025058e00dc06c806f090612fc1018a7b158a16ec2988529154a168c536821b17160c9c5418171060e0adc232862b0c4101be12885ff03d207b42dd83e30b461fb201bc03d14f616dc2e785bb0b460eec0888036807b009401e405780ae03340ed8207077604441fb8afb034616dc2e78a6104fe073c0b94057804a015c12680b714f606f406283bb0222252202bc0570436080c53d85bb154a29b42db85cf0d1a2adc2418025097e2b1429585290a6201bc1248c1f048e06ec0de813b04420874251858d0776044413f830d09fe023c57c4057967607d201ac2db0bfd002e0058035007d00de13f800f0cb100d601a8237006a000c0568229042e08ec3bb86810b9e19f453c8201020100d611d800300ae06ac0ea824d14f600d42db85cf077609440378a61022606bc0a780370321015e11d8057052a076c1dd807b03ee14cc2db83f7002a173c0d1842514c2044c09e8173011a2d7439740578476045400181e900ae07e42418533097e0d3a02bcac90b7616dc55285cf0eee00d41dd83f700de298408981ed03e2064c01bc08d027a2f5c54380368017002c0e88237015a000c11d82290176085c3bb80c50776)) (q (ReplayFast.packedGroup 6 0xb400c81fa805b1024003802c807b00dc24580d102be011401280070316064c1cd81f7142a01f42dd85a314fd00b613081bf07ea060200cc0d1009e057a003c045006e00345608037000e03440af80590b5a048a003c037001a08bc00380d102be01343a0847b024200b401b80070656115406880cf003206640cb8257008e0782016c32b004a03b403885b90bde181c01681cd18260782016c32b14c606640d98a0d032d006600380c3003229140f3810303ee10cc07840198186112c00c401f807e011400f8058800f00dc32a800d099a08bc22c8049000e00b422980d11556302c40c88f100962dcc0a180510079014e34c803680a32a8c15686a8800f00dc0998819000d010e01b804303f5012e01b804b0699012601b82830516050414d40438496090201ec03711de0a6a01dc037009205040424039801600cc08c403582de0962019c031005a1df401b4031806e002c021802d028a022411980090062051c31386990cfe0f341bf84e10dc60bcc160403180a6000402c402d806e001c0a28818805317b44144023807604fa00fc10b0051007609981648033040c37d400b801600da002c0a50009005e295806c80170034563804d003a2e845a2891502be002c5ec80fa80170024005801903b602b400b89d68033007c00c820b038a082200cc0150012009401180188017002c0e84023898e122464b401f807a08a200cc1c104122af40bf401581ee032a005c41102110026005801e8007039400081990012000a008c273001206c2007c053019d002606880368003057c0228103005a004400083b5006e00ac39585bb0b6e16e42d185cf0bde0024061809d001e00540908145024e054200ac1cd006e31dc04440098022040c39585b90c0e17bc2db85cf0056000440a802d01b200dc01983b5008200645908203018610fc1278a8102c6055400a808d011e04841858009004602242f28b970c2e05e40d6402d8022052c544803700020ed402080c300561cac2db85cf16a2064c0c08203087e2d9c0b14011806e03440ed80410072074a005c1e90061001e003800a801b001c0084009800e04c2002c007025d0006000800508be00dc01f804501a2000c02c810b02d207ec10180750b7217bc2db86450b762a940bc8489093610fc0858034800b000401b803f01a2000c02c81fb008a05a433381590216080c03a8157047e002424f8005006601041b2837d024600340ad854f00a212e43b684af09c632341b8802c80a3000401b803f008a03440018059021607ec0b4820300ea10fc2dc85ef0b6e19142dd8aa502f220a401ac3bb018612d41128a80805b010c04c4019806e0344001801903b5007e05681eb045100660f0801f01ad0026003803701a20022000c0070066000401b80d10022072c1068365005a015c2eb8041006a017402f84b7096600641808bfd0292014426a8415165e13cc1ee82a706d9017e003803700660044000805d00820d9401a813501a2072c106800500060f341eb806100be114a02ec04101a208c4537403580661c54276871100d5000602b8005006e0df401a8145000100d6003803701a2000c0028011039608341be8033008223c402e803480c3018437f875707c21d3a030c0610dfa0f6c3a9406187aa0f4c381403595120464390871f07aa0f4c37c8ccf0e4900b60038057000a0044030837d0002105c20c854f006e0344001820d039600b4009828d087a065a016c7550ea20f541e9870114a21d6a000c0070022127c01b80d10006114c1e7820d0396018c01b80d10006000411080c7043a033405f812d01b602ec085800d0c0100062448001006e0344001803f047e055c02c8123008a056c08580348003000401681d1021a09e40db406383c207c40f6812716e9018600380370066004428385d700cd017e01b80d1000612c4636869a80bb02c404183cc80af2b8401b4005806e0014147828301a2075c01b80330152291a002c007006e034400480050037051c01b4005806e02a400d803701a2000c14782830066010415285150a2e137426c84db08d20d94194837d063616442c583c9096e015c05c8141023213e40c1800480af01040578084803700dc068800308a6006c0548491006e010406880b5011612ac194401b806e0344001801b0282025462e80e7023e063c178859704b5006e01b80d100060a2c141801b06a6083c15f811b000a0ca426a82750b2d006e01b80d100060a4414585d70066015c08c805d04c6148c19484d50b2e0bbc00d836100cd006e01b803306ca006c1be80630926124202ec28f051600dc01980d1008201740438235015202cc0c2806480bb0bf4181803701a2000c0ae858f0651015e0c1803680ab07ec2638168806f001c0514029978a16e42f78028806b01dc006c3950786109c1f585b30b7219045de860704f610342428487162a28342018317001a152a018c1f703b5004e14681988023002c05140098016026c039805d0446020405583bb022200ac00880a7087e030c2ff825115ce018454085b30b6e16e41f683ef0b9e17bc303824f02a20554203800f0012023c1858131066613a42f2861704fa18fc12e81ad037211c40d34011813601cc08883bb000601e40628034801700fc005801300aa00440188037004a2f142db85af032a053c12581f080ab084c0c382288023) (q (ReplayFast.packedGroup 5 0xc0048b79122d0026019816c800b00e40b6400382da002c0078001000600cc48b40038012001c0b6800b001e000400e801f032e044401580770b66295c02885bb156e008c0208215048a0a7c10c821f0006102404883f10aa62a540498311000a17942f4827d0d6606840ce82770b3e00342a786be801f001c0b6800b0022065c0cc811100660464062800e80230314081816d00160044009c0330232003a008c009000e00940b6800b020601c42dc85ef00260552007c0090da205b400d800b006e1b0c1a180d480130024000814b001a03240078011007200c400a86c2802300240a58001001e00ba004c045007e002400582048013008c00481b3032e00741098afb0b66295c02885b90c0e16dc2e785bb0b4600ac08881e1043200340188049122e08541dd83f1012219dc6348b89080a0ce404e80a500690026109833d032d001e00381cd00460744101804d0012157c01e86e8800f008c00382290022012c14981e08023001c114800b00b1001e01184c7000e00440348212802314ac01184c7020e11140008335018200a40aa40078a56008c263800b000e004421583eb0ffa017c2448829002a19f400c8bbd00a60432008c00b002206dc01381768013157c004802100aa016a004c0090042078c0118015008600b411481b7020e0fac109801900a604341ad8395002d00b608880098042157c0e6804d03a2015c11d8009005a069436980150206010c0cb81bf009e151c16286f68013157c01081cd03a2015c11d823d0392011c03080150206010c01d819705b21144004406180420734026855f00b700f43694057858e043c02d853f0dad0086010855f007a015a02fc023045206dc26381df105d016612881ec80af0bdc076805f00ae149c17d80970da2037c2be80590da9015e19180570da61b442bb86d680af002c02b405f80aa1bbc04b85790de1005e263801680bb0324000403780161b0c01b86d0803f007c0af405780ae047a00ec01d004501662c381c68023002c008404f80320aea025c00103c100de027804a803b07a41094009803a00da003c0070011015e05e803680ab001c02a405184be00da027c319006d01360038a9a8097001c4604049811200da023c8f1006d010e33f80368083022c01b403d800e1352016c00709a5008e00381688043001c107401f808200da00cc133006d001e00c80070016056a003c0590086008c00f8109006e0114068815f000e008200fc03701a2057c11787410242007a011c037008a03440af8007004500660068037003201140fd898f1031006601b8007003205d40168409008a302c5eb8191042a03dc01e4019806e) (ReplayFast.packedGroup 1 0x3816d0016000c00280010012074410481070025002602e8005800605b40058212800705b4005800f0002065c00e8111005601dc2db85cf000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18246 : (runProg 6 (evenMask 217) (s18246,get4 s18246 0) p18246).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6675 := (m.poolC false [46, 51] [58] 0 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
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
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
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
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h36 h38 h44 h52 h72 h74 h85 h98 h102 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u104 := (R u102 (R u101 (R u98 Z1932 98) 101) 102)
  have u110 := (R u102 (R u101 (R u98 Z1936 98) 101) 102)
  have u118 := (R u102 (R u101 (R u98 Z1937 98) 101) 102)
  have u70 := (R u102 (R u101 (R u98 Z1938 98) 101) 102)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s18246 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z6715 u70 70),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1110,(R (R (R Z7783 u52 52) u110 110) u116 116),Z1110,Z1110⟩,(R Z2351 u38 38),Z3517⟩,⟨⟨(R Z326 u5 5),(R (R Z6974 u70 70) u104 104),(R Z326 u5 5),(R Z326 u5 5)⟩,(R u91 Z1380 91),(R Z2645 u116 116),Z3813⟩,⟨⟨Z681,(R (R (R Z7159 u52 52) u110 110) u116 116),Z681,Z681⟩,Z1549,(R u57 (R u27 Z3014 27) 57),Z4959⟩,⟨⟨Z908,(R (R (R Z7483 u52 52) u116 116) u118 118),Z908,Z908⟩,(R u37 Z1879 37),Z3284,(R Z5765 u36 36)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z6821 u104 104),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 Z1162 21),(R (R (R Z7808 u52 52) u104 104) u116 116),(R u21 Z1162 21),(R u21 Z1162 21)⟩,(R Z2433 u103 103),Z3593⟩,⟨⟨(R u10 Z484 10),(R (R Z7011 u70 70) u104 104),(R u10 Z484 10),(R u10 Z484 10)⟩,(R u91 Z1422 91),Z2824,Z3866⟩,⟨⟨Z724,(R Z7335 u104 104),Z724,Z724⟩,(R u91 Z1591 91),(R u121 Z3132 121),Z5094⟩,⟨⟨(R u27 Z944 27),(R (R Z7543 u104 104) u118 118),(R u27 Z944 27),(R u27 Z944 27)⟩,(R (R Z2032 u36 36) u38 38),Z3325,(R Z6056 u70 70)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z6878 u52 52) u116 116) u118 118),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1201,(R (R Z7840 u110 110) u118 118),Z1201,Z1201⟩,Z2449,Z3665⟩,⟨⟨(R u10 Z576 10),Z7059,(R u10 Z576 10),(R u10 Z576 10)⟩,(R Z1495 u85 85),Z2867,Z4659⟩,⟨⟨Z761,(R (R Z7388 u52 52) u116 116),Z761,Z761⟩,Z1644,(R (R Z3209 u110 110) u118 118),Z5460⟩,⟨⟨(R Z1012 u52 52),(R Z7662 u104 104),(R Z1012 u52 52),(R Z1012 u52 52)⟩,Z2170,Z3384,(R Z6317 u104 104)⟩⟩,⟨⟨⟨Z182,(R Z6927 u70 70),Z182,Z182⟩,(R u121 (R u91 Z1284 91) 121),Z2548,Z3746⟩,⟨⟨(R Z643 u5 5),(R Z7122 u110 110),(R Z643 u5 5),(R Z643 u5 5)⟩,Z1516,(R u121 Z2940 121),(R (R Z4802 u8 8) u72 72)⟩,⟨⟨(R Z824 u72 72),Z7459,(R Z824 u72 72),(R Z824 u72 72)⟩,(R u102 (R u98 Z1750 98) 102),Z3265,Z5507⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),(R (R Z7701 u52 52) u116 116),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,(R u44 Z2239 44),Z3449,(R (R (R Z6614 u52 52) u104 104) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z6725 u70 70) u110 110),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1115,(R (R Z7787 u52 52) u116 116),Z1115,Z1115⟩,Z2382,Z3525⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),(R (R Z6979 u70 70) u118 118),(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,(R u91 Z1387 91),(R u37 (R u21 Z2710 21) 37),Z3818⟩,⟨⟨Z685,(R (R Z7163 u52 52) u116 116),Z685,Z685⟩,(R u27 Z1558 27),(R u121 (R u91 Z3040 91) 121),(R Z5018 u36 36)⟩,⟨⟨Z914,(R Z7504 u104 104),Z914,Z914⟩,(R u37 Z1885 37),Z3293,Z5799⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6851,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1181,(R (R (R (R Z7812 u52 52) u104 104) u116 116) u118 118),Z1181,Z1181⟩,Z2437,Z3603⟩,⟨⟨(R u91 Z544 91),(R (R Z7015 u70 70) u104 104),(R u91 Z544 91),(R u91 Z544 91)⟩,(R u91 Z1427 91),Z2837,Z3879⟩,⟨⟨Z733,(R (R Z7349 u52 52) u116 116),Z733,Z733⟩,(R u91 Z1598 91),Z3166,Z5111⟩,⟨⟨(R u91 Z967 91),Z7559,(R u91 Z967 91),(R u91 Z967 91)⟩,(R (R Z2036 u8 8) u36 36),Z3341,(R (R Z6080 u70 70) u110 110)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z6892 u70 70),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1225 u8 8),(R Z7847 u118 118),(R Z1225 u8 8),(R Z1225 u8 8)⟩,(R u44 Z2453 44),Z3689⟩,⟨⟨(R u44 Z583 44),(R Z7074 u104 104),(R u44 Z583 44),(R u44 Z583 44)⟩,Z1501,Z2875,(R (R Z4744 u8 8) u72 72)⟩,⟨⟨Z770,(R (R Z7407 u52 52) u116 116),Z770,Z770⟩,Z1648,Z3231,(R Z5465 u36 36)⟩,⟨⟨Z1016,(R Z7673 u110 110),Z1016,Z1016⟩,(R Z2217 u108 108),Z3390,(R (R Z6388 u52 52) u116 116)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R Z6935 u70 70),(R Z190 u72 72),(R Z190 u72 72)⟩,Z1307,(R u98 Z2587 98),Z3752⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z7140,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,Z1524,(R u57 Z2953 57),(R (R Z4809 u8 8) u72 72)⟩,⟨⟨(R Z829 u72 72),(R (R (R Z7464 u52 52) u104 104) u116 116),(R Z829 u72 72),(R Z829 u72 72)⟩,(R Z1786 u36 36),Z3271,Z5568⟩,⟨⟨(R u21 Z1098 21),(R (R (R Z7708 u52 52) u104 104) u116 116),(R u21 Z1098 21),(R u21 Z1098 21)⟩,(R u44 (R Z2249 u36 36) 44),Z3467,(R (R (R Z6658 u52 52) u110 110) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z6730 u70 70),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R Z1146 u70 70) u85 85) u118 118),(R (R Z7792 u52 52) u116 116),(R (R (R Z1146 u70 70) u85 85) u118 118),(R (R (R Z1146 u70 70) u85 85) u118 118)⟩,Z2407,Z3550⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R (R Z7001 u70 70) u104 104),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,(R u91 Z1392 91),Z2762,Z3833⟩,⟨⟨(R u10 Z689 10),(R Z7170 u118 118),(R u10 Z689 10),(R u10 Z689 10)⟩,(R u27 Z1565 27),(R Z3100 u116 116),Z5029⟩,⟨⟨Z926,(R Z7519 u118 118),Z926,Z926⟩,(R u37 Z1961 37),Z3308,Z5849⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z6857 u104 104) u110 110),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1193,(R (R Z7816 u104 104) u118 118),Z1193,Z1193⟩,(R u44 Z2441 44),Z3620⟩,⟨⟨(R u91 Z554 91),(R (R Z7025 u70 70) u110 110),(R u91 Z554 91),(R u91 Z554 91)⟩,Z1446,(R (R Z2855 u103 103) u117 117),Z3885⟩,⟨⟨Z750,(R Z7367 u118 118),Z750,Z750⟩,Z1621,Z3175,Z5161⟩,⟨⟨(R u91 Z980 91),(R (R Z7639 u52 52) u116 116),(R u91 Z980 91),(R u91 Z980 91)⟩,(R u121 Z2100 121),Z3359,(R (R (R Z6087 u52 52) u70 70) u116 116)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z6897 u52 52) u70 70) u116 116),(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1248 u72 72),(R (R (R Z2482 u104 104) u108 108) u110 110),Z3694⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R Z7089 u110 110),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,Z1505,(R (R (R Z2908 u104 104) u116 116) u118 118),(R (R Z4757 u8 8) u72 72)⟩,⟨⟨(R Z799 u8 8),Z7435,(R Z799 u8 8),(R Z799 u8 8)⟩,Z1652,Z3246,Z5474⟩,⟨⟨Z1027,(R Z7679 u118 118),Z1027,Z1027⟩,(R u44 Z2224 44),Z3417,(R Z6572 u104 104)⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R Z6943 u70 70) u118 118),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,Z1348,Z2607,Z3757⟩,⟨⟨Z673,Z7144,Z673,Z673⟩,Z1529,(R u121 Z2976 121),(R (R Z4885 u8 8) u72 72)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z7474 u110 110),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1799,Z3275,Z5734⟩,⟨⟨(R u21 Z1102 21),(R (R (R Z7727 u52 52) u116 116) u118 118),(R u21 Z1102 21),(R u21 Z1102 21)⟩,(R u37 Z2285 37),Z3473,(R (R Z6673 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6784,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 Z1151 21),(R (R (R (R Z7804 u52 52) u104 104) u110 110) u116 116),(R u21 Z1151 21),(R u21 Z1151 21)⟩,Z2427,Z3570⟩,⟨⟨(R Z455 u74 74),(R (R Z7006 u70 70) u118 118),(R Z455 u74 74),(R Z455 u74 74)⟩,(R u27 Z1398 27),(R Z2777 u38 38),Z3854⟩,⟨⟨(R (R (R Z719 u70 70) u74 74) u110 110),Z7305,(R (R (R Z719 u70 70) u74 74) u110 110),(R (R (R Z719 u70 70) u74 74) u110 110)⟩,(R u91 Z1584 91),(R u57 Z3106 57),Z5090⟩,⟨⟨Z933,(R Z7536 u118 118),Z933,Z933⟩,(R u37 Z1971 37),Z3314,(R Z5953 u70 70)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z6861 u104 104),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1197 u85 85),(R Z7836 u110 110),(R Z1197 u85 85),(R Z1197 u85 85)⟩,Z2445,Z3647⟩,⟨⟨Z560,(R Z7030 u70 70),Z560,Z560⟩,Z1476,Z2859,(R (R Z4023 u8 8) u72 72)⟩,⟨⟨Z755,(R (R Z7374 u104 104) u118 118),Z755,Z755⟩,Z1631,Z3188,Z5431⟩,⟨⟨Z990,Z7655,Z990,Z990⟩,(R u44 Z2129 44),Z3376,(R Z6137 u104 104)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z6921 u70 70),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,(R u57 (R u27 Z1258 27) 57),(R u57 Z2490 57),Z3729⟩,⟨⟨Z618,(R Z7112 u110 110),Z618,Z618⟩,Z1511,(R u121 Z2931 121),(R (R Z4767 u8 8) u72 72)⟩,⟨⟨Z809,(R Z7455 u110 110),Z809,Z809⟩,Z1658,Z3259,Z5490⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),(R Z7685 u118 118),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,(R u44 Z2230 44),Z3443,(R (R Z6606 u104 104) u110 110)⟩⟩,⟨⟨⟨Z300,(R (R (R Z6955 u52 52) u70 70) u116 116),Z300,Z300⟩,(R Z1358 u74 74),Z2639,Z3778⟩,⟨⟨(R u10 Z677 10),(R (R Z7149 u104 104) u118 118),(R u10 Z677 10),(R u10 Z677 10)⟩,Z1541,(R u121 Z2981 121),Z4906⟩,⟨⟨Z883,(R Z7478 u110 110),Z883,Z883⟩,(R Z1815 u97 97),Z3280,Z5747⟩,⟨⟨Z1106,(R Z7771 u104 104),Z1106,Z1106⟩,Z2335,Z3496,(R (R (R Z6690 u52 52) u116 116) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6719 u70 70),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1111,(R (R Z7784 u110 110) u118 118),Z1111,Z1111⟩,(R Z2353 u38 38),Z3519⟩,⟨⟨(R (R Z347 u69 69) u72 72),(R (R Z6976 u70 70) u110 110),(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,(R u91 Z1381 91),(R u37 Z2703 37),Z3814⟩,⟨⟨(R u10 Z682 10),(R (R Z7160 u110 110) u118 118),(R u10 Z682 10),(R u10 Z682 10)⟩,Z1551,(R u57 (R u27 Z3015 27) 57),Z4963⟩,⟨⟨Z910,(R (R Z7484 u52 52) u116 116),Z910,Z910⟩,(R u37 Z1880 37),Z3285,(R Z5771 u36 36)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R Z6825 u52 52) u116 116),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u21 Z1164 21),(R (R Z7809 u104 104) u118 118),(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R (R Z2434 u103 103) u109 109),Z3595⟩,⟨⟨(R u10 Z485 10),(R (R (R (R Z7012 u52 52) u70 70) u104 104) u116 116),(R u10 Z485 10),(R u10 Z485 10)⟩,(R u91 Z1423 91),Z2828,Z3868⟩,⟨⟨Z726,(R Z7337 u110 110),Z726,Z726⟩,(R u91 Z1592 91),(R u121 Z3138 121),Z5098⟩,⟨⟨(R u27 Z945 27),(R Z7544 u104 104),(R u27 Z945 27),(R u27 Z945 27)⟩,(R (R (R Z2033 u8 8) u36 36) u38 38),Z3326,(R (R Z6069 u70 70) u104 104)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z6885 u70 70),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1206,(R (R (R Z7843 u52 52) u116 116) u118 118),Z1206,Z1206⟩,Z2450,Z3666⟩,⟨⟨(R u44 (R u10 Z578 10) 44),(R Z7060 u104 104),(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,Z1496,Z2869,(R (R Z4733 u8 8) u72 72)⟩,⟨⟨Z764,Z7390,Z764,Z764⟩,Z1645,(R (R Z3210 u110 110) u118 118),Z5461⟩,⟨⟨(R Z1013 u52 52),(R (R (R Z7663 u52 52) u104 104) u116 116),(R Z1013 u52 52),(R Z1013 u52 52)⟩,(R u44 Z2175 44),Z3385,(R Z6319 u104 104)⟩⟩,⟨⟨⟨Z187,(R (R (R Z6928 u52 52) u70 70) u116 116),Z187,Z187⟩,(R u121 (R u91 Z1293 91) 121),Z2559,Z3747⟩,⟨⟨(R Z644 u5 5),(R (R Z7124 u52 52) u116 116),(R Z644 u5 5),(R Z644 u5 5)⟩,Z1517,(R u121 Z2942 121),(R (R (R Z4803 u8 8) u36 36) u72 72)⟩,⟨⟨(R Z825 u72 72),Z7460,(R Z825 u72 72),(R Z825 u72 72)⟩,(R u102 (R u98 Z1751 98) 102),Z3268,Z5508⟩,⟨⟨Z1095,(R Z7702 u118 118),Z1095,Z1095⟩,(R u44 Z2242 44),Z3460,(R (R (R Z6615 u52 52) u104 104) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z6726 u70 70),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1132,(R Z7788 u118 118),Z1132,Z1132⟩,Z2389,Z3539⟩,⟨⟨(R (R Z352 u69 69) u103 103),(R Z6983 u70 70),(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,(R u91 Z1388 91),(R u37 (R u21 Z2716 21) 37),Z3823⟩,⟨⟨Z686,(R Z7164 u118 118),Z686,Z686⟩,(R u27 Z1559 27),(R u121 (R u91 Z3041 91) 121),Z5021⟩,⟨⟨Z922,(R Z7506 u110 110),Z922,Z922⟩,(R (R u37 (R Z1888 u5 5) 37) u38 38),Z3295,Z5820⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R Z6853 u118 118),(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1182,(R (R (R Z7813 u52 52) u104 104) u116 116),Z1182,Z1182⟩,Z2438,Z3613⟩,⟨⟨(R u91 Z546 91),(R (R Z7022 u70 70) u110 110),(R u91 Z546 91),(R u91 Z546 91)⟩,(R u91 Z1428 91),Z2841,Z3880⟩,⟨⟨Z739,(R Z7362 u104 104),Z739,Z739⟩,Z1606,Z3172,Z5115⟩,⟨⟨(R u91 Z971 91),(R (R (R Z7561 u52 52) u116 116) u118 118),(R u91 Z971 91),(R u91 Z971 91)⟩,(R (R (R Z2037 u8 8) u36 36) u38 38),Z3351,(R Z6084 u70 70)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z6893 u70 70) u104 104),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1227 u8 8),(R (R (R Z7849 u52 52) u116 116) u118 118),(R Z1227 u8 8),(R Z1227 u8 8)⟩,(R u44 Z2454 44),Z3690⟩,⟨⟨Z596,(R (R Z7078 u52 52) u116 116),Z596,Z596⟩,Z1502,Z2879,(R (R Z4753 u8 8) u72 72)⟩,⟨⟨Z777,Z7409,Z777,Z777⟩,Z1649,Z3233,(R Z5466 u36 36)⟩,⟨⟨Z1018,(R (R (R Z7674 u52 52) u110 110) u116 116),Z1018,Z1018⟩,(R Z2219 u108 108),Z3412,(R Z6464 u104 104)⟩⟩,⟨⟨⟨Z191,(R (R Z6938 u70 70) u104 104),Z191,Z191⟩,(R u10 Z1324 10),(R (R Z2589 u116 116) u118 118),Z3754⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R (R Z7141 u52 52) u116 116),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,Z1525,(R u121 Z2973 121),(R (R Z4838 u8 8) u72 72)⟩,⟨⟨Z830,(R (R Z7465 u104 104) u118 118),Z830,Z830⟩,(R Z1787 u36 36),Z3272,Z5587⟩,⟨⟨(R u21 Z1099 21),(R (R (R Z7719 u52 52) u110 110) u116 116),(R u21 Z1099 21),(R u21 Z1099 21)⟩,(R u37 Z2278 37),Z3469,(R (R (R Z6659 u52 52) u110 110) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z6740 u104 104),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1147 u70 70) u118 118),(R (R Z7793 u52 52) u116 116),(R (R Z1147 u70 70) u118 118),(R (R Z1147 u70 70) u118 118)⟩,Z2414,Z3563⟩,⟨⟨(R u1 Z417 1),(R (R Z7003 u70 70) u110 110),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u91 Z1393 91),Z2768,Z3835⟩,⟨⟨(R u10 Z690 10),(R Z7171 u118 118),(R u10 Z690 10),(R u10 Z690 10)⟩,(R u27 Z1566 27),(R Z3101 u108 108),Z5033⟩,⟨⟨Z930,(R Z7531 u104 104),Z930,Z930⟩,(R u37 Z1962 37),Z3310,Z5850⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z6858 u104 104),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1194,(R Z7817 u104 104),Z1194,Z1194⟩,(R u44 Z2442 44),Z3642⟩,⟨⟨(R u91 Z555 91),(R (R Z7026 u70 70) u110 110),(R u91 Z555 91),(R u91 Z555 91)⟩,Z1447,(R (R Z2856 u103 103) u117 117),Z3886⟩,⟨⟨Z752,(R (R Z7371 u104 104) u110 110),Z752,Z752⟩,Z1623,Z3178,Z5174⟩,⟨⟨(R u91 Z982 91),(R Z7640 u118 118),(R u91 Z982 91),(R u91 Z982 91)⟩,(R u121 Z2106 121),Z3372,(R (R (R Z6088 u52 52) u70 70) u116 116)⟩⟩,⟨⟨⟨Z141,(R (R Z6898 u70 70) u118 118),Z141,Z141⟩,Z1249,(R (R (R Z2483 u104 104) u108 108) u110 110),Z3696⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R (R Z7091 u52 52) u116 116),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,Z1506,(R (R Z2909 u104 104) u118 118),(R (R Z4764 u8 8) u72 72)⟩,⟨⟨(R Z801 u8 8),(R Z7438 u110 110),(R Z801 u8 8),(R Z801 u8 8)⟩,Z1653,Z3247,Z5478⟩,⟨⟨Z1029,(R (R (R Z7682 u52 52) u116 116) u118 118),Z1029,Z1029⟩,(R u44 Z2226 44),Z3418,(R Z6580 u110 110)⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R Z6947 u70 70),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,(R Z1354 u74 74),(R Z2616 u52 52),Z3763⟩,⟨⟨Z674,(R (R Z7146 u104 104) u110 110),Z674,Z674⟩,Z1534,(R u121 Z2977 121),(R (R Z4898 u8 8) u72 72)⟩,⟨⟨(R u65 Z859 65),(R (R (R Z7475 u52 52) u110 110) u116 116),(R u65 Z859 65),(R u65 Z859 65)⟩,Z1811,Z3277,Z5735⟩,⟨⟨(R u21 Z1103 21),(R (R Z7728 u52 52) u116 116),(R u21 Z1103 21),(R u21 Z1103 21)⟩,(R u37 Z2287 37),Z3475,(R (R Z6675 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6785 u104 104),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u21 Z1152 21),(R (R (R Z7805 u104 104) u110 110) u118 118),(R u21 Z1152 21),(R u21 Z1152 21)⟩,(R (R Z2429 u103 103) u109 109),Z3572⟩,⟨⟨(R u10 Z480 10),(R Z7007 u70 70),(R u10 Z480 10),(R u10 Z480 10)⟩,(R u27 Z1399 27),(R Z2778 u38 38),Z3859⟩,⟨⟨(R (R Z721 u70 70) u110 110),(R Z7312 u104 104),(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,(R u91 Z1585 91),(R u57 Z3111 57),Z5091⟩,⟨⟨Z935,(R (R Z7540 u104 104) u110 110),Z935,Z935⟩,(R u37 Z1972 37),Z3315,(R Z5955 u70 70)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z6862 u104 104),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1198 u85 85),(R (R (R (R Z7837 u52 52) u110 110) u116 116) u118 118),(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R u44 Z2446 44),Z3651⟩,⟨⟨Z565,(R (R (R (R Z7031 u52 52) u70 70) u116 116) u118 118),Z565,Z565⟩,Z1483,Z2861,(R (R Z4035 u8 8) u72 72)⟩,⟨⟨Z758,(R Z7375 u104 104),Z758,Z758⟩,Z1635,Z3197,Z5432⟩,⟨⟨Z995,(R (R Z7656 u52 52) u116 116),Z995,Z995⟩,(R u44 (R u10 Z2130 10) 44),Z3378,(R Z6139 u104 104)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z6923 u70 70),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,(R u57 (R u27 Z1267 27) 57),(R u121 Z2516 121),Z3742⟩,⟨⟨(R Z639 u5 5),(R Z7115 u118 118),(R Z639 u5 5),(R Z639 u5 5)⟩,Z1512,(R u121 Z2932 121),(R (R Z4784 u8 8) u72 72)⟩,⟨⟨Z810,Z7456,Z810,Z810⟩,(R u37 (R u1 Z1672 1) 37),Z3260,Z5491⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),(R Z7697 u104 104),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,(R u44 Z2233 44),Z3445,(R (R Z6608 u104 104) u110 110)⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),(R (R Z6956 u70 70) u118 118),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,(R u27 Z1364 27),(R Z2641 u116 116),Z3786⟩,⟨⟨(R u10 Z678 10),(R Z7150 u104 104),(R u10 Z678 10),(R u10 Z678 10)⟩,Z1546,(R u121 Z2982 121),Z4914⟩,⟨⟨Z898,(R (R Z7479 u52 52) u116 116),Z898,Z898⟩,(R (R Z1817 u97 97) u103 103),Z3281,Z5749⟩,⟨⟨Z1107,(R (R (R Z7772 u52 52) u104 104) u116 116),Z1107,Z1107⟩,Z2341,Z3498,(R (R (R Z6692 u52 52) u116 116) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z6722 u70 70),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1112,(R Z7785 u110 110),Z1112,Z1112⟩,(R Z2354 u38 38),Z3521⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),(R Z6977 u70 70),(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,(R u91 Z1382 91),(R u37 Z2706 37),Z3816⟩,⟨⟨(R u10 Z683 10),(R Z7161 u110 110),(R u10 Z683 10),(R u10 Z683 10)⟩,Z1553,(R u121 (R u91 Z3029 91) 121),(R Z5013 u36 36)⟩,⟨⟨Z911,Z7501,Z911,Z911⟩,(R u37 Z1882 37),Z3288,Z5789⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z6826 u118 118),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1173,(R Z7810 u104 104),Z1173,Z1173⟩,Z2435,Z3596⟩,⟨⟨(R u27 Z518 27),(R (R (R Z7013 u70 70) u104 104) u118 118),(R u27 Z518 27),(R u27 Z518 27)⟩,(R u91 Z1424 91),Z2829,Z3873⟩,⟨⟨Z728,Z7344,Z728,Z728⟩,(R u91 Z1596 91),(R u121 Z3144 121),Z5099⟩,⟨⟨(R u27 Z954 27),(R (R (R Z7553 u52 52) u110 110) u116 116),(R u27 Z954 27),(R u27 Z954 27)⟩,(R (R (R Z2034 u8 8) u36 36) u38 38),Z3327,(R (R Z6071 u70 70) u104 104)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6889 u70 70),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1222 u8 8),(R (R Z7845 u52 52) u116 116),(R Z1222 u8 8),(R Z1222 u8 8)⟩,Z2451,Z3668⟩,⟨⟨(R u44 (R u10 Z580 10) 44),(R Z7065 u118 118),(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,(R Z1499 u85 85),Z2873,(R (R Z4736 u8 8) u72 72)⟩,⟨⟨Z765,(R (R Z7393 u52 52) u116 116),Z765,Z765⟩,Z1646,Z3211,Z5462⟩,⟨⟨(R Z1014 u52 52),(R (R Z7664 u104 104) u118 118),(R Z1014 u52 52),(R Z1014 u52 52)⟩,Z2207,Z3386,(R Z6369 u104 104)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z6929 u70 70) u118 118),(R Z188 u72 72),(R Z188 u72 72)⟩,(R u121 (R u91 Z1295 91) 121),(R (R Z2565 u34 34) u52 52),Z3749⟩,⟨⟨(R Z665 u69 69),(R Z7137 u104 104),(R Z665 u69 69),(R Z665 u69 69)⟩,Z1519,(R u121 Z2945 121),(R (R Z4806 u8 8) u72 72)⟩,⟨⟨(R Z827 u72 72),(R (R Z7462 u104 104) u110 110),(R Z827 u72 72),(R Z827 u72 72)⟩,(R u98 (R Z1762 u97 97) 98),Z3269,(R Z5547 u36 36)⟩,⟨⟨(R u21 Z1096 21),Z7703,(R u21 Z1096 21),(R u21 Z1096 21)⟩,(R u44 (R Z2245 u36 36) 44),Z3463,(R (R (R Z6616 u52 52) u104 104) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z6727 u52 52) u70 70) u116 116),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R (R Z1144 u70 70) u85 85) u118 118),Z7789,(R (R (R Z1144 u70 70) u85 85) u118 118),(R (R (R Z1144 u70 70) u85 85) u118 118)⟩,Z2403,Z3545⟩,⟨⟨Z406,(R (R Z6986 u70 70) u110 110),Z406,Z406⟩,(R u91 Z1389 91),Z2755,Z3824⟩,⟨⟨Z687,(R (R (R Z7167 u52 52) u116 116) u118 118),Z687,Z687⟩,(R u27 Z1560 27),(R Z3074 u52 52),Z5022⟩,⟨⟨Z924,(R (R Z7508 u52 52) u116 116),Z924,Z924⟩,(R u37 Z1959 37),Z3303,Z5847⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6854,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1183,(R (R (R Z7814 u52 52) u104 104) u116 116),Z1183,Z1183⟩,Z2439,Z3615⟩,⟨⟨(R u91 Z548 91),(R (R (R (R Z7023 u52 52) u70 70) u110 110) u116 116),(R u91 Z548 91),(R u91 Z548 91)⟩,(R u91 Z1429 91),Z2850,Z3881⟩,⟨⟨Z747,Z7365,Z747,Z747⟩,Z1614,Z3173,Z5116⟩,⟨⟨(R u91 Z973 91),(R (R Z7562 u52 52) u116 116),(R u91 Z973 91),(R u91 Z973 91)⟩,Z2086,Z3352,(R (R (R Z6085 u52 52) u70 70) u116 116)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z6895 u70 70) u110 110),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1232,(R (R (R Z7850 u52 52) u116 116) u118 118),Z1232,Z1232⟩,Z2455,Z3691⟩,⟨⟨Z608,Z7083,Z608,Z608⟩,Z1503,Z2894,(R (R Z4755 u8 8) u72 72)⟩,⟨⟨Z781,(R Z7426 u104 104),Z781,Z781⟩,Z1650,Z3234,(R Z5470 u36 36)⟩,⟨⟨Z1021,(R (R Z7675 u110 110) u118 118),Z1021,Z1021⟩,(R Z2220 u108 108),Z3413,(R (R Z6478 u52 52) u116 116)⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z6940 u70 70) u110 110),(R Z192 u72 72),(R Z192 u72 72)⟩,Z1329,Z2594,Z3755⟩,⟨⟨Z671,(R Z7142 u118 118),Z671,Z671⟩,Z1526,(R u121 Z2974 121),(R (R Z4847 u8 8) u72 72)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z7466 u104 104),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R Z1788 u36 36),Z3273,Z5606⟩,⟨⟨(R u21 Z1100 21),(R (R Z7720 u110 110) u118 118),(R u21 Z1100 21),(R u21 Z1100 21)⟩,(R u37 Z2281 37),Z3470,(R (R (R Z6660 u52 52) u110 110) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z6770,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1148,(R Z7794 u118 118),Z1148,Z1148⟩,Z2415,Z3564⟩,⟨⟨(R u65 Z443 65),(R Z7004 u70 70),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u27 Z1395 27),(R Z2774 u38 38),Z3837⟩,⟨⟨Z691,Z7298,Z691,Z691⟩,(R u27 Z1570 27),(R (R Z3102 u108 108) u116 116),Z5039⟩,⟨⟨Z931,(R Z7533 u110 110),Z931,Z931⟩,(R u37 Z1969 37),Z3312,Z5851⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R (R Z6859 u52 52) u104 104) u116 116),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z1195 u85 85),(R (R (R Z7833 u52 52) u110 110) u116 116),(R Z1195 u85 85),(R Z1195 u85 85)⟩,Z2443,Z3644⟩,⟨⟨(R u91 Z557 91),(R (R (R Z7027 u52 52) u70 70) u116 116),(R u91 Z557 91),(R u91 Z557 91)⟩,(R u21 Z1455 21),(R Z2857 u103 103),Z3891⟩,⟨⟨Z753,(R Z7372 u104 104),Z753,Z753⟩,Z1626,Z3180,Z5188⟩,⟨⟨Z985,(R Z7652 u104 104),Z985,Z985⟩,Z2117,Z3373,(R (R Z6092 u70 70) u118 118)⟩⟩,⟨⟨⟨Z149,(R Z6900 u70 70),Z149,Z149⟩,(R Z1252 u72 72),(R (R Z2485 u104 104) u110 110),Z3703⟩,⟨⟨(R Z616 u108 108),Z7109,(R Z616 u108 108),(R Z616 u108 108)⟩,Z1507,(R (R (R Z2911 u104 104) u116 116) u118 118),(R (R Z4765 u8 8) u72 72)⟩,⟨⟨(R Z803 u8 8),(R (R Z7440 u52 52) u116 116),(R Z803 u8 8),(R Z803 u8 8)⟩,Z1656,Z3257,Z5481⟩,⟨⟨Z1032,(R (R Z7683 u52 52) u116 116),Z1032,Z1032⟩,(R u44 Z2227 44),Z3420,Z6584⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R Z6950 u70 70),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,(R Z1356 u74 74),(R Z2618 u52 52),Z3775⟩,⟨⟨Z675,(R Z7147 u104 104),Z675,Z675⟩,Z1536,(R u121 Z2978 121),(R (R Z4899 u8 8) u72 72)⟩,⟨⟨(R u65 Z866 65),(R (R Z7476 u110 110) u118 118),(R u65 Z866 65),(R u65 Z866 65)⟩,(R (R Z1813 u97 97) u103 103),Z3278,Z5736⟩,⟨⟨(R u21 Z1104 21),(R (R Z7729 u52 52) u116 116),(R u21 Z1104 21),(R u21 Z1104 21)⟩,(R u37 Z2291 37),Z3489,(R (R Z6676 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z6789 u52 52) u116 116),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1158,(R (R Z7806 u104 104) u110 110),Z1158,Z1158⟩,(R (R Z2430 u103 103) u109 109),Z3575⟩,⟨⟨(R u10 Z481 10),(R Z7008 u70 70),(R u10 Z481 10),(R u10 Z481 10)⟩,(R u27 Z1401 27),(R Z2779 u38 38),Z3860⟩,⟨⟨(R (R (R Z722 u70 70) u74 74) u110 110),(R (R Z7316 u52 52) u116 116),(R (R (R Z722 u70 70) u74 74) u110 110),(R (R (R Z722 u70 70) u74 74) u110 110)⟩,(R u91 Z1586 91),(R u57 Z3117 57),(R Z5092 u36 36)⟩,⟨⟨(R u27 Z938 27),(R Z7541 u104 104),(R u27 Z938 27),(R u27 Z938 27)⟩,(R u37 Z1973 37),Z3316,(R Z6038 u70 70)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z6870 u52 52) u110 110) u116 116),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1199,(R (R (R Z7838 u52 52) u110 110) u116 116),Z1199,Z1199⟩,(R u44 Z2447 44),Z3661⟩,⟨⟨(R u44 (R u10 Z569 10) 44),(R (R (R Z7032 u52 52) u70 70) u116 116),(R u44 (R u10 Z569 10) 44),(R u44 (R u10 Z569 10) 44)⟩,Z1489,Z2862,Z4095⟩,⟨⟨Z759,(R Z7376 u104 104),Z759,Z759⟩,Z1641,(R (R Z3205 u110 110) u118 118),Z5441⟩,⟨⟨Z1001,(R Z7657 u118 118),Z1001,Z1001⟩,(R u44 (R u10 Z2133 10) 44),Z3380,(R (R Z6156 u52 52) u116 116)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z6924 u70 70) u104 104),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,(R u57 (R u27 Z1269 27) 57),(R u121 Z2529 121),Z3743⟩,⟨⟨(R Z640 u5 5),Z7116,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1513,(R u121 Z2933 121),(R (R Z4797 u8 8) u72 72)⟩,⟨⟨Z816,(R (R Z7457 u52 52) u116 116),Z816,Z816⟩,(R u37 (R u1 Z1677 1) 37),Z3262,Z5504⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),(R Z7699 u110 110),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,(R u44 Z2235 44),Z3446,(R Z6612 u104 104)⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u8 8),(R Z6957 u70 70),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,(R u27 Z1377 27),(R Z2642 u116 116),Z3810⟩,⟨⟨Z679,(R Z7151 u104 104),Z679,Z679⟩,Z1547,(R u57 (R u27 Z3003 27) 57),Z4957⟩,⟨⟨Z904,Z7481,Z904,Z904⟩,(R u98 Z1848 98),Z3282,Z5751⟩,⟨⟨Z1108,(R (R Z7773 u104 104) u118 118),Z1108,Z1108⟩,Z2345,Z3508,(R (R Z6696 u52 52) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z6723 u70 70) u104 104),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1114,(R Z7786 u110 110),Z1114,Z1114⟩,(R Z2355 u38 38),Z3524⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z6978 u52 52) u70 70) u116 116),(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,(R u91 Z1385 91),(R u37 Z2708 37),Z3817⟩,⟨⟨(R u10 Z684 10),(R Z7162 u110 110),(R u10 Z684 10),(R u10 Z684 10)⟩,(R u27 Z1554 27),(R u121 (R u91 Z3038 91) 121),(R Z5014 u36 36)⟩,⟨⟨Z913,Z7503,Z913,Z913⟩,(R u37 Z1883 37),Z3291,Z5793⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R Z6848 u104 104),(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z1180,(R Z7811 u104 104),Z1180,Z1180⟩,(R u44 Z2436 44),Z3602⟩,⟨⟨(R u27 Z531 27),(R (R Z7014 u70 70) u104 104),(R u27 Z531 27),(R u27 Z531 27)⟩,(R u91 Z1426 91),Z2830,Z3875⟩,⟨⟨Z732,(R Z7347 u110 110),Z732,Z732⟩,(R u91 Z1597 91),Z3158,Z5100⟩,⟨⟨Z959,(R (R Z7557 u52 52) u116 116),Z959,Z959⟩,(R (R Z2035 u8 8) u38 38),Z3339,(R (R Z6078 u70 70) u110 110)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z6890 u70 70),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1224 u8 8),(R Z7846 u118 118),(R Z1224 u8 8),(R Z1224 u8 8)⟩,(R u44 Z2452 44),Z3670⟩,⟨⟨Z582,Z7073,Z582,Z582⟩,Z1500,Z2874,(R (R (R Z4741 u8 8) u36 36) u72 72)⟩,⟨⟨Z768,(R Z7403 u104 104),Z768,Z768⟩,Z1647,Z3219,Z5463⟩,⟨⟨(R Z1015 u52 52),(R Z7665 u104 104),(R Z1015 u52 52),(R Z1015 u52 52)⟩,Z2214,Z3388,(R Z6371 u104 104)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z6930 u70 70),(R Z189 u72 72),(R Z189 u72 72)⟩,(R u121 (R u91 Z1296 91) 121),(R u98 Z2577 98),Z3750⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R Z7139 u110 110),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,Z1520,(R u57 Z2950 57),(R (R Z4808 u8 8) u72 72)⟩,⟨⟨(R Z828 u72 72),(R Z7463 u104 104),(R Z828 u72 72),(R Z828 u72 72)⟩,Z1765,Z3270,Z5559⟩,⟨⟨(R u21 Z1097 21),Z7704,(R u21 Z1097 21),(R u21 Z1097 21)⟩,(R u44 Z2246 44),Z3465,(R (R (R Z6657 u52 52) u110 110) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z6728 u70 70) u118 118),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R Z1145 u70 70) u85 85) u118 118),(R (R (R Z7791 u52 52) u116 116) u118 118),(R (R (R Z1145 u70 70) u85 85) u118 118),(R (R (R Z1145 u70 70) u85 85) u118 118)⟩,Z2404,Z3546⟩,⟨⟨(R u10 (R u1 Z408 1) 10),(R (R (R Z6988 u52 52) u70 70) u116 116),(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,(R u91 Z1390 91),Z2757,Z3825⟩,⟨⟨(R u10 Z688 10),(R (R Z7169 u52 52) u116 116),(R u10 Z688 10),(R u10 Z688 10)⟩,(R u27 Z1564 27),(R (R Z3099 u108 108) u116 116),Z5026⟩,⟨⟨Z925,(R Z7509 u118 118),Z925,Z925⟩,(R u37 Z1960 37),Z3305,Z5848⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z6855,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1184,(R (R Z7815 u104 104) u118 118),Z1184,Z1184⟩,(R u44 Z2440 44),Z3616⟩,⟨⟨(R u91 Z550 91),(R (R (R Z7024 u70 70) u110 110) u118 118),(R u91 Z550 91),(R u91 Z550 91)⟩,(R u91 Z1430 91),(R (R Z2853 u103 103) u117 117),Z3883⟩,⟨⟨Z749,(R (R Z7366 u52 52) u116 116),Z749,Z749⟩,Z1620,Z3174,Z5127⟩,⟨⟨(R u91 Z977 91),(R (R Z7563 u52 52) u116 116),(R u91 Z977 91),(R u91 Z977 91)⟩,(R u121 Z2093 121),Z3353,(R (R (R Z6086 u52 52) u70 70) u116 116)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z6896 u70 70),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1240,Z2471,Z3692⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z7086,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,Z1504,(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R Z4756 u8 8) u72 72)⟩,⟨⟨(R Z798 u8 8),(R (R Z7430 u52 52) u116 116),(R Z798 u8 8),(R Z798 u8 8)⟩,Z1651,Z3245,Z5473⟩,⟨⟨Z1026,(R (R Z7678 u52 52) u116 116),Z1026,Z1026⟩,(R Z2221 u108 108),Z3415,(R Z6484 u118 118)⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R (R Z6942 u52 52) u70 70) u116 116),(R Z193 u72 72),(R Z193 u72 72)⟩,Z1344,Z2606,Z3756⟩,⟨⟨(R u10 Z672 10),Z7143,(R u10 Z672 10),(R u10 Z672 10)⟩,Z1527,(R u121 Z2975 121),(R (R Z4855 u8 8) u72 72)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z7467 u104 104),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1791,Z3274,Z5725⟩,⟨⟨(R u21 Z1101 21),(R (R Z7723 u52 52) u116 116),(R u21 Z1101 21),(R u21 Z1101 21)⟩,(R u37 Z2284 37),Z3472,(R (R Z6664 u110 110) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6771 u104 104),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u21 Z1150 21),(R (R Z7803 u104 104) u110 110),(R u21 Z1150 21),(R u21 Z1150 21)⟩,Z2418,Z3566⟩,⟨⟨(R u65 Z450 65),(R (R (R Z7005 u52 52) u70 70) u116 116),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u27 Z1397 27),(R Z2776 u38 38),Z3841⟩,⟨⟨Z700,(R (R Z7303 u52 52) u116 116),Z700,Z700⟩,(R u27 Z1572 27),(R (R Z3103 u108 108) u116 116),Z5089⟩,⟨⟨Z932,(R (R Z7535 u52 52) u116 116),Z932,Z932⟩,(R u37 Z1970 37),Z3313,Z5870⟩⟩,⟨⟨⟨Z88,(R (R Z6860 u104 104) u118 118),Z88,Z88⟩,⟨(R Z1196 u85 85),(R Z7835 u110 110),(R Z1196 u85 85),(R Z1196 u85 85)⟩,Z2444,Z3645⟩,⟨⟨(R u91 Z558 91),(R (R Z7028 u70 70) u118 118),(R u91 Z558 91),(R u91 Z558 91)⟩,Z1470,(R (R Z2858 u103 103) u117 117),(R (R Z3979 u8 8) u72 72)⟩,⟨⟨Z754,(R (R (R Z7373 u52 52) u104 104) u116 116),Z754,Z754⟩,Z1628,Z3181,Z5390⟩,⟨⟨Z989,(R Z7654 u110 110),Z989,Z989⟩,(R u44 Z2118 44),Z3375,(R Z6100 u70 70)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z6920 u70 70),(R Z162 u8 8),(R Z162 u8 8)⟩,(R Z1253 u72 72),(R (R (R Z2487 u104 104) u108 108) u110 110),Z3727⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R Z7110 u104 104),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,Z1508,(R u57 Z2929 57),(R (R Z4766 u8 8) u72 72)⟩,⟨⟨Z804,(R Z7453 u104 104),Z804,Z804⟩,Z1657,Z3258,Z5485⟩,⟨⟨(R Z1037 u116 116),(R (R Z7684 u52 52) u116 116),(R Z1037 u116 116),(R Z1037 u116 116)⟩,(R u44 Z2229 44),Z3441,(R (R Z6588 u52 52) u116 116)⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),(R (R Z6951 u70 70) u104 104),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,(R Z1357 u74 74),Z2632,Z3776⟩,⟨⟨(R u10 Z676 10),(R (R (R Z7148 u52 52) u104 104) u116 116),(R u10 Z676 10),(R u10 Z676 10)⟩,Z1540,(R u121 Z2979 121),(R (R Z4900 u8 8) u72 72)⟩,⟨⟨(R Z878 u85 85),(R Z7477 u110 110),(R Z878 u85 85),(R Z878 u85 85)⟩,(R (R Z1814 u97 97) u103 103),Z3279,Z5737⟩,⟨⟨(R u21 Z1105 21),(R (R Z7770 u104 104) u110 110),(R u21 Z1105 21),(R u21 Z1105 21)⟩,(R u37 Z2294 37),Z3495,(R Z6680 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z6790 u118 118),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 Z1160 21),(R (R Z7807 u104 104) u110 110),(R u21 Z1160 21),(R u21 Z1160 21)⟩,(R (R Z2432 u103 103) u109 109),Z3589⟩,⟨⟨(R u10 Z482 10),(R (R (R Z7010 u70 70) u104 104) u110 110),(R u10 Z482 10),(R u10 Z482 10)⟩,(R u27 Z1402 27),Z2806,Z3861⟩,⟨⟨(R (R (R Z723 u70 70) u74 74) u110 110),Z7318,(R (R (R Z723 u70 70) u74 74) u110 110),(R (R (R Z723 u70 70) u74 74) u110 110)⟩,(R u91 Z1590 91),(R u57 Z3118 57),Z5093⟩,⟨⟨(R u27 Z941 27),(R (R (R Z7542 u52 52) u104 104) u116 116),(R u27 Z941 27),(R u27 Z941 27)⟩,(R u37 Z1974 37),Z3317,(R Z6040 u70 70)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z6874 u52 52) u116 116),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1200 u85 85),(R (R (R Z7839 u52 52) u110 110) u116 116),(R Z1200 u85 85),(R Z1200 u85 85)⟩,(R u44 Z2448 44),Z3663⟩,⟨⟨Z570,(R (R (R Z7033 u52 52) u70 70) u116 116),Z570,Z570⟩,(R Z1494 u85 85),Z2863,Z4187⟩,⟨⟨Z760,(R (R (R Z7384 u52 52) u110 110) u116 116),Z760,Z760⟩,Z1642,(R (R Z3208 u110 110) u118 118),Z5443⟩,⟨⟨(R Z1011 u52 52),(R (R Z7661 u104 104) u110 110),(R Z1011 u52 52),(R Z1011 u52 52)⟩,(R (R (R Z2166 u74 74) u108 108) u110 110),Z3382,Z6168⟩⟩,⟨⟨⟨Z176,(R (R Z6926 u70 70) u110 110),Z176,Z176⟩,(R u57 (R u27 Z1270 27) 57),Z2541,Z3745⟩,⟨⟨(R Z642 u5 5),Z7119,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1514,(R u121 Z2939 121),(R (R Z4801 u8 8) u72 72)⟩,⟨⟨Z822,(R Z7458 u118 118),Z822,Z822⟩,(R u37 (R u1 Z1678 1) 37),Z3264,Z5506⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),Z7700,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,(R u44 Z2236 44),Z3447,(R (R (R Z6613 u52 52) u104 104) u116 116)⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),(R Z6973 u70 70),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,(R u91 Z1379 91),(R Z2644 u116 116),Z3811⟩,⟨⟨Z680,(R Z7158 u110 110),Z680,Z680⟩,Z1548,(R u57 (R u27 Z3012 27) 57),Z4958⟩,⟨⟨Z906,Z7482,Z906,Z906⟩,(R (R (R Z1869 u104 104) u108 108) u116 116),Z3283,(R Z5761 u36 36)⟩,⟨⟨Z1109,(R Z7774 u104 104),Z1109,Z1109⟩,(R Z2350 u38 38),Z3510,(R Z6713 u70 70)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18246 ok18246)
