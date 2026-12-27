import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1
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
private def s28546 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3178833) (lf 155655) (lf 155655)) (node (lf 12685025453) (lf 9298167903037351002136) (lf 12685025453) (lf 12685025453)) (node (lf 6376005711) (lf 8781370829800298774536) (lf 6376005711) (lf 6376005711)) (lf 140203907735759)) (node (node (lf 14161240211) (lf 107213927612460) (lf 14161240211) (lf 14161240211)) (node (lf 11363716799950966136882) (lf 131956429357152) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14967070875) (lf 8781496940485470027802) (lf 14967070875) (lf 14967070875)) (lf 991351)) (node (node (lf 10805813403) (lf 1144021519816441908) (lf 10805813403) (lf 10805813403)) (node (lf 33539064504349) (lf 87966299349024) (lf 33539064504349) (lf 33539064504349)) (node (lf 8657838173) (lf 846773492338098224) (lf 8657838173) (lf 8657838173)) (lf 2089087)) (node (node (lf 8265006124671490523280) (lf 109961632940060) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 96718788228421268288241712) (lf 1071965574978715718) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 136904835915977) (lf 1071965570347958342) (lf 136904835915977) (lf 136904835915977)) (lf 3178765))) (node (node (node (lf 1237127) (lf 3318163) (lf 1237127) (lf 1237127)) (node (lf 12819243183) (lf 1080990364875931676) (lf 12819243183) (lf 12819243183)) (node (lf 22549364817) (lf 8781496930589865377800) (lf 22549364817) (lf 22549364817)) (lf 141303419363505)) (node (node (lf 2080563219) (lf 878307490654584856) (lf 2080563219) (lf 2080563219)) (node (lf 1515687) (lf 1117024664016584800) (lf 1515687) (lf 1515687)) (node (lf 123709890928797) (lf 8707863086577828479002) (lf 123709890928797) (lf 123709890928797)) (lf 1153058410315186360)) (node (node (lf 10805829787) (lf 1144021520621748288) (lf 10805829787) (lf 10805829787)) (node (lf 106115557187757) (lf 891811144321777712) (lf 106115557187757) (lf 106115557187757)) (node (lf 140752589668512) (lf 1044931877553176624) (lf 140752589668512) (lf 140752589668512)) (lf 2105473)) (node (node (lf 11342766215) (lf 1008908580776837178) (lf 11342766215) (lf 11342766215)) (node (lf 141300197695649) (lf 129754385449040) (lf 141300197695649) (lf 141300197695649)) (node (lf 9150666052579047833768) (lf 9445804931310846591046) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3326241))) (node (node (node (lf 110511187435657) (lf 3285391) (lf 110511187435657) (lf 110511187435657)) (node (lf 106114751783085) (lf 1080962878158569516) (lf 106114751783085) (lf 106114751783085)) (node (lf 6376054855) (lf 8781641045777941495816) (lf 6376054855) (lf 6376054855)) (lf 2007267)) (node (node (lf 12416458905) (lf 1135014318951071772) (lf 12416458905) (lf 12416458905)) (node (lf 4362543145) (lf 1112492471180820488) (lf 4362543145) (lf 4362543145)) (node (lf 53332690001951) (lf 8560136014899087638560) (lf 53332690001951) (lf 53332690001951)) (lf 70926889607277)) (node (node (lf 53328528793625) (lf 131955758227542) (lf 53328528793625) (lf 53328528793625)) (node (lf 9298010295745849426076) (lf 1153018270220443696) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 16443613413) (lf 9445804919216218685488) (lf 16443613413) (lf 16443613413)) (lf 141304359002305)) (node (node (lf 97318121824393) (lf 1117015862554853472) (lf 97318121824393) (lf 97318121824393)) (node (lf 1468220762757849094) (lf 1071977669606621276) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 1941613) (lf 8560289170271767347292) (lf 1941613) (lf 1941613)) (lf 3359031))) (node (node (node (lf 95668115996806) (lf 3375485) (lf 95668115996806) (lf 95668115996806)) (node (lf 132504104607889) (lf 9298167915131978907694) (lf 132504104607889) (lf 132504104607889)) (node (lf 6510256153) (lf 8707583863400931000346) (lf 6510256153) (lf 6510256153)) (lf 8389566549)) (node (node (lf 981871590655615122) (lf 878307491996762156) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1531963) (lf 84667764465690) (lf 1531963) (lf 1531963)) (node (lf 9371954918371161194654) (lf 1153009474127659040) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 139105067049149)) (node (node (lf 123705863954577) (lf 136355549569144) (lf 123705863954577) (lf 123705863954577)) (node (lf 17114341567) (lf 1062952878165819452) (lf 17114341567) (lf 17114341567)) (node (lf 9076870068535266164902) (lf 8781641074365243818044) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 141303419248833)) (node (node (lf 12483674284) (lf 8264952076524132401176) (lf 12483674284) (lf 12483674284)) (node (lf 876635) (lf 7305604282303086018568) (lf 876635) (lf 876635)) (node (lf 9298240007368015970476) (lf 9445804952201567518828) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3522881)))) (node (node (node (node (lf 1597587) (lf 3293521) (lf 1597587) (lf 1597587)) (node (lf 1433647) (lf 9371657643955939688476) (lf 1433647) (lf 1433647)) (node (lf 7449862223) (lf 792708306576998408) (lf 7449862223) (lf 7449862223)) (lf 140203773452463)) (node (node (lf 12147990681) (lf 107215269789760) (lf 12147990681) (lf 12147990681)) (node (lf 1515701) (lf 136355549610104) (lf 1515701) (lf 1515701)) (node (lf 51133398294557) (lf 8191246166121964421146) (lf 51133398294557) (lf 51133398294557)) (lf 2040055)) (node (node (lf 121508719730843) (lf 1116999922454822970) (lf 121508719730843) (lf 121508719730843)) (node (lf 35738221977645) (lf 990879885126164512) (lf 35738221977645) (lf 35738221977645)) (node (lf 70925010313249) (lf 8707709976285125509168) (lf 70925010313249) (lf 70925010313249)) (lf 115457138711704186634616894)) (node (node (lf 12081004712) (lf 131951865495580) (lf 12081004712) (lf 12081004712)) (node (lf 106115691421857) (lf 1153057307581481030) (lf 106115691421857) (lf 106115691421857)) (node (lf 132506789388489) (lf 8707854103567829532742) (lf 132506789388489) (lf 132506789388489)) (lf 3293453))) (node (node (node (lf 13356032135) (lf 3457381) (lf 13356032135) (lf 13356032135)) (node (lf 1564847) (lf 8264916051025648255006) (lf 1564847) (lf 1564847)) (node (lf 14698602707) (lf 8191246156226359771144) (lf 14698602707) (lf 14698602707)) (lf 141303419314353)) (node (node (lf 10671546515) (lf 1008913529116033048) (lf 10671546515) (lf 10671546515)) (node (lf 1466535) (lf 1117024664285020260) (lf 1466535) (lf 1466535)) (node (lf 139103053717709) (lf 7305703374689027883040) (lf 139103053717709) (lf 139103053717709)) (lf 8389615675)) (node (node (lf 14966595743) (lf 125357748936804) (lf 14966595743) (lf 14966595743)) (node (lf 103916399599773) (lf 135801497845808) (lf 103916399599773) (lf 103916399599773)) (node (lf 15772475619) (lf 8191345257408394657840) (lf 15772475619) (lf 15772475619)) (lf 70927023808609)) (node (node (lf 15503515783) (lf 1116998270368809024) (lf 15503515783) (lf 15503515783)) (node (lf 9445602264933595545760) (lf 130853897093200) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8255283307) (lf 1071977664975962192) (lf 8255283307) (lf 8255283307)) (lf 3522857))) (node (node (node (lf 900803498022609030) (lf 3391859) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 97318524493969) (lf 131954818514988) (lf 97318524493969) (lf 97318524493969)) (node (lf 1108007568553951430) (lf 8707908112678497615880) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2023603)) (node (node (lf 1269787) (lf 109964250300446) (lf 1269787) (lf 1269787)) (node (lf 8120639529) (lf 74774777298952) (lf 8120639529) (lf 8120639529)) (node (lf 105785658228184424664186958) (lf 891800692518862880) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 70926889492541)) (node (node (lf 53330676293657) (lf 1026943873429831776) (lf 53330676293657) (lf 53330676293657)) (node (lf 4362592303) (lf 103359462211635) (lf 4362592303) (lf 4362592303)) (node (lf 108203214782563847118798886) (lf 8560181066288524214332) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 141304358904033)) (node (node (lf 11879653513) (lf 131956831551590) (lf 11879653513) (lf 11879653513)) (node (lf 7896134315035445444742) (lf 1153057309057876060) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1639370194860933164) (lf 8781695135152958406748) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3522871))) (node (node (node (lf 113261375897734) (lf 3539325) (lf 113261375897734) (lf 113261375897734)) (node (lf 8855301943827497320592) (lf 1080969476167958586) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1794139) (lf 792718202181648410) (lf 1794139) (lf 1794139)) (lf 7852433461)) (node (node (lf 1286173) (lf 1116999921515298860) (lf 1286173) (lf 1286173)) (node (lf 12819341499) (lf 990890334647713818) (lf 12819341499) (lf 12819341499)) (node (lf 1843297) (lf 8781641058972081029152) (lf 1843297) (lf 1843297)) (lf 141304224653501)) (node (node (lf 106113677893777) (lf 1144050657881211000) (lf 106113677893777) (lf 106113677893777)) (node (lf 12819226783) (lf 1112519962461585468) (lf 12819226783) (lf 12819226783)) (node (lf 57731273498665) (lf 8781650081564498575420) (lf 57731273498665) (lf 57731273498665)) (lf 9482770506746634698944)) (node (node (lf 15704998062) (lf 963880281621315608) (lf 15704998062) (lf 15704998062)) (node (lf 1794253) (lf 8559982879317617229832) (lf 1794253) (lf 1794253)) (lf 69826438324271) (lf 3227973)))) (node (node (node (node (lf 2617319431) (lf 3195229) (lf 2617319431) (lf 2617319431)) (node (lf 11142328850567662002214) (lf 1080969474154692636) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 16040845519) (lf 8781442887394336833544) (lf 16040845519) (lf 16040845519)) (lf 9372026984762365821102)) (node (node (lf 98966516727954) (lf 123158389719136) (lf 98966516727954) (lf 98966516727954)) (node (lf 16443220149) (lf 9150548947436481200212) (lf 16443220149) (lf 16443220149)) (node (lf 68725718556701) (lf 999883785980477466) (lf 68725718556701) (lf 68725718556701)) (lf 2039929)) (node (node (lf 14832607389) (lf 954870336271843392) (lf 14832607389) (lf 14832607389)) (node (lf 68723839311901) (lf 1112516662047604768) (lf 68723839311901) (lf 68723839311901)) (node (lf 70925010214945) (lf 8117459201921619902512) (lf 70925010214945) (lf 70925010214945)) (lf 141304358887647)) (node (node (lf 125356406571176) (lf 131952670801960) (lf 125356406571176) (lf 125356406571176)) (node (lf 106115557171377) (lf 135804450734160) (lf 106115557171377) (lf 106115557171377)) (node (lf 128108474212521) (lf 8707863110767084290118) (lf 128108474212521) (lf 128108474212521)) (lf 3490077))) (node (node (node (lf 145138219294726) (lf 3539303) (lf 145138219294726) (lf 145138219294726)) (node (lf 1450033) (lf 1080987066475216926) (lf 1450033) (lf 1450033)) (node (lf 696403) (lf 990866690986868744) (lf 696403) (lf 696403)) (lf 1153054011731804336)) (node (node (lf 7895918115861830975622) (lf 1144021517937393688) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2023615) (lf 1144052859924365436) (lf 2023615) (lf 2023615)) (node (lf 9298167940976811344076) (lf 8560081971703559094304) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 16980599003)) (node (node (lf 14966579351) (lf 138551888470140) (lf 14966579351) (lf 14966579351)) (node (lf 106115557073053) (lf 999895880608145456) (lf 106115557073053) (lf 106115557073053)) (node (lf 7315726437) (lf 8560289146082511536176) (lf 7315726437) (lf 7315726437)) (lf 70926889590849)) (node (node (lf 31339370061833) (lf 123158725263456) (lf 31339370061833) (lf 31339370061833)) (node (lf 1630403) (lf 140749501890640) (lf 1630403) (lf 1630403)) (node (lf 15906726115) (lf 1071978764487606352) (lf 15906726115) (lf 15906726115)) (lf 3457327))) (node (node (node (lf 2195500) (lf 3252619) (lf 2195500) (lf 2195500)) (node (lf 132503030849681) (lf 9371909854331165917228) (lf 132503030849681) (lf 132503030849681)) (node (lf 9076798001593970114710) (lf 9445804897225986129928) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1859795)) (node (node (lf 10404368998033204142098) (lf 1144021518340046878) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12416622745) (lf 1153057303420731400) (lf 12416622745) (lf 12416622745)) (node (lf 140202833862871) (lf 8707755003485306273824) (lf 140202833862871) (lf 140202833862871)) (lf 114852675792889672658419804)) (node (node (lf 10625756967207516225560) (lf 1135030264486920288) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 4228341791) (lf 990895278289027123) (lf 4228341791) (lf 4228341791)) (node (lf 131407277777095) (lf 990895278289190972) (lf 131407277777095) (lf 131407277777095)) (lf 141304224751841)) (node (node (lf 15637749897) (lf 1144050654458658936) (lf 15637749897) (lf 15637749897)) (node (lf 15570903238) (lf 1112518865902731368) (lf 15570903238) (lf 15570903238)) (node (lf 139104127639725) (lf 8707908159957497610334) (lf 139104127639725) (lf 139104127639725)) (lf 3473723))) (node (node (node (lf 97317584773257) (lf 3441023) (lf 97317584773257) (lf 97317584773257)) (node (lf 434227) (lf 1080987068756918336) (lf 434227) (lf 434227)) (node (lf 6376087579) (lf 8781442897289941483546) (lf 6376087579) (lf 6376087579)) (lf 16712114357)) (node (node (lf 4093878299) (lf 1116999921649516590) (lf 4093878299) (lf 4093878299)) (node (lf 12819325083) (lf 1071941381091909658) (lf 12819325083) (lf 12819325083)) (node (lf 53332690051105) (lf 8781650066171335786528) (lf 53332690051105) (lf 53332690051105)) (lf 139104664395965)) (node (node (lf 123705863905425) (lf 1008889889079164952) (lf 123705863905425) (lf 123705863905425)) (node (lf 35738356260913) (lf 108863664291910) (lf 35738356260913) (lf 35738356260913)) (node (lf 1621353597059760168) (lf 9445777904215524180028) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3252619)) (node (node (lf 7315267629) (lf 8265096191712208519192) (lf 7315267629) (lf 7315267629)) (node (lf 1925327) (lf 6493974564656153624584) (lf 1925327) (lf 1925327)) (lf 13503584176538450182190) (lf 3162439)))) (node (node (node (node (lf 1122439) (lf 3162463) (lf 1122439) (lf 1122439)) (node (lf 1450159) (lf 8265105201110486532124) (lf 1450159) (lf 1450159)) (node (lf 184724396580942) (lf 8117414143935113560072) (lf 184724396580942) (lf 184724396580942)) (lf 141303419363565)) (node (node (lf 116560313417880) (lf 136352529252472) (lf 116560313417880) (lf 116560313417880)) (node (lf 417815) (lf 9150621006130030886998) (lf 417815) (lf 417815)) (node (lf 12839492374438441811996) (lf 1153006175592775706) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 1153058410315284712)) (node (node (lf 52229017165847) (lf 1035935129564659776) (lf 52229017165847) (lf 52229017165847)) (node (lf 95507501207548606221221916) (lf 1112519960582537248) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 141302345474209) (lf 8781541988576371720240) (lf 141302345474209) (lf 141302345474209)) (lf 9445881521099734106302)) (node (node (lf 6912548903) (lf 109962840899630) (lf 6912548903) (lf 6912548903)) (node (lf 141300197728433) (lf 135804584968272) (lf 141300197728433) (lf 141300197728433)) (node (lf 136904835670185) (lf 8781695123058330501190) (lf 136904835670185) (lf 136904835670185)) (lf 3490079))) (node (node (node (lf 110510650499207) (lf 3244397) (lf 110510650499207) (lf 110510650499207)) (node (lf 35737416605737) (lf 1080989266169593896) (lf 35737416605737) (lf 35737416605737)) (node (lf 16443482325) (lf 1071931485487497224) (lf 16443482325) (lf 16443482325)) (lf 1007667)) (node (node (lf 3825410057) (lf 954870333855924252) (lf 3825410057) (lf 3825410057)) (node (lf 4362543157) (lf 806229004821676040) (lf 4362543157) (lf 4362543157)) (node (lf 9298154428528259072156) (lf 7305757417884556427296) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 17114816699)) (node (node (lf 18144022470681) (lf 131955624009812) (lf 18144022470681) (lf 18144022470681)) (node (lf 139100905906333) (lf 1112518862144634928) (lf 139100905906333) (lf 139100905906333)) (node (lf 15638241507) (lf 8781695110963702595632) (lf 15638241507) (lf 15638241507)) (lf 14167680482238421270592)) (node (node (lf 10920940896786378440712) (lf 1008922874427998292) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 2654308) (lf 1112511168515915868) (lf 2654308) (lf 2654308)) (node (lf 16846282987) (lf 1153049056546455632) (lf 16846282987) (lf 16846282987)) (lf 3391797))) (node (node (node (lf 11745353873) (lf 3449251) (lf 11745353873) (lf 11745353873)) (node (lf 132503030833297) (lf 1135039059036438572) (lf 132503030833297) (lf 132503030833297)) (node (lf 8120967255) (lf 720660608143589402) (lf 8120967255) (lf 8120967255)) (lf 8389599349)) (node (node (lf 102815008792731) (lf 1008913530189774888) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711688377) (lf 792718200235491354) (lf 16711688377) (lf 16711688377)) (node (lf 140202699579551) (lf 999887084515360800) (lf 140202699579551) (lf 140202699579551)) (lf 141304224768237)) (node (node (lf 88521357598865) (lf 1135032463510175844) (lf 88521357598865) (lf 88521357598865)) (node (lf 8523341855) (lf 999902483382517820) (lf 8523341855) (lf 8523341855)) (node (lf 131407143297191) (lf 1071960072789819452) (lf 131407143297191) (lf 131407143297191)) (lf 141304224555201)) (node (node (lf 128105521160329) (lf 8264843990133075312664) (lf 128105521160329) (lf 128105521160329)) (node (lf 127556839325832) (lf 1153057310131617900) (lf 127556839325832) (lf 127556839325832)) (node (lf 132507057627309) (lf 9445804944504986124382) (lf 132507057627309) (lf 132507057627309)) (lf 3350935))) (node (node (node (lf 1237139) (lf 107212585435160) (lf 1237139) (lf 1237139)) (node (lf 1482931) (lf 1144046259633373248) (lf 1482931) (lf 1482931)) (node (lf 16846135515) (lf 8117414153830718210074) (lf 16846135515) (lf 16846135515)) (lf 16443547861)) (node (node (lf 6241394717) (lf 1008913530995081268) (lf 6241394717) (lf 6241394717)) (node (lf 35738222026805) (lf 1112485875721568288) (lf 35738222026805) (lf 35738222026805)) (node (lf 70925010329681) (lf 9445777888822361391136) (lf 70925010329681) (lf 70925010329681)) (lf 9445872513900345000124)) (node (node (lf 8264866511433774596240) (lf 1143997877900525592) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 70922862567457) (lf 1112516664597741638) (lf 70922862567457) (lf 70922862567457)) (node (lf 128108608659625) (lf 990900775847329862) (lf 128108608659625) (lf 128108608659625)) (lf 3178761)) (node (node (lf 15906250925) (lf 8412724187497681911832) (lf 15906250925) (lf 15906250925)) (node (lf 1053962173398220994) (lf 8117288043145546956808) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 110621361574202983892762670) (lf 3162443))))) (node (node (node (node (node (lf 141839281831942) (lf 3211601) (lf 141839281831942) (lf 141839281831942)) (node (lf 15906250925) (lf 9371954879332323426328) (lf 15906250925) (lf 15906250925)) (node (lf 7449747535) (lf 9445453616455050592264) (lf 7449747535) (lf 7449747535)) (lf 140203907735727)) (node (node (lf 12147957907) (lf 107214061830190) (lf 12147957907) (lf 12147957907)) (node (lf 1387172460663054386) (lf 1117015866312949856) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 14698569883) (lf 9445579727140221845530) (lf 14698569883) (lf 14698569883)) (lf 1040503)) (node (node (lf 121506840682651) (lf 878307492936286266) (lf 121506840682651) (lf 121506840682651)) (node (lf 68723570860085) (lf 98417028759584) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510321697) (lf 8117414165925346115632) (lf 6510321697) (lf 6510321697)) (lf 70927023726687)) (node (node (lf 12148121769) (lf 954848892573876252) (lf 12148121769) (lf 12148121769)) (node (lf 96718788228421268288241696) (lf 1071965570952183878) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 136904835915945) (lf 1153030364848586822) (lf 136904835915945) (lf 136904835915945)) (lf 3195149))) (node (node (node (lf 1368199) (lf 3514795) (lf 1368199) (lf 1368199)) (node (lf 131404458762415) (lf 1117024659453181980) (lf 131404458762415) (lf 131404458762415)) (node (lf 5839167571) (lf 9445579717244617195528) (lf 5839167571) (lf 5839167571)) (lf 141303419347177)) (node (node (lf 5838725143) (lf 109964250251288) (lf 5838725143) (lf 5838725143)) (node (lf 1515671) (lf 1135039062526099552) (lf 1515671) (lf 1515671)) (node (lf 139103322218701) (lf 8707908122574102265882) (lf 139103322218701) (lf 139103322218701)) (lf 2056315)) (node (node (lf 122606352326811) (lf 116561655914580) (lf 122606352326811) (lf 122606352326811)) (node (lf 106115557187741) (lf 96762392371248) (lf 106115557187741) (lf 106115557187741)) (node (lf 140752589652128) (lf 1062946276331094064) (lf 140752589652128) (lf 140752589652128)) (lf 70927023841401)) (node (node (lf 15503532199) (lf 109964048859200) (lf 15503532199) (lf 15503532199)) (node (lf 141300197630113) (lf 129750358917200) (lf 141300197630113) (lf 141300197630113)) (node (lf 9150666052578913616040) (lf 999920069864292432) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3375401))) (node (node (node (lf 110512261177481) (lf 3309935) (lf 110512261177481) (lf 110512261177481)) (node (lf 97318524526737) (lf 900825490133614636) (lf 97318524526737) (lf 97318524526737)) (node (lf 52232641470535) (lf 9445723832432693313544) (lf 52232641470535) (lf 52232641470535)) (lf 2007251)) (node (node (lf 12416393353) (lf 1144021518205829148) (lf 12416393353) (lf 12416393353)) (node (lf 4362543129) (lf 891811141637423112) (lf 4362543129) (lf 4362543129)) (node (lf 69825498701855) (lf 8707709967489032486944) (lf 69825498701855) (lf 69825498701855)) (lf 68727732019293)) (node (node (lf 53330676293663) (lf 1117010368419266646) (lf 53330676293663) (lf 53330676293663)) (node (lf 9298023808193998979228) (lf 1153019922709741616) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1099008067021611234) (lf 891816085681651772) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 141304358969585)) (node (node (lf 128104984289447) (lf 1135030261064368224) (lf 128104984289447) (lf 128104984289447)) (node (lf 1468229558850871302) (lf 1071977665580089436) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 59930565189677) (lf 8707863122861712195676) (lf 59930565189677) (lf 59930565189677)) (lf 3408183))) (node (node (node (lf 113260302041222) (lf 3391869) (lf 113260302041222) (lf 113260302041222)) (node (lf 7084346957107568115856) (lf 1080969475765305396) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 8120868889) (lf 8781370839695903424538) (lf 8120868889) (lf 8120868889)) (lf 8389566517)) (node (node (lf 981886983952629915) (lf 109964250415148) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 34638710399003) (lf 98416626106394) (lf 34638710399003) (lf 34638710399003)) (node (lf 9371954918371161129118) (lf 8191345248612301635616) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 141304224719085)) (node (node (lf 123708011454623) (lf 138554572824700) (lf 123708011454623) (lf 123708011454623)) (node (lf 12819325103) (lf 1062952874139287612) (lf 12819325103) (lf 12819325103)) (node (lf 9076870067985174806694) (lf 9445723861019995635772) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 9482770506747171700960)) (node (node (lf 15704899756) (lf 8264979098121896673304) (lf 15704899756) (lf 15704899756)) (node (lf 181426532859982) (lf 693629114774667272) (lf 181426532859982) (lf 181426532859982)) (lf 9298226494919463764140) (lf 3547567)))) (node (node (node (node (lf 13020315782) (lf 3342673) (lf 13020315782) (lf 13020315782)) (node (lf 61027123601455) (lf 9297933718055750565916) (lf 61027123601455) (lf 61027123601455)) (node (lf 14966972615) (lf 8117360100739585015816) (lf 14966972615) (lf 14966972615)) (lf 9372026984762366017742)) (node (node (lf 14295474329) (lf 13423370384) (lf 14295474329) (lf 14295474329)) (node (lf 16443187381) (lf 138554572865660) (lf 16443187381) (lf 16443187381)) (node (lf 68725987057749) (lf 8707755000186771390490) (lf 68725987057749) (lf 68725987057749)) (lf 2089207)) (node (node (lf 12684894365) (lf 1135014320964337722) (lf 12684894365) (lf 12684894365)) (node (lf 68723839311925) (lf 990890335050367008) (lf 68723839311925) (lf 68723839311925)) (node (lf 8657838161) (lf 8781496952580097933360) (lf 8657838161) (lf 8657838161)) (lf 115457101795695841518534718)) (node (node (lf 15302230184) (lf 1116978479159509020) (lf 15302230184) (lf 15302230184)) (node (lf 106115691323553) (lf 120952453726259) (lf 106115691323553) (lf 106115691323553)) (node (lf 132506789388457) (lf 8781641079862801956934) (lf 132506789388457) (lf 132506789388457)) (lf 3326221))) (node (node (node (lf 1122313) (lf 3359079) (lf 1122313) (lf 1122313)) (node (lf 1958063) (lf 9371720695450234617886) (lf 1958063) (lf 1958063)) (node (lf 14430134419) (lf 8707754990291166740488) (lf 14430134419) (lf 14430134419)) (lf 1153054011731837160)) (node (node (lf 14429642899) (lf 131954482806808) (lf 14429642899) (lf 14429642899)) (node (lf 1466519) (lf 1117024664419237990) (lf 1466519) (lf 1466519)) (node (lf 121510330736797) (lf 792721500716531744) (lf 121510330736797) (lf 121510330736797)) (lf 8523833435)) (node (node (lf 10671579287) (lf 126457260564582) (lf 10671579287) (lf 10671579287)) (node (lf 106115557138605) (lf 990888681219186736) (lf 106115557138605) (lf 106115557138605)) (node (lf 1053968771944571074) (lf 8707854091473201627184) (lf 1053968771944571074) (lf 1053968771944571074)) (lf 70927023808577)) (node (node (lf 1035923583082487942) (lf 1135012668878323776) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 9445602264933595480224) (lf 130849870561360) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 7449960547) (lf 1153042459476590672) (lf 7449960547) (lf 7449960547)) (lf 3359023))) (node (node (node (lf 900812294115631238) (lf 3424627) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 132503030849705) (lf 1117002670294368300) (lf 132503030849705) (lf 132503030849705)) (node (lf 1108007568553951382) (lf 8781695088973470040072) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2056419)) (node (node (lf 32437673631771) (lf 963877533244899358) (lf 32437673631771) (lf 32437673631771)) (node (lf 8120639513) (lf 135798813491208) (lf 8120639513) (lf 8120639513)) (node (lf 105784551419033653416149022) (lf 8117459193125526880288) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 70926889361469)) (node (node (lf 10625612834976808796184) (lf 1035951072684589152) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 4362592287) (lf 103366106153020) (lf 4362592287) (lf 4362592287)) (node (lf 108203214755541699262988326) (lf 8707755018878469062716) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 141304358904001)) (node (node (lf 15637815465) (lf 136355549151352) (lf 15637815465) (lf 15637815465)) (node (lf 8486430125394151096454) (lf 1062971569863491678) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1639378441399517228) (lf 8781713149551467921500) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3359035))) (node (node (node (lf 10805715081) (lf 3359103) (lf 10805715081) (lf 10805715081)) (node (lf 8855301943827497287824) (lf 1080987068354265146) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 6376104027) (lf 8117360110635189665818) (lf 6376104027) (lf 6376104027)) (lf 16980582645)) (node (node (lf 2214830107) (lf 878307492130979886) (lf 2214830107) (lf 2214830107)) (node (lf 105016045559963) (lf 1112510064575086618) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510338141) (lf 9445723845626832846880) (lf 6510338141) (lf 6510338141)) (lf 141304224522429)) (node (node (lf 123705863938193) (lf 1144052856904466556) (lf 123705863938193) (lf 123705863938193)) (node (lf 17114325167) (lf 1153024870713393212) (lf 17114325167) (lf 17114325167)) (node (lf 66527500754985) (lf 9445732868219250393148) (lf 66527500754985) (lf 66527500754985)) (lf 9482770504547611443392)) (node (node (lf 1417261) (lf 1008916277895102488) (lf 1417261) (lf 1417261)) (node (lf 1925325) (lf 8707556831907562078216) (lf 1925325) (lf 1925325)) (lf 69826438291503) (lf 3260741)))) (node (node (node (node (lf 4764803079) (lf 3277149) (lf 4764803079) (lf 4764803079)) (node (lf 1360147564766552102) (lf 963880281889751068) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 1827023) (lf 9445525674049088651272) (lf 1827023) (lf 1827023)) (lf 9372026984762097385646)) (node (node (lf 116558702772370) (lf 125357412974692) (lf 116558702772370) (lf 116558702772370)) (node (lf 2007221) (lf 9150593983432754987092) (lf 2007221) (lf 2007221)) (node (lf 12839366271999406669852) (lf 1044919782925271066) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 8658034793)) (node (node (lf 990895282853224602) (lf 963877535526600768) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 68723570810925) (lf 1062947929088426016) (lf 68723570810925) (lf 68723570810925)) (node (lf 141302345490653) (lf 8191246178216592326704) (lf 141302345490653) (lf 141302345490653)) (lf 141304358887615)) (node (node (lf 1368103) (lf 109962706681900) (lf 1368103) (lf 1368103)) (node (lf 106115557171361) (lf 122052099571763) (lf 106115557171361) (lf 106115557171361)) (node (lf 136905372803273) (lf 8781650087062056714310) (lf 136905372803273) (lf 136905372803273)) (lf 3359007))) (node (node (node (lf 1188972293469052934) (lf 3309929) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 26941189365801) (lf 1144046257351671838) (lf 26941189365801) (lf 26941189365801)) (node (lf 761941) (lf 999873890375827464) (lf 761941) (lf 761941)) (lf 1153054011597586608)) (node (node (lf 1253401) (lf 878304192388087836) (lf 1253401) (lf 1253401)) (node (lf 1368215) (lf 135800021213210) (lf 1368215) (lf 1368215)) (node (lf 8265136760400524181660) (lf 8707655924293503942688) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 16980598971)) (node (node (lf 14966841503) (lf 139651400097918) (lf 14966841503) (lf 14966841503)) (node (lf 139101174472877) (lf 999897535378866224) (lf 139101174472877) (lf 139101174472877)) (node (lf 7852630117) (lf 8707863098672456384560) (lf 7852630117) (lf 7852630117)) (lf 70926889394241)) (node (node (lf 57727649128457) (lf 126457260146790) (lf 57727649128457) (lf 57727649128457)) (node (lf 1728707) (lf 140746079264848) (lf 1728707) (lf 1728707)) (node (lf 16846266603) (lf 1153043558988234832) (lf 16846266603) (lf 16846266603)) (lf 3211569))) (node (node (node (lf 17985536028) (lf 3375481) (lf 17985536028) (lf 17985536028)) (node (lf 106114751766697) (lf 1080987067414741036) (lf 106114751766697) (lf 106114751766697)) (node (lf 6510272597) (lf 6493974574551758274586) (lf 6510272597) (lf 6510272597)) (lf 1728691)) (node (node (lf 10404369013426501156891) (lf 878304193193394216) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 16711622837) (lf 720660606197432346) (lf 16711622837) (lf 16711622837)) (node (lf 123710025162911) (lf 8781541979780278698016) (lf 123710025162911) (lf 123710025162911)) (lf 114852675792889672658419772)) (node (node (lf 10625756967207516209176) (lf 1144037463741677664) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 8523341883) (lf 990895284127760444) (lf 8523341883) (lf 8523341883)) (node (lf 131407277777063) (lf 999902477678149692) (lf 131407277777063) (lf 131407277777063)) (lf 141304224751809)) (node (node (lf 101716705222793) (lf 1144052853481914492) (lf 101716705222793) (lf 101716705222793)) (node (lf 13490503816) (lf 1153057309863182440) (lf 13490503816) (lf 13490503816)) (node (lf 139104396091621) (lf 8781695136252470034526) (lf 139104396091621) (lf 139104396091621)) (lf 3506491))) (node (node (node (lf 96767761850504) (lf 3473791) (lf 96767761850504) (lf 96767761850504)) (node (lf 483379) (lf 9298167925027583557696) (lf 483379) (lf 483379)) (node (lf 8255135771) (lf 9445525683944693301274) (lf 8255135771) (lf 8255135771)) (lf 16980549861)) (node (node (lf 6241361947) (lf 1135014320159031342) (lf 6241361947) (lf 6241361947)) (node (lf 16845856923) (lf 1153006175592538138) (lf 16845856923) (lf 16845856923)) (node (lf 6510338129) (lf 9445732852826087604256) (lf 6510338129) (lf 6510338129)) (lf 139104127525053)) (node (node (lf 123708011454617) (lf 131951597060120) (lf 123708011454617) (lf 123708011454617)) (node (lf 35738222010417) (lf 108859637760070) (lf 35738222010417) (lf 35738222010417)) (node (lf 1621361843598311464) (lf 8781713131959281877052) (lf 1621361843598311464) (lf 1621361843598311464)) (lf 3318163)) (node (node (lf 7315365933) (lf 9150539907251877609496) (lf 7315365933) (lf 7315365933)) (node (lf 1794243) (lf 6936696422425988169736) (lf 1794243) (lf 1794243)) (lf 13503516619794991923246) (lf 3211591)))) (node (node (node (node (lf 10134560903) (lf 3211615) (lf 10134560903) (lf 10134560903)) (node (lf 16040468655) (lf 9371909845535072895004) (lf 16040468655) (lf 16040468655)) (node (lf 22549241934) (lf 8191201120230085984264) (lf 22549241934) (lf 22549241934)) (lf 132507192107185)) (node (node (lf 1237015) (lf 138551552508028) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123072213014) (lf 1144046261109768278) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 139103322218715) (lf 8191345245313766752282) (lf 139103322218715) (lf 139103322218715)) (lf 9445854497302812360888)) (node (node (lf 86441664369572614550798358) (lf 131954483134528) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 95509714830349899919622172) (lf 846773490995847216) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 140752589668572) (lf 9445624775231123537968) (lf 140752589668572) (lf 140752589668572)) (lf 9445881521099733975230)) (node (node (lf 6912598055) (lf 864790094165835828) (lf 6912598055) (lf 6912598055)) (node (lf 141300197728417) (lf 127555362160720) (lf 141300197728417) (lf 141300197728417)) (node (lf 9150666052579048063144) (lf 9445777909713082318918) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3211553))) (node (node (node (lf 92919001325703) (lf 3260781) (lf 92919001325703) (lf 92919001325703)) (node (lf 1369121227842879528) (lf 1080990365681238056) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 134155184283858) (lf 1152996279988125704) (lf 134155184283858) (lf 134155184283858)) (lf 111830139851395718072385586)) (node (node (lf 10805780631) (lf 963877533110681628) (lf 10805780631) (lf 10805780631)) (node (lf 3825639465) (lf 1112473779482869768) (lf 3825639465) (lf 3825639465)) (node (lf 9298167940976408625308) (lf 846764696245076000) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 16846119099)) (node (node (lf 35736342749213) (lf 1117009268907638868) (lf 35736342749213) (lf 35736342749213)) (node (lf 7084401006900703232156) (lf 1071953475719815216) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15906676963) (lf 9445777897618454413360) (lf 15906676963) (lf 15906676963)) (lf 14167680481138641207360)) (node (node (lf 11879653543) (lf 1135023663994601556) (lf 11879653543) (lf 11879653543)) (node (lf 21744091220) (lf 1112516666074136668) (lf 21744091220) (lf 21744091220)) (node (lf 1958123) (lf 1071986461069115472) (lf 1958123) (lf 1958123)) (lf 3424565))) (node (node (node (lf 13892837521) (lf 3539321) (lf 13892837521) (lf 13892837521)) (node (lf 106114751733905) (lf 1144046258291195948) (lf 106114751733905) (lf 106114751733905)) (node (lf 6510272537) (lf 8117288053041151606810) (lf 6510272537) (lf 6510272537)) (lf 8121131109)) (node (node (lf 102815008776339) (lf 131954482937896) (lf 102815008776339) (lf 102815008776339)) (node (lf 12416524441) (lf 806241100657721370) (lf 12416524441) (lf 12416524441)) (node (lf 140202699514015) (lf 1044923081460154400) (lf 140202699514015) (lf 140202699514015)) (lf 141304224768221)) (node (node (lf 106113677910169) (lf 131956831969382) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953575611) (lf 1112511166368432188) (lf 12953575611) (lf 12953575611)) (node (lf 9076870068535266394310) (lf 1153024867290447932) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 141303956250849)) (node (node (lf 8560118009301034123400) (lf 8264898033328603856920) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 15570903176) (lf 5903651732698609958920) (lf 15570903176) (lf 15570903176)) (node (lf 9298240007368016167116) (lf 8781713156148537688168) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3375425))) (node (node (node (lf 1269907) (lf 107212853870620) (lf 1269907) (lf 1269907)) (node (lf 1532083) (lf 1008923977697722454) (lf 1532083) (lf 1532083)) (node (lf 14832853147) (lf 8191201130125690634266) (lf 14832853147) (lf 14832853147)) (lf 16443547829)) (node (node (lf 51131384602653) (lf 131954483036212) (lf 51131384602653) (lf 51131384602653)) (node (lf 35738222026781) (lf 846764694902824992) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332689952801) (lf 8781713116566119088160) (lf 53332689952801) (lf 53332689952801)) (lf 9445872513899808129212)) (node (node (lf 8265006124671624773784) (lf 810733704497758236) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 35737953509409) (lf 1062958375723958342) (lf 35737953509409) (lf 35737953509409)) (node (lf 136905372803303) (lf 999907975236288582) (lf 136905372803303) (lf 136905372803303)) (lf 3211529)) (node (node (lf 1548461) (lf 8486511163792654336024) (lf 1548461) (lf 1548461)) (node (lf 15906611405) (lf 8191075019440519381000) (lf 15906611405) (lf 15906611405)) (lf 140203907735787) (lf 3195211))))) (node (node (node (node (node (lf 1204359) (lf 3244369) (lf 1204359) (lf 1204359)) (node (lf 130304812916909) (lf 7895918118056491204636) (lf 130304812916909) (lf 130304812916909)) (node (lf 6375989319) (lf 6936768480020026228744) (lf 6375989319) (lf 6375989319)) (lf 132507191861423)) (node (node (lf 12147990675) (lf 107214464483380) (lf 12147990675) (lf 12147990675)) (node (lf 12685090997) (lf 131956697792612) (lf 12685090997) (lf 12685090997)) (node (lf 16846119067) (lf 891797393983979546) (lf 16846119067) (lf 16846119067)) (lf 974951)) (node (node (lf 12684861595) (lf 109964250529850) (lf 12684861595) (lf 12684861595)) (node (lf 33539064438813) (lf 87968916832288) (lf 33539064438813) (lf 33539064438813)) (node (lf 70925010313297) (lf 8191201142220318539824) (lf 70925010313297) (lf 70925010313297)) (lf 70927023726655)) (node (node (lf 15369412777) (lf 963856091828633628) (lf 15369412777) (lf 15369412777)) (node (lf 96718788228421268288176160) (lf 1112519963132674118) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 128108608430249) (lf 8191345269503022563398) (lf 128108608430249) (lf 128108608430249)) (lf 3244301))) (node (node (node (lf 1630343) (lf 3375461) (lf 1630343) (lf 1630343)) (node (lf 16040468655) (lf 1144046257217454108) (lf 16040468655) (lf 16040468655)) (node (lf 6107603027) (lf 891787498379329544) (lf 6107603027) (lf 6107603027)) (lf 132507057856689)) (node (node (lf 10671562903) (lf 954870333587488792) (lf 10671562903) (lf 10671562903)) (node (lf 2023609) (lf 1144046261780856928) (lf 2023609) (lf 2023609)) (node (lf 123709890863261) (lf 8781713113267584204826) (lf 123709890863261) (lf 123709890863261)) (lf 8523849851)) (node (node (lf 10805829783) (lf 117661167542358) (lf 10805829783) (lf 10805829783)) (node (lf 139101174472891) (lf 98418102501424) (lf 139101174472891) (lf 139101174472891)) (node (lf 6913040483) (lf 1071953475720052784) (lf 6913040483) (lf 6913040483)) (lf 70927023841377)) (node (node (lf 11745419399) (lf 1008911879311720512) (lf 11745419399) (lf 11745419399)) (node (lf 7121298999747529801888) (lf 135805524607056) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1925227) (lf 1044956066809086032) (lf 1925227) (lf 1925227)) (lf 3408169))) (node (node (node (lf 110512261243017) (lf 3482023) (lf 110512261243017) (lf 110512261243017)) (node (lf 132503030849709) (lf 1080969475228434476) (lf 132503030849709) (lf 132503030849709)) (node (lf 122609976631495) (lf 8707863076682223829000) (lf 122609976631495) (lf 122609976631495)) (lf 2007219)) (node (node (lf 101715631349897) (lf 878294296917508126) (lf 101715631349897) (lf 101715631349897)) (node (lf 8120705081) (lf 74772159815688) (lf 8120705081) (lf 8120705081)) (node (lf 52232909938719) (lf 8781496943784004911136) (lf 52232909938719) (lf 52232909938719)) (lf 68727732019261)) (node (node (lf 35736342732825) (lf 1135024766928781398) (lf 35736342732825) (lf 35736342732825)) (node (lf 1564735) (lf 1153057306105086000) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 8117459208518689669180) (lf 1892455) (lf 1892455)) (lf 141304358969569)) (node (node (lf 128104447402121) (lf 1144037460319125600) (lf 128104447402121) (lf 128104447402121)) (node (lf 12027736550504854511622) (lf 1112519964609069148) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 68726792429613) (lf 8781650099156684619868) (lf 68726792429613) (lf 68726792429613)) (lf 3424567))) (node (node (node (lf 113261375783046) (lf 3416479) (lf 113261375783046) (lf 113261375783046)) (node (lf 8855301943827497320616) (lf 1080987067951611956) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 8120967193) (lf 6936768489915630878746) (lf 8120967193) (lf 8120967193)) (lf 7852564565)) (node (node (lf 981886983818403986) (lf 1008913530458210348) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 11585104751533025091634) (lf 135800021450778) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 9371954918370892693662) (lf 8560280130087163756576) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 141304224719069)) (node (node (lf 106113677893785) (lf 139654084452478) (lf 106113677893785) (lf 106113677893785)) (node (lf 12819325087) (lf 1112518862949941308) (lf 12819325087) (lf 12819325087)) (node (lf 1908841) (lf 8560289152679581302844) (lf 1908841) (lf 1908841)) (lf 9482770506747171700928)) (node (node (lf 128655344124076) (lf 8265006119719660945432) (lf 128655344124076) (lf 128655344124076)) (node (lf 1695949) (lf 8117261021547782684680) (lf 1695949) (lf 1695949)) (lf 9298240007367613317292) (lf 3178821)))) (node (node (node (node (lf 1105927) (lf 3227993) (lf 1105927) (lf 1105927)) (node (lf 1360121175547961382) (lf 900825489059872796) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 16040714439) (lf 8191147077034557440008) (lf 16040714439) (lf 16040714439)) (lf 9372026984762366017710)) (node (node (lf 14295670937) (lf 116561319952468) (lf 14295670937) (lf 14295670937)) (node (lf 16443187381) (lf 139654084493438) (lf 16443187381) (lf 16443187381)) (node (lf 53332555767837) (lf 8781541976481743814682) (lf 53332555767837) (lf 53332555767837)) (lf 2023655)) (node (node (lf 14832378013) (lf 1144021520219095098) (lf 14832378013) (lf 14832378013)) (node (lf 35738221912093) (lf 1112510064977739808) (lf 35738221912093) (lf 35738221912093)) (node (lf 6510223393) (lf 9445579739234849751088) (lf 6510223393) (lf 6510223393)) (lf 141304358985967)) (node (node (lf 15302295720) (lf 1134992877669023772) (lf 15302295720) (lf 15302295720)) (node (lf 141300197744817) (lf 120958292295760) (lf 141300197744817) (lf 141300197744817)) (node (lf 136904835899593) (lf 9445723866517553774662) (lf 136904835899593) (lf 136904835899593)) (lf 3162395))) (node (node (node (lf 1188972293469052934) (lf 3408231) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 16040452263) (lf 1080969474288910366) (lf 16040452263) (lf 16040452263)) (node (lf 8043744303020015894674) (lf 8781541966586139164680) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1085498367919587504)) (node (node (lf 10671546503) (lf 1116999920173121560) (lf 10671546503) (lf 10671546503)) (node (lf 1564839) (lf 1135043461646352504) (lf 1564839) (lf 1564839)) (node (lf 139103053717661) (lf 8117360113933724549152) (lf 139103053717661) (lf 139103053717661)) (lf 17114833147)) (node (node (lf 12819095707) (lf 16107765955) (lf 12819095707) (lf 12819095707)) (node (lf 106115557138589) (lf 990890336124108848) (lf 106115557138589) (lf 106115557138589)) (node (lf 1876069) (lf 8781641067768174051376) (lf 1876069) (lf 1876069)) (lf 70927023611969)) (node (node (lf 1384489) (lf 1144019868133081152) (lf 1384489) (lf 1384489)) (node (lf 9445602264933327044768) (lf 135805658841168) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 8255299691) (lf 1044957166320730192) (lf 8255299691) (lf 8255299691)) (lf 3408175))) (node (node (node (lf 900812294652502150) (lf 3473779) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 106114751783057) (lf 1144024268058640428) (lf 106114751783057) (lf 106114751783057)) (node (lf 1108003719927611542) (lf 8781713103371979554824) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2056403)) (node (node (lf 50031738740763) (lf 1008913529518686238) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953526453) (lf 1062947927477813256) (lf 12953526453) (lf 12953526453)) (node (lf 105785658228184424664121374) (lf 8191246169420499304480) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 68727329366109)) (node (node (lf 10625756950164884652056) (lf 131956429316192) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 8523358271) (lf 103362079621180) (lf 8523358271) (lf 8523358271)) (node (lf 131407277777123) (lf 8781541995173441486908) (lf 131407277777123) (lf 131407277777123)) (lf 141304358772929)) (node (node (lf 12416524425) (lf 139654084034686) (lf 12416524425) (lf 12416524425)) (node (lf 8486466157489704943750) (lf 1071978764487606323) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 139104396091627) (lf 9445795936206219739228) (lf 139104396091627) (lf 139104396091627)) (lf 3391803))) (node (node (node (lf 11879456905) (lf 3383707) (lf 11879456905) (lf 11879456905)) (node (lf 8855301943827363070096) (lf 9150593969139103825978) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 6241869907) (lf 8191147086930162090010) (lf 6241869907) (lf 6241869907)) (lf 16712114405)) (node (node (lf 33537319477275) (lf 109964250431534) (lf 33537319477275) (lf 33537319477275)) (node (lf 12685107355) (lf 1112516661644951578) (lf 12685107355) (lf 12685107355)) (node (lf 53332690051153) (lf 8560289137286418513952) (lf 53332690051153) (lf 53332690051153)) (lf 139104664527069)) (node (node (lf 123708011454621) (lf 702645114417414168) (lf 123708011454621) (lf 123708011454621)) (node (lf 17114325151) (lf 1153057306910392380) (lf 17114325151) (lf 17114325151)) (node (lf 66527500738601) (lf 8707908141265799938108) (lf 66527500738601) (lf 66527500738601)) (lf 9482761497348356702400)) (node (node (lf 4094042157) (lf 1117002668952191000) (lf 4094042157) (lf 4094042157)) (node (lf 1695939) (lf 8781343808202534502408) (lf 1695939) (lf 1695939)) (lf 69826438094895) (lf 3293509)))) (node (node (node (node (lf 4764917767) (lf 3293533) (lf 4764917767) (lf 4764917767)) (node (lf 11879702695) (lf 1008916278163537948) (lf 11879702695) (lf 11879702695)) (node (lf 1958095) (lf 7305757404690416893960) (lf 1958095) (lf 1958095)) (lf 9372022478413690945710)) (node (node (lf 116560313385106) (lf 126456924602470) (lf 116560313385106) (lf 116560313385106)) (node (lf 516153) (lf 1080987070233313366) (lf 516153) (lf 516153)) (node (lf 12839492374438441861148) (lf 1062934181703188506) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 113643749955258445950943288)) (node (node (lf 1302559) (lf 1008913531800387648) (lf 1302559) (lf 1302559)) (node (lf 68723570810909) (lf 1112518861070893088) (lf 68723570810909) (lf 68723570810909)) (node (lf 123710025212065) (lf 8560181059691454447664) (lf 123710025212065) (lf 123710025212065)) (lf 141304358756543)) (node (node (lf 3154452519) (lf 1008900884195442732) (lf 3154452519) (lf 3154452519)) (node (lf 141300197728441) (lf 122057803939920) (lf 141300197728441) (lf 141300197728441)) (node (lf 136905372803241) (lf 9445732873716808532038) (lf 136905372803241) (lf 136905372803241)) (lf 3408159))) (node (node (node (lf 145138219417609) (lf 3178861) (lf 145138219417609) (lf 145138219417609)) (node (lf 35737416622125) (lf 131954818482216) (lf 35737416622125) (lf 35737416622125)) (node (lf 958549) (lf 1044909887320621064) (lf 958549) (lf 958549)) (lf 1007733)) (node (node (lf 1677910025) (lf 878307490923020316) (lf 1677910025) (lf 1677910025)) (node (lf 9076653869361316282518) (lf 135802302988339) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9298167940976811344028) (lf 8781442900588476366880) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 17114816747)) (node (node (lf 8191210140627843104918) (lf 963886881576763476) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 139101174472861) (lf 1112516663121346608) (lf 139101174472861) (lf 139101174472861)) (node (lf 13134604257418583777378) (lf 8781650074967428808752) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 70926620958785)) (node (node (lf 10920940896786848227366) (lf 16107765904) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1859779) (lf 140754065293392) (lf 1859779) (lf 1859779)) (node (lf 1941739) (lf 1062977062656868432) (lf 1941739) (lf 1941739)) (lf 3309873))) (node (node (node (lf 17985536028) (lf 3408249) (lf 17985536028) (lf 17985536028)) (node (lf 106114751766673) (lf 9371954890327439704108) (lf 106114751766673) (lf 106114751766673)) (node (lf 8120885333) (lf 6936696432321592819738) (lf 8120885333) (lf 8120885333)) (lf 9224480056518695862450)) (node (node (lf 10404369013426366930962) (lf 878307491728326696) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 12953526441) (lf 806232304564568090) (lf 12953526441) (lf 12953526441)) (node (lf 140202833862815) (lf 9445624766435030515744) (lf 140202833862815) (lf 140202833862815)) (lf 114852675792889672658288700)) (node (node (lf 88521357631633) (lf 131956697751652) (lf 88521357631633) (lf 88521357631633)) (node (lf 4228243487) (lf 1112510066856788028) (lf 4228243487) (lf 4228243487)) (node (lf 128108608413863) (lf 1044938474622943292) (lf 128108608413863) (lf 128108608413863)) (lf 141304224686305)) (node (node (lf 128105521225897) (lf 7084252369413516525592) (lf 128105521225897) (lf 128105521225897)) (node (lf 127556839325832) (lf 1071986465699643500) (lf 127556839325832) (lf 127556839325832)) (node (lf 132507057823917) (lf 8781713150650979549278) (lf 132507057823917) (lf 132507057823917)) (lf 3277117))) (node (node (node (lf 1204243) (lf 3539327) (lf 1204243) (lf 1204243)) (node (lf 417827) (lf 1117024661869101120) (lf 417827) (lf 417827)) (node (lf 14967087323) (lf 7305757414586021543962) (lf 14967087323) (lf 14967087323)) (lf 16980549845)) (node (node (lf 51131384569883) (lf 878307492533633076) (lf 51131384569883) (lf 51131384569883)) (node (lf 9224227824150620029082) (lf 792721498770374688) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8657838175) (lf 8707908125872637149216) (lf 8657838175) (lf 8657838175)) (lf 9445872513900345131228)) (node (node (lf 123708011454609) (lf 1116976280136253464) (lf 123708011454609) (lf 123708011454609)) (node (lf 35738221944865) (lf 135802974240838) (lf 35738221944865) (lf 35738221944865)) (node (lf 136904835916005) (lf 9445795918614033694780) (lf 136904835916005) (lf 136904835916005)) (lf 3547567)) (node (node (lf 1450157) (lf 8265105198911463276568) (lf 1450157) (lf 1450157)) (node (lf 1925315) (lf 7305631303900850290696) (lf 1925315) (lf 1925315)) (lf 13503584176538449985582) (lf 3227975)))) (node (node (node (node (lf 11208302727) (lf 3244383) (lf 11208302727) (lf 11208302727)) (node (lf 11879702695) (lf 1080987066340999196) (lf 11879702695) (lf 11879702695)) (node (lf 184724396580942) (lf 8560136001704948105224) (lf 184724396580942) (lf 184724396580942)) (lf 141303419363561)) (node (node (lf 2080579607) (lf 139651064135806) (lf 2080579607) (lf 2080579607)) (node (lf 1515699) (lf 1080990369439334496) (lf 1515699) (lf 1515699)) (node (lf 139103053766813) (lf 8707854079378573721626) (lf 139103053766813) (lf 139103053766813)) (lf 1153058410315284664)) (node (node (lf 10551960982613844549654) (lf 1116999922857476160) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 95509714816837451367415836) (lf 846775148047990832) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 123709958095008) (lf 990888681219424304) (lf 123709958095008) (lf 123709958095008)) (lf 9445881518900173848766)) (node (node (lf 6912532487) (lf 1008905282241953844) (lf 6912532487) (lf 6912532487)) (node (lf 106115288670369) (lf 135805256138832) (lf 106115288670369) (lf 106115288670369)) (node (lf 8855486620552901755048) (lf 8781713137456840015942) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3277089))) (node (node (node (lf 110511187370119) (lf 3309933) (lf 110511187370119) (lf 110511187370119)) (node (lf 1369129474381430828) (lf 1117024660258488360) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1761367) (lf 8191345235418162102280) (lf 1761367) (lf 1761367)) (lf 2023669)) (node (node (lf 10268893321) (lf 1008913529384468508) (lf 10268893321) (lf 10268893321)) (node (lf 3825639449) (lf 806241099449761800) (lf 3825639449) (lf 3825639449)) (node (lf 1826911) (lf 8117414157129253093408) (lf 1826911) (lf 1826911)) (lf 9372081034554964132026)) (node (node (lf 53328528793629) (lf 1135023667417153620) (lf 53328528793629) (lf 53328528793629)) (node (lf 9298023808194401697948) (lf 1071955129416925232) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 134706081112293) (lf 8781713125362212110384) (lf 134706081112293) (lf 134706081112293)) (lf 141304359002361)) (node (node (lf 11342766217) (lf 1008923973939626070) (lf 11342766217) (lf 11342766217)) (node (lf 1630279) (lf 1062970470351863900) (lf 1630279) (lf 1630279)) (node (lf 1925347) (lf 1153051255569743952) (lf 1925347) (lf 1925347)) (lf 3473717))) (node (node (node (lf 13892968593) (lf 3187075) (lf 13892968593) (lf 13892968593)) (node (lf 132504104607913) (lf 9150422825756193669166) (lf 132504104607913) (lf 132504104607913)) (node (lf 8120885273) (lf 8191075029336124031002) (lf 8120885273) (lf 8120885273)) (lf 8121131061)) (node (node (lf 120409073901723) (lf 1116999921246863400) (lf 120409073901723) (lf 120409073901723)) (node (lf 16711622825) (lf 846761396367941658) (lf 16711622825) (lf 16711622825)) (node (lf 9371954918371161194702) (lf 1062937480238071840) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 139105067180253)) (node (node (lf 123705863954585) (lf 1117019164512288870) (lf 123705863954585) (lf 123705863954585)) (node (lf 12953575599) (lf 1112516663926652988) (lf 12953575599) (lf 12953575599)) (node (lf 9076870068535266394278) (lf 8191345264005464424508) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 141303956250817)) (node (node (lf 12550791341) (lf 8264916047727113371672) (lf 12550791341) (lf 12550791341)) (node (lf 745551) (lf 6493947543058389352456) (lf 745551) (lf 745551)) (node (lf 9298240007368016167084) (lf 9445795942803289505896) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3408193))) (node (node (node (lf 1728659) (lf 107212988088350) (lf 1728659) (lf 1728659)) (node (lf 1466515) (lf 1035945575461994582) (lf 1466515) (lf 1466515)) (node (lf 14967070931) (lf 8560136011600552755226) (lf 14967070931) (lf 14967070931)) (lf 16443416757)) (node (node (lf 6241624093) (lf 1116999922052169780) (lf 6241624093) (lf 6241624093)) (node (lf 68723839311931) (lf 1112492472791433248) (lf 68723839311931) (lf 68723839311931)) (node (lf 70925010329633) (lf 9445795903220870905888) (lf 70925010329633) (lf 70925010329633)) (lf 9335178535360133824700)) (node (node (lf 8265006124671624773776) (lf 837755302262030364) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 70922862534689) (lf 1112518863621029958) (lf 70922862534689) (lf 70922862534689)) (node (lf 132506789404873) (lf 1044943972181082182) (lf 132506789404873) (lf 132506789404873)) (lf 3227913)) (node (node (lf 1941677) (lf 1080987066072563736) (lf 1941677) (lf 1941677)) (node (lf 1695823) (lf 8560009900915381501960) (lf 1695823) (lf 1695823)) (lf 140203907735783) (lf 3244363))))) (node (node (node (node (node (lf 1597575) (lf 3260753) (lf 1597575) (lf 1597575)) (node (lf 15906349229) (lf 8264852999531353325596) (lf 15906349229) (lf 15906349229)) (node (lf 7449731143) (lf 7305703361494888349704) (lf 7449731143) (lf 7449731143)) (lf 131407411994799)) (node (node (lf 14295670931) (lf 107214867136570) (lf 14295670931) (lf 14295670931)) (node (lf 12685090997) (lf 131956832010342) (lf 12685090997) (lf 12685090997)) (node (lf 1810525) (lf 8117459189826991996954) (lf 1810525) (lf 1810525)) (lf 974935)) (node (node (lf 14832345243) (lf 1008913531397734458) (lf 14832345243) (lf 14832345243)) (node (lf 68723570860061) (lf 135800424103968) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332555735073) (lf 8560136023695180660784) (lf 53332555735073) (lf 53332555735073)) (lf 115457138711704186634747966)) (node (node (lf 15369412781) (lf 1008892088102420508) (lf 15369412781) (lf 15369412781)) (node (lf 96718788228421268019740704) (lf 1153030368271532102) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 136905372803301) (lf 8560280150977884684358) (lf 136905372803301) (lf 136905372803301)) (lf 3260685))) (node (node (node (lf 13355901063) (lf 3391845) (lf 13355901063) (lf 13355901063)) (node (lf 1433767) (lf 7895981169550786134046) (lf 1433767) (lf 1433767)) (node (lf 14430150867) (lf 8117459179931387346952) (lf 14430150867) (lf 14430150867)) (lf 141303419347121)) (node (node (lf 14429659287) (lf 963877532842246168) (lf 14429659287) (lf 14429659287)) (node (lf 1564851) (lf 1080990369707769956) (lf 1564851) (lf 1564851)) (node (lf 139103322218653) (lf 6936768493214165762080) (lf 139103322218653) (lf 139103322218653)) (lf 8389615707)) (node (node (lf 12819112095) (lf 123158725681248) (lf 12819112095) (lf 12819112095)) (node (lf 139100906021045) (lf 96765009854512) (lf 139100906021045) (lf 139100906021045)) (node (lf 15504023779) (lf 1153018270220681264) (lf 15504023779) (lf 15504023779)) (lf 70927023841345)) (node (node (lf 15503581351) (lf 131954281414720) (lf 15503581351) (lf 15503581351)) (node (lf 9445602264933595545776) (lf 130849266335795) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7449976939) (lf 1062970465587003472) (lf 7449976939) (lf 7449976939)) (lf 3457321))) (node (node (node (lf 756688309946753158) (lf 3359091) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 106114751783081) (lf 1035937877001551916) (lf 106114751783081) (lf 106114751783081)) (node (lf 122609976533143) (lf 8781650052977196253192) (lf 122609976533143) (lf 122609976533143)) (lf 2056439)) (node (node (lf 828750302635278472) (lf 878307491057238046) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 3825541145) (lf 98415418146824) (lf 3825541145) (lf 3825541145)) (node (lf 69825364418591) (lf 9445579730438756728864) (lf 69825364418591) (lf 69825364418591)) (lf 70926889492573)) (node (node (lf 53330676293661) (lf 1144031966183538774) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362592315) (lf 1112497972228702268) (lf 4362592315) (lf 4362592315)) (node (lf 61029942616135) (lf 8191246184813662093372) (lf 61029942616135) (lf 61029942616135)) (lf 141304358969537)) (node (node (lf 12416589993) (lf 131956697333860) (lf 12416589993) (lf 12416589993)) (node (lf 127007083520135) (lf 1153042462899437660) (lf 127007083520135) (lf 127007083520135)) (node (lf 1639378441399517284) (lf 9445732885811436437596) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3473719))) (node (node (node (lf 113261375897744) (lf 3441021) (lf 113261375897744) (lf 113261375897744)) (node (lf 8855234388183685070992) (lf 1144046258828066868) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1549304248956272664) (lf 7305703371390492999706) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 7852564533)) (node (node (lf 981886983952621714) (lf 131954482970668) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 94905178124558541550665754) (lf 990876586591281178) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9371950412022486253726) (lf 8707854082677108604960) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 141304224653533)) (node (node (lf 123705863938201) (lf 1135043458626453624) (lf 123705863938201) (lf 123705863938201)) (node (lf 17114325179) (lf 1071960072789655603) (lf 17114325179) (lf 17114325179)) (node (lf 66527500755045) (lf 8707863105269526151228) (lf 66527500755045) (lf 66527500755045)) (lf 9482770506747171569856)) (node (node (lf 15704998060) (lf 9371810764144247308312) (lf 15704998060) (lf 15704998060)) (node (lf 1679555) (lf 8191047997842755108872) (lf 1679555) (lf 1679555)) (lf 1957999) (lf 3195205)))) (node (node (node (node (lf 1543577607) (lf 3178845) (lf 1543577607) (lf 1543577607)) (node (lf 11142328850567662002214) (lf 8265006121918684200988) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1695943) (lf 8707655911099364409352) (lf 1695943) (lf 1695943)) (lf 8855513644349823500462)) (node (node (lf 14295670941) (lf 117660831580246) (lf 14295670941) (lf 14295670941)) (node (lf 1548469) (lf 8265105231896812109908) (lf 1548469) (lf 1548469)) (node (lf 68725987057693) (lf 990876586591518746) (lf 68725987057693) (lf 68725987057693)) (lf 2023639)) (node (node (lf 121508719763613) (lf 109964250579008) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723839311917) (lf 999887084515123232) (lf 68723839311917) (lf 68723839311917)) (node (lf 8657838113) (lf 891809488611885104) (lf 8657838113) (lf 8657838113)) (lf 141304358985951)) (node (node (lf 15302295724) (lf 963857191340261406) (lf 15302295724) (lf 15302295724)) (node (lf 141300197744801) (lf 120954265763920) (lf 141300197744801) (lf 141300197744801)) (node (lf 136904835899561) (lf 8560289158177139441734) (lf 136904835899561) (lf 136904835899561)) (lf 3195163))) (node (node (node (lf 145137145552902) (lf 3457383) (lf 145137145552902) (lf 145137145552902)) (node (lf 16040583343) (lf 963880282023968798) (lf 16040583343) (lf 16040583343)) (node (lf 1744981) (lf 9445624753240890982408) (lf 1744981) (lf 1744981)) (lf 1153054011731837104)) (node (node (lf 14429708439) (lf 1135014318682636312) (lf 14429708439) (lf 14429708439)) (node (lf 1564823) (lf 1144050660901109880) (lf 1564823) (lf 1564823)) (node (lf 139103053652125) (lf 8191147090228696973344) (lf 139103053652125) (lf 139103053652125)) (lf 16980599019)) (node (node (lf 14966579355) (lf 136352865214584) (lf 14966579355) (lf 14966579355)) (node (lf 139101174472885) (lf 1112510066051481648) (lf 139101174472885) (lf 139101174472885)) (node (lf 7315693667) (lf 9445723854422925869104) (lf 7315693667) (lf 7315693667)) (lf 70926889590881)) (node (node (lf 26940786663433) (lf 117661167124566) (lf 26940786663433) (lf 26940786663433)) (node (lf 9445602263833815416992) (lf 140746078945331) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 16040960235) (lf 1062971565098647632) (lf 16040960235) (lf 16040960235)) (lf 3440943))) (node (node (node (lf 2195484) (lf 3539315) (lf 2195484) (lf 2195484)) (node (lf 132504104607919) (lf 8265105209906579554348) (lf 132504104607919) (lf 132504104607919)) (node (lf 1108007568553853078) (lf 9445795890026731372552) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2056371)) (node (node (lf 10404224882845128286226) (lf 1116999920575774750) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12416622761) (lf 1071955126732570632) (lf 12416622761) (lf 12416622761)) (node (lf 105785658228184424395685918) (lf 8560181050895361425440) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 68726792364093)) (node (node (lf 10625756967207516225564) (lf 1117015865977405536) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 4228341807) (lf 135802303152188) (lf 4228341807) (lf 4228341807)) (node (lf 128108608643271) (lf 9445624781828193304636) (lf 128108608643271) (lf 128108608643271)) (lf 141304224751857)) (node (node (lf 15637881001) (lf 1135043455203901560) (lf 15637881001) (lf 15637881001)) (node (lf 128106595147913) (lf 1153057309192093790) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104127639781) (lf 9445804943405474496604) (lf 139104127639781) (lf 139104127639781)) (lf 3440955))) (node (node (node (lf 11879587985) (lf 3408255) (lf 11879587985) (lf 11879587985)) (node (lf 1466419) (lf 131954818678848) (lf 1466419) (lf 1466419)) (node (lf 6241869851) (lf 8707655920994969059354) (lf 6241869851) (lf 6241869851)) (lf 16712114389)) (node (node (lf 51129505521691) (lf 1008913530592428078) (lf 51129505521691) (lf 51129505521691)) (node (lf 16845873339) (lf 1062947928685772826) (lf 16845873339) (lf 16845873339)) (node (lf 70925010329693) (lf 8707863089876363362336) (lf 70925010329693) (lf 70925010329693)) (lf 139104664527037)) (node (node (lf 106113677861009) (lf 864774701003046936) (lf 106113677861009) (lf 106113677861009)) (node (lf 1581121) (lf 108857020432435) (lf 1581121) (lf 1581121)) (node (lf 1621361843598311524) (lf 8781695117560772362300) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3162371)) (node (node (lf 59927477755949) (lf 7896161310237346398232) (lf 59927477755949) (lf 59927477755949)) (node (lf 1794255) (lf 9445426594857286320136) (lf 1794255) (lf 1794255)) (lf 13503584176538450182222) (lf 3342661)))) (node (node (node (node (lf 4765048839) (lf 3342685) (lf 4765048839) (lf 4765048839)) (node (lf 12819243183) (lf 131954818383900) (lf 12819243183) (lf 12819243183)) (node (lf 184724396580942) (lf 846751502105542664) (lf 184724396580942) (lf 184724396580942)) (lf 132507192107241)) (node (node (lf 116560313417874) (lf 16107724944) (lf 116560313417874) (lf 116560313417874)) (node (lf 516147) (lf 9150593984532266614870) (lf 516147) (lf 516147)) (node (lf 12839492372788973043740) (lf 1071941381092147226) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 141303956185273)) (node (node (lf 52229017165851) (lf 1026927930309902400) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723570745373) (lf 1071955128343183392) (lf 68723570745373) (lf 68723570745373)) (node (lf 141302345490593) (lf 8707755012281399296048) (lf 141302345490593) (lf 141302345490593)) (lf 9445881521099734106334)) (node (node (lf 2751782919) (lf 131952939237420) (lf 2751782919) (lf 2751782919)) (node (lf 106115557105825) (lf 122053777408080) (lf 106115557105825) (lf 106115557105825)) (node (lf 132506789159081) (lf 8707908146763358076998) (lf 132506789159081) (lf 132506789159081)) (lf 3440927))) (node (node (node (lf 84122371432583) (lf 3195245) (lf 84122371432583) (lf 84122371432583)) (node (lf 35737416622121) (lf 9298167911833444024360) (lf 35737416622121) (lf 35737416622121)) (node (lf 14832804051) (lf 1062924286098538504) (lf 14832804051) (lf 14832804051)) (lf 958515)) (node (node (lf 2214797321) (lf 109964250284060) (lf 2214797321) (lf 2214797321)) (node (lf 1515577) (lf 16576544819) (lf 1515577) (lf 1515577)) (node (lf 9298167940976811278492) (lf 9445525687243228184608) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 17114816731)) (node (node (lf 1318945) (lf 1008922877850550356) (lf 1318945) (lf 1318945)) (node (lf 139100905971869) (lf 1062947930162167856) (lf 139100905971869) (lf 139100905971869)) (node (lf 130307766132963) (lf 9445732861622180626480) (lf 130307766132963) (lf 130307766132963)) (lf 14167680482238421467232)) (node (node (lf 10920940892388331929608) (lf 139651399680126) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 2654292) (lf 999920075568562268) (lf 2654292) (lf 2654292)) (node (lf 16040943843) (lf 1071984262045827152) (lf 16040943843) (lf 16040943843)) (lf 3375413))) (node (node (node (lf 11745239175) (lf 3424633) (lf 11745239175) (lf 11745239175)) (node (lf 132504104607917) (lf 1117024660526923820) (lf 132504104607917) (lf 132504104607917)) (node (lf 5839167513) (lf 7305631313796454940698) (lf 5839167513) (lf 5839167513)) (lf 2007157)) (node (node (lf 10404369013426501148690) (lf 109964250382376) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 12953526425) (lf 1112477079225761818) (lf 12953526425) (lf 12953526425)) (node (lf 122610245099679) (lf 990879885126402080) (lf 122610245099679) (lf 122610245099679)) (lf 114852565098911132447113276)) (node (node (lf 123705863954589) (lf 1117018065000661092) (lf 123705863954589) (lf 123705863954589)) (node (lf 8523341871) (lf 999902477677985843) (lf 8523341871) (lf 8523341871)) (node (lf 131407143526599) (lf 1062952873400860732) (lf 131407143526599) (lf 131407143526599)) (lf 141304224686273)) (node (node (lf 128104984289417) (lf 900805697581842456) (lf 128104984289417) (lf 128104984289417)) (node (lf 127556839325832) (lf 1112519965682810988) (lf 127556839325832) (lf 127556839325832)) (node (lf 139104396091565) (lf 9445795937305731367006) (lf 139104396091565) (lf 139104396091565)) (lf 3309885))) (node (node (node (lf 1812127763) (lf 3309953) (lf 1812127763) (lf 1812127763)) (node (lf 417811) (lf 1135039060378615872) (lf 417811) (lf 417811)) (node (lf 14832853203) (lf 846761397710192666) (lf 14832853203) (lf 14832853203)) (lf 16980549813)) (node (node (lf 4093911069) (lf 109964250480692) (lf 4093911069) (lf 4093911069)) (node (lf 1548349) (lf 806241101060374560) (lf 1548349) (lf 1548349)) (node (lf 6510338081) (lf 8781695102167609573408) (lf 6510338081) (lf 6510338081)) (lf 9445872513900345131196)) (node (node (lf 7084274890716363292816) (lf 1134990678645768216) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 70922862567473) (lf 1112510067527876678) (lf 70922862567473) (lf 70922862567473)) (node (lf 128108608659657) (lf 9445804925813288452156) (lf 128108608659657) (lf 128108608659657)) (lf 3383707)) (node (node (lf 12685025453) (lf 9150548914451132366872) (lf 12685025453) (lf 12685025453)) (node (lf 1925339) (lf 720650712538939400) (lf 1925339) (lf 1925339)) (lf 13503584176538181550126) (lf 3260743)))) (node (node (node (node (lf 13355786375) (lf 3277151) (lf 13355786375) (lf 13355786375)) (node (lf 131403519221927) (lf 9371954881531346681884) (lf 131403519221927) (lf 131403519221927)) (node (lf 184724396580942) (lf 8707709954294892953608) (lf 184724396580942) (lf 184724396580942)) (lf 132507192074417)) (node (node (lf 5838675991) (lf 878296495538143256) (lf 5838675991) (lf 5838675991)) (node (lf 1564857) (lf 9298194964217533874272) (lf 1564857) (lf 1564857)) (node (lf 139103322218709) (lf 8781641055673546145818) (lf 139103322218709) (lf 139103322218709)) (lf 1121531563521933496)) (node (node (lf 88521357615255) (lf 1135014321366990912) (lf 88521357615255) (lf 88521357615255)) (node (lf 106115557187765) (lf 1112492473865175088) (lf 106115557187765) (lf 106115557187765)) (node (lf 1153045214564941984) (lf 999895880608383024) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 9408965512754617893054)) (node (node (lf 11745435815) (lf 864793392700719162) (lf 11745435815) (lf 11745435815)) (node (lf 141300197695665) (lf 129749620490291) (lf 141300197695665) (lf 141300197695665)) (node (lf 9150634525732254580904) (lf 9445795924111591833670) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3293473))) (node (node (node (lf 92919001391241) (lf 3244399) (lf 92919001391241) (lf 92919001391241)) (node (lf 1369129474381414440) (lf 900815594528817196) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 5839151175) (lf 8707854069482969071624) (lf 5839151175) (lf 5839151175)) (lf 2056437)) (node (node (lf 10805780617) (lf 1116999920441557020) (lf 10805780617) (lf 10805780617)) (node (lf 8120639541) (lf 846751504722788360) (lf 8120639541) (lf 8120639541)) (node (lf 69825498701911) (lf 8191201133424225517600) (lf 69825498701911) (lf 69825498701911)) (lf 2072701)) (node (node (lf 35736342749209) (lf 1008923977362178134) (lf 35736342749209) (lf 35736342749209)) (node (lf 9298023808194401632412) (lf 1112519961656279088) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15906709733) (lf 9445795912016963928112) (lf 15906709733) (lf 15906709733)) (lf 141304359002353)) (node (node (lf 15637749927) (lf 131956428898400) (lf 15637749927) (lf 15637749927)) (node (lf 1468229559387799623) (lf 1071977664975962163) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 2056427) (lf 1153052355081388112) (lf 2056427) (lf 2056427)) (lf 3522869))) (node (node (node (lf 13892968607) (lf 3219847) (lf 13892968607) (lf 13892968607)) (node (lf 132503030800529) (lf 1080987067548958766) (lf 132503030800529) (lf 132503030800529)) (node (lf 8120967253) (lf 8560009910810986151962) (lf 8120967253) (lf 8120967253)) (lf 8389566565)) (node (node (lf 837756402579759250) (lf 1135014319756378152) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16711622809) (lf 1112492472388780058) (lf 16711622809) (lf 16711622809)) (node (lf 8265145767599913156766) (lf 1071944679627030560) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 139105067180221)) (node (node (lf 106113677910161) (lf 1135033563021803622) (lf 106113677910161) (lf 106113677910161)) (node (lf 12953575583) (lf 1062952873400696883) (lf 12953575583) (lf 12953575583)) (node (lf 9076843046387410583718) (lf 8707854098070271393852) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 141303956119745)) (node (node (lf 15772115117) (lf 8264925054926368129048) (lf 15772115117) (lf 15772115117)) (node (lf 876623) (lf 6936669400828223897608) (lf 876623) (lf 876623)) (node (lf 8855504637150434525356) (lf 9445804950002544263272) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3440961))) (node (node (node (lf 10403111059) (lf 107213659177000) (lf 10403111059) (lf 10403111059)) (node (lf 1482805) (lf 1117010368754810966) (lf 1482805) (lf 1482805)) (node (lf 16846151899) (lf 8707709964190497603610) (lf 16846151899) (lf 16846151899)) (lf 9298276040562678857908)) (node (node (lf 10478164998020239958042) (lf 1135014320561684532) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 33539064504365) (lf 1112497970349654048) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510321745) (lf 7305757426680649449520) (lf 6510321745) (lf 6510321745)) (lf 9445872510601273245884)) (node (node (lf 8265006124671624741008) (lf 864776900026302492) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 70922862469153) (lf 1071965570347876403) (lf 70922862469153) (lf 70922862469153)) (node (lf 132506789404841) (lf 1062958370958999622) (lf 132506789404841) (lf 132506789404841)) (lf 3326217)) (node (node (lf 15906349229) (lf 9150593950447406153752) (lf 15906349229) (lf 15906349229)) (node (lf 5436465223) (lf 8707583853505326350344) (lf 5436465223) (lf 5436465223)) (lf 132507192058031) (lf 3342667))))))
set_option maxRecDepth 524288 in
private def p28546 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x100c78884011dda33347758f3f907a20843c48ef89e7702dc0a5479d90821e72776cf3b1dd93cf63d9823c9e770dd4774811508063c4407b8f1d80a63c743c14f3987ba3cd441a4eed9dd23bb43cb8f3781e23b22408c85f10213cd642e878d1e67034c798c22b1dfd3cbe2dd86109e5b1e343478475026204541ee879704563bfc06980e9096610dc2264f1d90be1e6c781c50d029d3ba62018f111dd23b1c6a54ee988063c44781840107fa0f7c78e8f071dd230ac6178f2b9d86309a793c02108993ba62018f1108023c9c7748f2a9e5308ac0334f2788063c447818f289dd3100c7888f1d0a2e100c1fe8ee91e4e217c388877b09c60fdc7638d97845601a4308800d0c3a00c40d98d969e573b1c6c84f299d8e367a793cec71b393c762018f111e063c72792c8031e4714342104f218b760fe278fc47509c53c7611883fd1e2e0dd4774885f0f6608f41048f1b80ce01a478cc01900e530be6148c2d185e3c4e23a87111e253c5e200840307fa0f7c66a8ccd19a63b4c3888ccb1e2b11d4789c51309c53c460f58f111e1e3532788c1eb03de3674787c22b1e1b16ec0f14f0b8a221082784c07b0dfd3c1e00c806b00c53c0e1ef8f030b9620dc42f8f0590063bea781c4031b3a352c1bb8d4b07fa3ba442f87b3047a0824034800500a21e2441087d71e0203a407e80f11b121bfc6454f0186363bfe1708efd8b7607a277dc50b08413be607b80529def01ec77ac48101c13bce0298ef18f161f6440584209ddf353c3888d4c9dd70f7c6c88eeb1a8d3bb61ef8cd119723bae0f785ca9dd31e0c0284ec787be3b1a773c68f0d16139a772c4e9096a3b8e2178e249dc30fa41f2868f0d16137276fc13306d601a276ec3dd07ce3b6e068807500153b6630f860e8ae315c41dc4ed7809e1e043c1885d10be1e343bd80d1000200c276ac22500c93b4e7618cd08f2f04a40978c568143034c06a80a10f2e0472768c78d01a60b8411581e89d9f1c442714ecd85de1af2765c3eb07ca18742a8860a9d9320f44108789009d3b1e75e80509d8b08041314ec38d9e07cc07e8ec18b9637d66fa805287430e3c1d082b49d7f09f40054ebd9bea172a75dcea51bdd3ae603285ff13693ade27f850d19c538760d98e1c9d6b08ac0344eb3835a08fa758c6bf0b953abe11580649d5b20843da4eab8252137a754cea91d5613cc27f8dc69d573aa46d584eb1b653aa627a850b0a02368a753c1d901860132706c3fb1c193a96092812705693a8e0cc8de29d43141c21044e5904220f2270c4e507de138274fc6010bf60fe274ec0ab0895392e34583671c951c6e345871a9d3701ec0054e9985ba076a74bc0f319593a5628a84b68fff1ffc1f14e9388323a461db8e8f8fce200a746c0511d171064744c78b0fb2202a743c2d301213a161b083a68b331a242cc477d90a21df2350c68905b2164c3504e838d121a82740c85f106d38163448e049c9b39341404e7f85be381273bc5951ced39f61b0874b075939ee07c8c6a85cf09cc06582e69cf309cc173486b90da21aa73bc68905ba1a6a73ac2af075939ce0b483aa9cd739ac02847e790be1f9a718ce31077139c66fb87809c4b39b402745998b323892737c427089939b61db8e6b8f161f643f74e699032217440047e18fc21f8c43447bb90b21eea3e5c86d0f95399e2bf8e609ccb03cc5ed4e63859e076a730c1a30abd392634482dd1c91397e344858f0d35397634482dd0cd6165434d4e558ce63952714c58b031d1efe16a836104ba0e9a3cbc29b1c521e5a3bac7750f7d0a0613882809cb71a2c35687168f4f21143d34e59859a063272bc5d70df5215e42c88569cab174c37b47b98f722152729c78310be1e6a37cc6770df139463ba87e0905f21144174e4f8d1219b472782a10d35211e344867105a61a6a3bbc777108e18ea727c5270abd39363ee87b990ca1ee2725c6b90e351f063bb87c1053520ae436882a9c9319ac34d4e478d5a1bd410286f89c8b09ec34586b90ca9390e1a78e418d520b9613982e49c7f20ac43687a29c7b1ab438c4e3b8b6a078a37fc47b01c11bee37f863f0df5388e34780a7084e112a1d7c6891c450eae1d7829f07552ab653a8aad0e4e2aba71cc1231c6f01ec0704e358cf2150a419c74d06c21c6a1cfc2db03b50e361cf838d056915c63f685710ee71dcc4194e339c26385c718c8391c5f21443f44e2d85b21a82108c2111c570a6c3d7c7af1c5321643e243cb87620f2a713c6891c4b0b7435049e786920d5c4f349f78c7e193421d47b1908a1ec24fac1a30ac127ce4fa89f313ee114c4ff4e2385be1a7a4fac9ef13ea11544f849ef88b2117c4f74e21834e149c2ae4e1f8cda1a6270ec0510476386e3c1885f0f65386610d860e9c2f14c41dc4e1580a21dc63c287710fd20ee2709c5310b9138463c38e0f9082204a706c5b507f1382e2d783f89c1302ec0494e07802600c2702c66b0d39380e10c80649c030b5c1d64dff90ca21226fec85d0fe137ee14d87b710da1f026fcc1c9009537de42e878c9beb20f441087889be7122c33086d49be30d9c35c82f49bdf10540344ded85ae05bc06346098d161824555c1a70ac528f65558569147937ae0d1855c9bd3029c22541c383aa070c15a4a998d0a1a1c54c4a5d868e0d2452e4de7804e0f326f2c2b905f20e026f1c5250a91) (q (ReplayFast.packedGroup 6 0x1afc2008d910d9201446ca878b0fb21fbc28c83b716df10bc08684b48f3f12940f68ee90f3e35fc3648d8316e62dc428a8ee1097a0ff40948f0700c6019c61280230042082402883a10f121e040be882110ba03a43da878d16dd2dce02887890f02208442e87b50f1a145425e83e907fa04a403584e3184a2dcc11e831116dd2dce5b883eb07d20824034800503d237c408180e096df2dcc5b78137090e0f7411e823b06e60bf41b881af014232140818f488f3f0ff42018c2f0f3e36740948f288f3f30bc28a8ee107d20ff40948f0700c6019c27184df004600841b5879f01d23d340bc4c2f880614541f481ed1dd21afc1fe8c2f1b3a04a478980511b3e1e243c5837710421f643da87d70fde08f411f83b7077208240d6842f0a5a12d40748b7e985f3ba428a8ee107d207b435f83fd025201ac26f879f00a203a41888789096a208421387b5047a082479380688f3f0ff420184bd1dd21b240948c2f03da0f7c0298789104220f43da87d70b9214b43cf8b83847a08fc5c0c209035a2dfe1f5818d04fe3d5c18c479f83da014c3c1885f0ef61e0442e878d0f161f6440583fd0a2a0fa409484e31dd21b2425e83eb0d7e0dcc17e837116fe01a4006879f1e262e1c2108ee5020637c40f4479f8f3e06bc0184b7f80a61e0442e878d0f161f64405878910421ed425e8209047606bc115879f88060fa409b83dd16fe2e0c0508c8d0842040c77244a583da0ff425284ab199235ec77c80f706ea1e243c1882110be1ed43cd823d04123d9403280191eb23092255c1ed07fa100466683751df203dc3c487831042217c3da879b047a0824255806500ce006408a8f3b185112ae2008f4b1999129625281ed1dd21afc23a84ab1afe33243648ef91b061e2c28987d909621fbc3cbc42f076d12ae25281ed04620ff42018f450f2e33446ce83751df21e0c42f879b0f3e01cc2558f290a2204540a7479f99a20dd40f68ef90f1220843da823d04121e0c42f879b1e8a0ff400c8f6a8f2f129477486c90f2e12ae7a281ed07fa12ac1ba8ef90f121e0c410885f0f6a1e6c11e82091dd6019a3cbcee90d9212940f6823100e6006425583751e8a0ff47b68ef88957100c23a83fd1e2e335466987971dda144c388878109ba217479644a59dba0fac0f68ee904620ff41ef84a51ee21e7c6bf8cc90d923be41ba8d830f12208441e87b50b92384c11e823f0a5a12ac6be479f83da3ba411883fd07be10046668d9106ea3be436487891b2a208470a8e330f6a14b46c7823d047e12ae30e8209035a18444d387131cb20e92252cedd03da0ff41ef8f45094a2dd46bf8cc900a60dd43c48821107a1ed42e4823d047e14b410481ad00ce0194099813100463da40c644a59e8a0fac0f683fd07ba100c2528d9d00a63ca43c08115025e21747688c8a894b3ba436483eb03da12944c48f1d04620dd44bf83ab0ec214344c344a5894a3b842558ee90d92100c1f581ed07fa0f7c78e837517023ca408a8133026237d42e4852d0456019400280231ed20254059814b0f3e20843da823f1edf06b40c64f6984f23ce25c0c3fd07be2e040298789104220f43da85c9047a08fc2968209035a019c03281330262008c7b3c18d1e730a2415a4f1d88063c5c6698797022a3ce41158f689dbb07b411880731dba3c747b2ccc91e9703dc7a54f1d83da100466680f71edd3b761f581ed1dd20ff41ef8f451e3a35fc3648f651dba014c6c187890e223c4c4108059107a1844709861d1af93c761188f451ece01cc00c83e903da3ba435f83fd1e3a33441ba80531dca1e243c1882110be1ed43cd823d029e082408a80689e3b100c1188f4500e600641f581ed1dd21b2478e8edc9ecf07b40748f671e9708c4039801907fa3dbc6648d7b00a60dd43c487831042217c3da879b047a082403481151e953dbe00c83fd08023dbc6664f719b2636042048d7a9b27100c2008d929ecf03a41188073003207b41fe8f671afe33447b7c37500a63db63c487831042217c3da879b047a08247b5ceeb00d13d9e074823100e600641f581ed1dd20ff43648f651dba3d9c6c18f13022a04bc7b58c849ecf3ba436480e900320fac0f68f1d9ece045402c8df51ed20dd478e4f6b87ce0f74029878110ba1e3476d4f6987fa0f7c66a8e130e22333c30e86109ecf0ff475a4f65846201cc00c83fd07ba100c664805306ea1e243c0882110ba1ed43c6823d041201a408a812f190a07a417080d29dbb08c4039801907fa334c1ba8ef90f121e04410885d0f6a1e3411e820900d204540978edd19193d8e0d980309d9f145c7674f619b223b0c6c24f5f87be367c7618d8c9e570f7c7958c2a9ebb1acc0f44f5b8e2218423eac3b50ca91ece42f88410b761ecc3ea823d063608247ab4f5989ee02dc0a94f5785c207a27aac2d707493d4627784949dd33ba46a18ee903da3d42644c0f119113d4e104836f04793d467638d7e9e9f0f7c6ce8ec31b153d3606082b50ca611327a5c4f7029d3d266428f091af13d1e0978f089e8b3d1409780f701e2315a7a2c0e901ee03f40788ccb1e12315a7a1c8410fa93cde3ec878a9e0710bc04980b3005d3bb607880529dd704547814ee99dd2100477681290242351c7758f3719113d061158efc9ddb3ba42018f1108020f7c7768d471a9632e409785cb18ea3b260758ec89ddb) (ReplayFast.packedGroup 6 0xffc35f879b0d9e36f428b871100a61da43c1861d10be1c546da479b87fe36ac28b871100a61da43c1861d10be369438ac77b1d7900b61bb840507fe0ff40168c331e2630ea016c37106e60ddc1b7840507fe1c546d78db31d8e146402982fd0f021e0c42e885f0f1a1dec0168c9102063c22016c3ff080a2e5c5c98013026e0f74016471580260dc41b98377026e10141ff83fd07ba145423a8f131b7a2ecc5d78ec700a61afc17e878b0f021e0c3ec885d10be1fbc3c6877b076e00c421781af096a02840818c988517101c20283ff07be36ec6d881291d8636a414580e901e21e6a145c3df07fe101c6dd81ef07fa10146d881291e0e30e40288789104220f42e4852d0f06217c3bd878110ba1e343eb87b51d8e1b246df8ec31b523c54387871508ea145426f86bf175a2ea45d3823d047e08240d68069004600840c68b7f056a0a2c2588d95084e19525d3c405080e0ffc6d8851500262e9c5d5813707ba0dbc1b982fd06e23bcc016c0a1035e00b4059810d02f53bce64b81030f353bc60e680c3008d1a5e30e82b50d2e1d92764c61d1aa93af60d98e069a9308ac6ac4077894a0ffc03b8cbb080a354c6a480e901d603e463b8f471aa1352625283ff00ee355c0f884071ab210146a983dd00a61e0442e878d1de204540978f3318ed2126424863a89bb3bdc647407789ba129420283ff07be01dc3d7cda31d8636ba03bc4a507fe13746a48375080e08c41fe87af094a0ffc26e8d49080e0f7c0f78ebd022a04bc03b86cf1d9101de5c78b8b00ee323a75ec4a507fe101c26e8ebd1de308c41fe822b1e351e6641187989d7b0f7c7618da89a930f7c66e8ec319ad2e0e7848c988f373c2464b44dd894a13742748b830a260ffc11883fd1a920dd40f680f70f363be25c1c40507fe08c41fe8daf19b207c407b837517061e6e3c487831042217c3da879b047a053c1048df5822a3c6a26ec4a509ba37d2736c1eb1e1d37d66fa840507fe0f7c6d98daf03e21b2475e8b829beb101c1ff823107fa11d46a483751bea1ebe5cf8ba303da3be43c488210f6a08f410487af1e3537d620383ff07be07bc6fa8115025e39b43648ec99e7e172a736cbb3175e01dc64c4df583de0dd4118840707fe0ff41ef8f1b09c608246fa86c90b9620dc42f8f3c9beb36fc5d886031d9135261ef8cdd19c207bc36485cb107a20843c4805301d203c47a38c5889bb1294203840507fe0ff426e8b9f1b5e2e8c6dd8cdd1e261ebe08a812f00ee3252109c2f51e8101de076837507ba07b477c87890f021e0c410885d10be1ed43c6879b047a08fc06880d3029606541a78077058e0a6c3d78212970310dc6ca865489bb0f7c0f784dd0b9620f44108789094a2e045c1c40507fe3be466c4b81894a07bc1ef84dd0b9620f4410878917020ffc1fe8f13025e3be462c80f11be92e0620383ff1df2337a26ec4a517021afc0f78407080a0ffc11883fd17060ff423a84b109ba10bc66f8e6d1df12e0635f81ef080a0ffc11883fd17022e0e66c837501ee01443c487831042217c3da879b047a082478d81150296053c2308e249703101c1ff823107fa2e046a4861d07fe07bc1ef80510f12208441e87b50fae1724709852d19b60dd407b8b829a931c446a44b8183de0f7c66f837501ee3be43c48821107a1ed43eb85c9047a08fc2968b809ddf14c470a4eeb8a1e053a774c0b700693b7608b84f7016e0532408c3dd0866108424988111005365e0978ef69a931da43b182d9074a04cc11784e307ee1842252c4a51a963ba46cb8d450d8e353c6a184011a8e100c7888d490a2e3b72770c78b0fb2202c7504d49894a350c20184011a8e352c7748d971a8a1b1c7778d4f1a9a3c4435f83fd1dc204a46c78f0707ee305402887890f06208442f87b50ef63b9430e8d49036638740188209001a37ba772c7691ea61842771c20904793b866a28edd9972141c07c8ef289bb3c4c09884dc9b2f12946a184031e22365c2748ed39de20142764c22b0b7607a478d8611025e37c26cbc4a51a8610046a384031a9a3c446a58ee90d7e08c46cb8d4f00a21e2c3ec880b1df5365e23a83fd07be363c3888f13197204cc0978c751d92384c6a4861d1b2d3b462198e249d2b0abc1d24e6f896e12c4074842f1cda015272cc27f05c20c626cbc7690ec60b641d24d95876a16f41fc4c8984563cba5b9c4751d291e863ec87a089bb11d4289871109621374255c68f1cdd129677483fd07be07b42528b73080610042558f4f19123d7c6ca81290e22363c78383f71e5601443c1885f0ef639647618d969cb30ff411580690c22003430e8f631b0d36561ef8f609b1f04a47674c898d921b2c6c44b739afe1b3c6bc44ab894a07b411883fd07ba100c7a78b7306ea03dc77c87890f021e0c410885d10be1ed43c6879b047a08242558f1b022a04bc3cf8507190e3bfc0694b7387be3b4c665479f86ea053a252c1ed1dd212943cf8e591ee232246bf86c91b0614645b983f71b1d322635f84011b221b246ca851916e611ec644810d1dc612ea5b9c6bf16e5396635f84750a2a2dce08684b68f3f12940f68ee907d20fac3cf8f7116e635fc3648d830a32363e3648d8316e22dd435f83fd07be01443c48821107a384c6be861d0456184430787130aa630bc15180211d7530be1d082b50d2e1db25b9c1ed1dd2))) (q (q (ReplayFast.packedGroup 6 0x3ae2408c4ff102121b61ff841a90cb07c4763486383ea3d6242fc4111d9d21763428ea290b311944f748518d0a378a2a5c6850a95152634285488d2b1a0434a47098d061c22385c6830e151c1e3418706909f159c544428384e20a0a426c3471bc920f6080883c9047208c6ca484b882a3222422c41316fd208e1ff8d928fc7104478947a98fc61ea23fdc8590ff51f0e42c87c28f8f217c3e3479190461e42414c845105121264328848904f2194431482190ca209a3e6c8650f991eae43687aa8f2721b43c94819904221da3ebc8210fad2036428880c8feb21443fa47c590ba1f12001c85d00051ff642e88188c77213c31d47fb909618ea3fcc84d0c750f8e3fe83e28f8f1fec1f147c58ff20f8a14dc7c705351f0e3e2829a8edf1f0c14d40038ede000a73fc6891cfd1a863ae86a09cc31a347304e678d1a399a72fc42b1d3938f63458e3c85bb0b7472f4e4f8aea393a3dfc74b0f7d20ce34588329c3f1a2470f4e2d8d1238b2710c68d1c4127d634689f4879b0ec41e64de78762379a38bc68b0e2d1c7e345871e8e331a2c38c442d876610b234fc6890d3d1a6e344869a8d331a2434c471d8d161c7234ec6890d39157e346855e95571a3455545638d1a158a2adc68d0ab537ae3468dea8abb1a342ae45618d1a15821e4c3b1079114ae1da852a9bd31a3c6f444498d1e1122228c68f08a1112e347844a889f1a3c2274ef3882a3bca72ec74f1cb93d7e0fe8e3a95331a0454c4f5980de0864090806707e2078a7abc42f09651f663ec8d431a02380e0378841804a103c701481f9082207a7a9c1f503c53d3e15a80c11e9b0a240484f4b8fce1dea7a4c1f503153cee0e5818a9e6310341fc4df188f237c250bc0bf107f072402347d99a021f645a78b4b021a1fa603780bf0f6a074c0e08ea51e6205da3eccd570fb203a441e806f1e7d1f6660b8013077a1f646aa810d0fd2356c31483d3142d1fa660b8013021a0ef441f88510fd21fd41db83c107a611042298d530a2a285241fc06f0f0a20fc02a8f3b1e793d1e35f84b49e8b087415a48439042210a79ec1eb1e793cfe0fa8f3d843207840f183f10b7e0bd40334f3b82421bfc002806300c2105420982091ab2354c2d38f358e0617d2799c43d0882354c755c41308ea14547554ed5882a3b52798cea500de0e2c12382b500420182796c6b303cd007600d801c8fe33c74315401d803a0ad23ecc53107721fa43f2885110ba1e143f880550fb20f0a71fce3f03691f660f585471e3a35623bfc7d90efd3cae027878b8f161f64405841a9e53040c37f4f2789f2107278ec5bb0436078a78bc6cf09293c4600980769e0307440c54dff853618ec6ff87c29def073c15a4ef3804608b40324ee585ae0242764c12b056937c623b86549b2b3dc420284071b61363e07b80f118b11f2614d87e30f911e3e42f878e993316f40f44c79856a008c1138068985f07440c84b7f890204bc5bf4bb3976603ac07c8c78976732f40798c54975f06cc01a4bab8ef61e0e42f8782974f2d4c5aa82b497070ecc1fc4b8184f637c2409c91512421ca448e47eb902621043f5449788c2125a5bfc0e1000a018a5b7c0f101fa326a41ec1211e1120ee70d823c906f08a415a47b58032011a3d9c4b709661acc33a8b8085eb09ec1b282f48f2f03dc3cb47af800a1e6e1158dee8f2f03f40788c5a8f1b09ec17a444d8d1e113238ac375047912963c1885f05171dec03bc0b7005d00b625283ff00ee00b46ab828b01d20ffc2028d53025207c476380510d7e1e2c3ec87ef0e2a35440798ef718ed1c561ff84051aa61454389c47509bb1e5c25a428b894a0ffc01680771aae0ffc1fe84051aa604a47838c170026101c6ac81f11d8e014c35f87890f06208442f87b50ef60a2c6a886c71ab6145c3888d8f00620fdc0d98ec91dc90a2e35f83ff080a354c28a847516de3892016c077094a10141ff828b005a04540948121192239b407883dd00a611fe79a8780842716ec0f2402d894a01dc145840507fe00b4109847f01fa368a23fc0e901e203f426e421381d2084c0788f091921084e38983fd1e2611fc109471381d203c47848c9488ff39b43648ec6871f05f40bc82d7074d0dce1448188842703a40788b82805b0ff403b8f07094a0ffc1458e6d080a0f7c0168c33186e084c7618c3084270ff478383df1e2630ec3648ec0805b00b425283ff00ee0a2c73684050e26084c6d18daf0d9e3b1a109c4a500ee00b438983ff051639b41fe821317422e946d380530f1220843da87d7047a0824034802300423c043658dbd07421c52109c4a500ee00b4389828b1cda0f7c1b983ff1cda0ff436486cf0e2a2e346d5838f1b1e120423f82128e270ffc1458e6d080a0ff43c68b95173236bc76380530d7e1b243c48db3104214643da823d047e08240d980691b5a008c010861d07421da43898c2e8f1b0a2c736851508ea014c3c4878b10421f643da87d70fde08f411f8209035a3c0435f83b91cde14b45bf43738b9620dc3d9883a805b0ff403b8f07094a0ffc1458e6d07be00b41b98c311d8630da1b9c4a500ee0a2c1ff8e6d07fa3c1c016840507be1ebc252807705160ffc73683fd1e0e00b41b8837306ee0dbc09b840507ba1c547638b9f174636f46c7805309021e043c18c9510ba217c798878d0ef602840d78e068e2b) (ReplayFast.packedGroup 6 0x185c2d7853f0a991b0e06983fb1ec60fbc20984b31aa613a428c847109921c0c6ad45719f6e305c0698e310d863e3c6a1840f004a0f2c2a28c171aaa34040d985710a5a3e827c7cc171a02355475e877b0f061f9c0288f591f3d1b0e701806f1aa235540698b4b169e350c00986c31ab21314112861b1de63a941ce820304d11b0e7b1806f0d86101c2a383c30fe63e3c3e34e319aaa305c0698f751a023f1c6a183b1081e3eac7184fc7982e3dd46808d5501a60fec75e877b0f061f9c1dc80510a5a07ac2da8f991f8b177c2f186e70c613c0e78183b69f8707e42ef4fc1835a381a7dfc2d30d393ef603e842c9f773e8c0184fb98b5e3cc27c6cf8d1c0d3ede1e983b1081e00947d88d511f6b3b440798fb39d3631da7d8c0d3107a3eba2a6c54d1f213ebe2da81fd1ebe38340f3822908f21e327d6c1fd03153eae0f585b51ebe383411481e71f5311e423d878c9f4f01445d580309f4b07ac7d1c1ad03153e867cf8e319c6238727cfc1eb1ebe089c0c78e6303153e7624186549f3701bc26282251de6049c0928ea503860e741354f9984563d7a7cbc0130f021e146fe877d1c5e3e561e18e0707720edc29281990a9219947c9c82d104214d27c8c3fb0bb62e0e37686dd1be22e0c32a41b1824206c27c7c0d30b4a07e410c81e29eef16bc1018f769f1b2eac0284f8b8efa00ba7c4c3fb0dce176a7c3c6bf0bb53e16032815500d13e0e1b386b90e3d3e06293855c9eff14d441487f89efb0f941f885de9ef7018c01082b49ef3109c2254f778c36177a7bac0d31ee708647af4f7188de03527b6c7ef1ed73cdc0274f6987820edc7b2cdfd0fc93d8e074810d1ec33b446a84f598a5a0ee279ec6251e2714fc2ef4e3184123d7a709c3630f193526265881f0fed2dfe6fe877893df38bc75c48719c62172242fc1d1008d11fe30e885f0e2211fa3fdc6bb05e9073e0e7818a8d9b11043bc8dfd07811b0e237846b18ee21146a945018e121fec438447f87ee182a236c849105906c60808e3681c7193422640d381c635446ab846d01a60f740d881290242354c63b840901e63564029812118ee045423f41b181a60ff45bf8d01005a00940348d4901c635446ab80d316fe34041fe88650d8e356c2048d530a2e00b40128069041211b402887891d5a08ec11e836f035a0f7c27285c90a5a0ec45a58b4f0452089c3d7818d001602140bd40d39aae11b40718d510362045409481211aa631dc23580f301a61e04029446d83e23c4c68040d381c635440798d571bee27bc06985a705c23d046ac41b181c635446ab8f611a0207c40288d5701c635447b08d0103e22d2c5a787890f021e143c384e51bfa1df470781b11ab210547838c1708da0f842d2822b1e8237bc002800d004a00840118d431d7a355436686c31ab6140407480f318ee0bc47a7450181c6354428084948d871054361450181c614046a846cd882a1b1c6ad86c38c3a183c2a283c288db172c3e286c71c26356a0d8c78909ca1e047b08d0103e204dc5a48b4d0b4e172c2e486c70d861b347b18f07182e11b40d8820900d227bc79e41b18f12210c75681b10f013cf663b87811ec637f4002800d004a350c3e2846908d603846a9816b1eb111b63c0878910863ab479b8b49169a3cf410481b18bea17cc11d823d0a4a06c41a683830f8a1f7c23687fa9ec7104c6a9846b0f893d86262806f1ab23c4c7b0805501d203cc63b8e3707de08640334a178032285a7b0c5a71e6e086479ec0670826354c23587fe9e2701bc4318f3c9d7310cc1db4eb582023a8a709c46908d6217c6a94a9b83923d22519c547078527be23787c48e27009475a40e381c60ff41ef810d1aae27bc3898129024a354c20484051ab2350c0128051169e1e243c284e51c5e172c35f8e131aaa15441e683b71cbe112c2178429096a0574049471393de038c1fe8d5716fe3404016886500a2009435f878500d238bc389851514651c4e07183fd004a01a408687131467354c2048d488fb307c402847af8176030415a479b881a0f222a6c5390a9a14aa262c06f044a105403340e393de0144071812118ee04a46a98471022a04343c087fd098a13a40b08519099a132c6ad84410e06350c6ac84dd881e009475744c58f0a38bc6ab83c50b4e35641158efd05ea1aec35984dc878b1f143c040e393de01441e285150a321f64118810d0f0237f4071879b001a00946a18f330781038e3c08d531ab6355c5a78d590c5e169c38187af18ee1bfc23d80e31cbe392c5198a9b098a1f123d7cf371e250f164f780510fb227bc0868d570f023cdc75c8d59078a1ebc37f43c59bfa08ac63b84151bde00340128d431ec2354c23887ff0b4a3bf45c083c49ec311d47acc4df087a0f0275cc78909ca3cdc24381370b4e172c2e486bf0cbe3d641048eb90dfe11ec00284b707ca01a27acc8431d5a08f411d85f5069a0b0439386a507061f8436a4eb998ee082475c8d531e2711c43ff4ecf881e00940344eb988ea104c2718b7317020fac0f44ea380f6024a1e2c6150a8a11041e24e9d8aa606aa6f2c4410781378e2a883ca838307040e982b49b2b103c01280629b27007c644c3b100152dfe1fe806f00ce018c11280251ab2101c6a149ef9aae07ac0f88d010fb20ff478e8d59080e10246a18d530252009410c80688f6709ec3d94877882a)) (q (ReplayFast.packedGroup 6 0x3ed463b87ff1aa2034c65d80eb1da11ffe0698cbb18ee03ac02787870f3a206c05987ff1aa6045c27b814c8fff0dec20783b10ffe355c40ec4751c19206e3ff8d5707f6206c4b6801906f6103c1e583c9169e0ec402681d1103a11d472f800a903b0ec47dc83f90b6237aa3ffc0d319762d3c5a5896d06f6103c3ff8d0118ee03ac40d804f0f123ab43c08019079607c42b88d55038a074475385551ab201342d380bd056a20746a98b4d88e220fe20487c4903b034c65d896d003204cc034820906d608f478a837f1ab5206e1bd896d081e034c65d8c7701d60ec41e78d550ae2355c71284331f5e35423ffc01900da3fa441f478f81d611c408b84cb103620743c787f501a200041e046ff80c63d14032437b9a8625b400c80d319760dec3ff807b169a35540e8804d016602f46f180e901f2354437f812f1ec1378e03d804f1da21e1c6a8879d020e378c37f4b4d80f6350c4b6801901a632ec5a680e901f2354437f812f02563d866a9844f088224940054b4d8ae2355c7b0807b08f6041c37f88b71302016c70647ff81a632ec63b80eb1da20dec3ff896d00322d2c5a78b4d03a23a9c02680bd106e3d7a5a6c0d3197631dc075804f0f0a38bc1dc852d1c4a10bc3ff8d510f0237dc7f1896d1bf23eac5a68faf116e0224445803f03192d364b68019009a2d3404a818311c6002a5a6c0091f5d1ffe0698cbb18ee03ac3ff437b81a632ec1bd8b4981f23b42406c22d045e0ad21bdc96d01a632ec5a58b4f1aa23f8407480eb18ee11ec71b807b025e03946a9837b1aae0fec7838ff10f660f44290853f0dce188c25c85db08cf10dc2d9437b9a86101408a896d01a632ec5a58b49169a2d3c7fa8feb1a0207c470a8eef00a214cc29787810f0a1e1c3fe8e2f101a1e741db843109ee110421784cf0996024c35580b30eee0544233885306fe0dec34a4ff592da3fc600c83ed00153eae0f58faa9fc33f8402787851c5e0ee4296896d07a207447d64feb9fd60f427d5cfab07ea3f967cc8fa0907f0064036883e9fc725b400c80d319760fb42098ff09fc3013c3c3879d1c4a10bc6a887ff08f63f823ffcd431c4a10c44b68d570ae2355402787851c5e0ee429787870f3a1e046fb878910863ab42728f371aa200640698cbb16962d3c63b8fe30ffe3fac680802d1fca0fcc23a8ff18016354c03a8fca9fcb14b44b68d5503a22d3c5a58feb031a0a4c1448d011aae19946fe8df7085e354400c8ff11fca002c1f5807500f220dc03481e9022a0b840674837844e20da7f8c42f1aa225b400c80d319762d2c5a48b4d169e0ecc1da83e707ea1954351877710c23fc403481e9022a0b8435980cf0962000427483c11fe7115c0a64ff1841208ac6ac85a70bea172c11e87270da93fbe0988fed82660ad27f2cb4f169625b46aa81d10a5a00641fc85a50f8a11c47f28d529fd70064036885f1fd3018c03280c3017a3d161b48f448fff0ff420984151aa6356423885a70ffd37e600c806d1bf110ae215844c9fc725b40f88d0100da3cfa7f0c10700f638dc04980b31bc5305e083807b01c925b60698cbb182e02dc4b68d5101f2140c02787850f0e1df43ce8f11029a350c08a840f004a3f827d9c40f1c19378e0698cbb022a04bc0a684f71aa525b660b80d3197625b407480eb18ee11ec03d8e37025e354c3668d4313af0ec4012800a8d9b3c4400984050d9925b67d980d31976305c05b8e25009e10bc3c2877d1e22350c4b68c7708f6041c03d8e3713ae025c0958de29f673f8c6a183b1004a3ecc4b6c0d31976305c01283b1016e03ac02787850efa38bc01a83b9001614b40d68c1701a632ec07580b703160634041808512da07d40394fe5801611d403e818d052602142d984b31fca12e27f3c07d088a10b27f2c5130d5e1bda7f1c3bd07a53f866ca8069043201ca7efc0b302993f2e08b847101a13f260108023056928ce2038a329d9304b47644fbf881e0ec47064e3f833238fc42e4bab97563c427dcc3b11f713dd601482b49ec70ed47c845c98b4e1722783c3fb0dda10e425c4de385a2031a2b8c53103b31dc402741c5881a378a069c571017e15c4069801900d601220bcc6711f7d034e2b880bf0ae201ac00c8fc91ec6034c5a58b4f1eea3f7c0ec81c50b2e16447528f0700c205dc0bc83e507e20d747e583a69fbf15c403587b49fbb1e0c0288fdb83d6062a7e4c571017e3f227ecc4411f6d29f6220854714f93f262b8806b00323f240244fd7812219f40494fd58d660bd27e4c571017e15c40358b4b169e1ed403581cd037a3a947e44fd38252104c7834fd180d610547798ea51e0d3f3e03580191f9b10547574fcb8eb2176a7e4cd9507a13f1e28c84b69f8b10f42a283cc9f6f101c2a383be9f6b01ec6c945b38b663ec62d886549f430fec7e24f9f83163e3e3f38f588d8711ec7064571982e3edc2b886c31aa23e3c6a1802507623ed27c7c6c31aa23d8c00984331da20edc07987ef18ee1dfc090807b005e038405984830122024c718c29308751b0e71886c29e6737c432a85b307f138c61d8840f1f611b0e06983fb1ec62d2c5a78d430a7e15346ac86c31c623ccc7d883b3076a0fd44928f9108921134311812916e6145427182af1c7938c61f9847b1f5d1b0e20380131e660f043f987f7107a1f9c40f8c77076e10bc361454d882a) (ReplayFast.packedGroup 6 0x1f84369510d8b2a389a885c65d050144263a982d91c09441e2538522a20b1eec14051038d5239e2880c36b0e3943fe39390fd8d4a1c2234fc52d085e0eea169c67105a61a7a87dc055063a3d0e7a18786a1f31bcc2f050f787620ecc84450f59122002a879c73d1c0902b61b48049009602b4061819f056943c61fb90369c3708fc70d8052a1df19bc1d750ed86620eaa875c06b21d33f4406281cd0f690a1614281cd0311439e11d82c1047943960248597008d438e7368050a1c301443c190df90064042378c6f10ca943761478190a1b70ad441b82e903c143665c084e0a1af0bb406f5037820a40da86ac1ad2171434e1fa8614a1a3144450750bf86ee42fa867c5bb0c2913360128809099a210c1f085eea19b089481150cb86ca0ad2864c36108261c72506ca0d04c22602863c07b19114316203909aa187149c2ad4ff188363fc401850c190da3fc47034b7f86920842519c0131c0e2dfc51950bf8d960c6a08fc07f023e038285ec0fb0f3d42ee0e890b9851e062285bc1051b2d42d6085839b068542ce0de81889c2338440294071839201c413650b1840e42be2da903ea15b150429d8654899b103c404880110861ff426684c9022a10f403483cd041215142fb50ab80d20584032505b89da416a806c3e9201942a60cc854b8a4a152a76cc2251db1429e20a80250aae0f2a7b2c803100220143f38dfd0efa3d941dc50a588061072851c2ed03c942860fe81e68b5b169c2d68f7ea13f340470b4d49802611046a483c0a13b149429885a908da21422e6c3fb07ee173425c509b80260f0a1d0c0e91ead05fe031817f0042008c1d05099815e112a7b5c53f0bb9205e07c842d892a3dac40b4081810210b2731c1291b29068e0c5818f0346398a84bce71009d425637485dc9fd70e440e3826c9eeb11d42898fea804f009c7ba441f8a16107a677c50f09ea33ba829c51120a5424e12681e2a1233a2c0274f3187623cc26ffc5251bfd423e075804ea11b009420783c8a1170b5c1d45089814e1132843c2af053e031a842c77d100a10824c2c98b130611544c250839ffe00ba840ca970f720a0a83fc255075541f61ff907b8a1a106283cc111013141de24f86750de941d626a836d0e3941ce34082cb013a1f0a838c0450b2e0f62837c44b10b141b61dc8e8f083141ae13d8f40a0d309e40c65067821e1bac25a5065821a12d2831c3f300151e2e3c58050a0c3186480c505f8a5a0762810c5371be12a0e1fb81e694ff02a400546e58dca19e425a4a7b86d20d9477e49ed8d4a408436a882710dd27a64f48a7b13d611644f64a7b88ba116c54149e994f627a42328a7ea0bb13cc82dc401083d3406747841a952f19746804a939cd60eda548c68d0d16182a547c1eb03cd27ce03c809090b327cc42c8a8f08b6115c5494a8f9522118454b485988c6216422e8a8e9aaf026404982791aad416651a8a850ada2a2282bc5a708061f12267c115087a133a7fbcff70839201e403841ca0ab07c42e549ef93de1e12389c1290e25414e7f18420a0a31e143c18e2f10060edc20c842f09d212d225dc80309e6106225ac4b507d212ea827c4ff083102b605680a5009141360748090a0971e740a650498432411e1cb8268a08b16d40f3504381820e740c047eb8866124e1db87eb092541062798e929e8f01443c188030f0a38bc1f483b70842106c21784e91e8e3b1a81fc2ed03cd40f600983c0a07713fc2198e92a07303cc027503780f60bb40725035833215a40dc50338312062c2c38846a0631c7438b829f0bcb18fc34e45dd8bba0fac2f2502f8bfe40b60d3855c90671ab426888328e0f0b7c063435786ae1c1a815c56710a10716117812700cd007e1e7801f038940a62dd8f52a04f0d6c3c650258cc2124436a5023804a103c03250218d4a1c1a39fc73f06d6180c71e501f8d661e341b18f5e87071c9c1a68382a03b18fc32184d108960abc38d4e9f8bfa1c72734ce9f0e31105e20084171cd2132280dce171c6638bc1ef8805083540662d785e0a02f1ab438d4f5188d63d4271fc7850f0638bc71f83b8a02b11d420883f8a027104479050118806106a79fc0131fd228ca431c8631e7d3fa67f4886ca01f07d41fb847b08f2078c0f382170f191c7e1b6871e9c7f004c3bd87f3005e00c41e182c71c7d3d8e2d78f6307f11e9e3d387bc98ef31dc71b500b836a402c29a4f9b8c3e3e6a7f0c4751fc140361fb85dea01720843d2500987ee12ca803c021071940168018e891fe9400e07c804ea0031df47884fff9fe2106271cc1011c713ec6344859a8d5f17942ef86af1f613ff6209812900c53fee3738519096e0fdc2ed4ff98f063fe440184189ff3004c3c087851bfa1df41e0845b005d3fde3e288009feb141c20c4ff18efe202a7b2cf6507853fae37384b09fd31fd44024fe39d12013a7f0c41309bd3ed64368e8900a13ebe09484c49f5701bc26282251d4a0e740e382629ecb15a47034f618a2612da7a2c5550569378e2d786109ab30fbc02d8e369aaf01e415a4d559de20ad26a9c1cd008d35467b283b89a8704c403143e38fea0f8a680c2bf0d2932ee25b84b30cea1abc32a43678d720d9c38c4c7786ca03923ffc01900da1bfc0e087fe969f0fec2ef4b4b82663c6a4b6c4550ae5206e02080928fff030c3da437b815e113a069c96d06f6)))) (q (q (ReplayFast.packedGroup 6 0xa648a88ad885332bd40278783100644645988297825e3432001d14d1ee620440018b2301a62e2c87d8d6b0d7e2b848ae81b0800720448a6914b1ee642f40018d6b052e2b740f690fb00a21b2c3c18af3100618648858af0852f06c471c83e907ee178c35f90fb16ae09d6200903a800704dc14c82770c720a5c31b827304e217045a881ed00a21e243c087d71bee000c57380f1019e035418e831908e20ddc08e86d1104e1e52001c27504ee2d440f680510f02000c00681b100f6418a85ecb1b1656457c07e8e3922b2013a7fac78322ad20468a68f731612204459dcb2301a62c048018f43190520467b9914d161235ac8a5849916762d043c487d710222b746418ad2902345348a58b410f06200c82d87870f3a3dcc59d86bf0b6a178c1f48ff501d213fc408841c9feb01ec6cb80e1161e2d5c08a850721792d06028804f20060c5c57d4b3b96362bd4365900316821e0c30c88031676100c7fa5161876e3a3e7478420a2bf2b646b58b2a9ac7042c0908d62a2bb0fa41fb85e2a2b73b8480151598f062cc48abc80320b5455602787810f0637dc401915181aa0f7483d514b9ee640342ee86bf22962d3c8a88b0909322c8c87d80d2a2a345446b5915321f606c456e50fb84e609c487d515383622b6224cc27304e22c2424c8af515f643ee0f680fd21f54546139827116a22cac0f680510f121f5c18e80f103622b9a584cb5116562c248a7c1ed19063d0c028514d851e063a8a5c5dd2162428480f818e8933400c07c85070f0e383c2198498a293100c81d5147882604a4033514587ca0fc42f14f7b9d4a3dea8a1c521096d450634780af05693ec63468fb0a27f042c3d78176a27b03ac0ec513b95a635ac5844f3581f203ac5734a7f88123cd20e0c01914fe070289cc0bd0f6944de07b81d8a26b3cec436513381fa0762897c3b91d1e416a885d01115c11f8639387e08c6b0bfc31a478f880a1e3a19fce5b067d35262028d48a1ff0ffc7fa4ffb87f63fea23fc41108fd1ee615f87b89ddb07cc776486380de218a79ec2031e7929b60ff8a6c8c270d7c30950f9857e442a874c34d21fd42a62b490a8a07f07ec81f50678a32419a80fc327203d071620a81c490bb15a442e4edf88263b7a850c5b52141435e05384aa9cbf1a3c72f42dd8cda0b7284dc3fb17152ace27484b693a709bc55990ac93a314b46ba49ad93a226b439889d2a0833cec20d4f7187f643e2389c1fd0e253cee74783b89e1310bc82048b38a2a09cc40e84e3170204344594ea381d603c457d4ea188160ec440e4e718dce0fec25b4e5588f6040c25b4d778de62daa6bac3b91d1e4042541d03705da07dc5414c8383da320a6b5c0f3207239c46b54d71817e3ad26b5c27704e63dc22bcc5270af237aa6b1c07b21ad356e28a84b287430edc1d0804e9a1b041c7844c8384e609c407b8c82998f1d4473f4c8386ea0c62611c013005d2db61ff909a96d711ec08484b8842f07dc174821703c129b62da82e903c91fa63598e548e27074429f818a807700ec6ad45c385be1a7201dc03b100640445368d76807700ec66387830fce1c4c6b1804f0b86320c68645c381d2170c6118b6d16d61fa26a7cf990b6a3e82641c5c318462db45b5804f07721f6402880e90a5a35d40f583fb1ebe16d40f3818b0bc6407c1b181cd037a11ec08f82b48e27170c611803b198e02fc3894a6d8076331c2e18c2300d6170c6118b6d16d643a2389c7830fce013c81c83b701d2320c2178ea2807700ec6b18713015b02b4401471380763a846b140ad8f06400a01dc03b1aea143421088030f061f9c0288a6d07710116201907a80773c942e18c2316da2dac3c187e7009e01441db83b901d203ac0f5842f0a5a320c7af847b00f6062c71b80930076011401f80ac8b87356c38988030fce0edc2178783009e03a41dc80510866358c6a78a6d1aea0fec259847b0b86320a536c52d03d614c40f88d711e7634322e1c71310061f9c1db84331ac61e0c02780e9085e353c25a83b90a5a01440f588050efa20043fe846908ea35ac20084f30f8e170c6ba8a6d1f4600d2842c083001529b6064842f01d202cc22b84630132132c0bc901f019629b26a7c71310061f9c1db84331ac644bc6a783b1077214b43c1805103d6421466385151ad61004207883d190611c43e385a50b8635d41fd85e32263126c1fc512f8e26200c3f383b90a5a1e0c02881eb100a1df47d18e068e274214663841b07fa10041ff84031ad6353c3898d76969f16d45a7511b885e2a4a88cc40122313ce68148f38a10b4214069850d0772076471780e901d62014641911b0831421629680d30a1a02dc8428035035a3f6c7695085a10a034a896c1f11ddd44ae23d83f90fab0ecc3ea511b8802446a894c00d1e05449e1ee8418a24b19bc34c51238b7e0bd276cc5bb1db14486401886ca23f183c306836d0b72447626a871a9c73120471c4de58026379288dcd971ad51fee0378e6281bb03743fd511989f6106288bc07b01cd20fe235883e952f00640368ed48c27056c845460d8c260fc430647b9a2161ee454b511580f6037a814c3b10052002a6f2c4051bc90cfe38e8e4b06c20cfa5d9c21b20511f8635287e107051e5e3cb8bb2a227196c2b6911185921a523edc7cb1c8118d63ed87cb0fbe1eec140863505c9443e33182808fc3) (q (ReplayFast.packedGroup 6 0x1dfc8c75199822a34328c7d18f0069465e2bb83cca13b37f43e2909d078546562d384070f89464e3b083aaa3231104492518f835a454216dc2db224d46361b0871c9edf3dbc01842db85b6031a8c5d15101a53abe20a802f001a3aba8c4c415006206b40c682891695461e3b18cb6a30b0b4441b4f9587920f342a883da95c3004c1ff88031002201457087e71bfa1df47ca518390da46061ff8803100220143f38dfd0efa45b41db517f87b60f2a8bed17d09fe10828bec8030fce3ae28bdc07921b545e641b81e2a2ef365c6524a578f72295a8bac4ed17f53d5e23a8f569ec311d47b0517386fe1c0c39c51718aa20f322e5c5a70b953e4e00680648a9314947c98548a2df404440187e7076e20143be88011bfa100c8b6d03d22d7115c6115169851206328b3c8030fce45961dc91638a5a44ca8afc3db13694566424882d10b940068009010a27321b4800d00110090b6e14783b7077210bc296912705b60632878d0f1207d433e20a868b0d1a08ac86740d780ea035a88bc37501da445c230814a810b02140054fed901a37bc74e8feca18b11744a040498092217c1e8507986161ee203fc07f00153d361ff84011a253bc613e8279012935562838d288a03100c1ff8d9c88db02f403c80928187030c1439078802f0efc1e0801707720edc4288665086211b221fc1cd037a0ad2105c3bf0be617bc21f84410416140238ac0591aaa3bc489c40d984f6074400c90c50186431406d80d91e9907be0f78714a2af0ffc68051558016454e03c8836816302f403c80b09eb701941f683f10826002c0f48061015302a47ad515183f642e28a7c117222d452e0fd8f0ea27b3b24686513b8b4e21c289cd13902693d161e78ea71e8a0f2a89bc1fb03cd355600c813100b23552778c01900b23bc47644f6b9b2601e41d88f3306e63dac41b8ece86e707341b9513383f645327b5c019026604c415a8837037a06ac7b5818aa24f0a3c83c511781da1e7a79cc133045e3b3a096c1071a1a01ec04b812b025a3ce25b3c40f16cd3bfe72f800a81af3bfc06b510b8e22187442550c59d92154c86250fb86fe13f40a750c59d9201640d550bd80ae002a82bd05710013bde0df8ef6a15f11ec25c509b822e11c426550638f9a1dba7e1c07b020a02425a5c2b5106e2d2a7ddc481222d3e7665d83f89efb042425a4f6b8a4e3e042a1867b21653d6e1b280db02693d0e07b814e982f11ec60b4f3b86f2053a79accd71af23c446184f3380323afa793c279031d3a8e0068fba9c2703dc07e8cd69b8f03cc70884949a8700846a1449588de03cc24a4d6b8d161a3c09484e699070a3c0858c8299e70ec41ea888a99070e5c1a14bcf87d20fdc2f046ff80461bfa5e6c06f004a365409286fe96cf1a34347802507992d5e5ab80f101fa327a5abcc8101e635820eac2030c4a14fc0e58fb1032209e40ea4b5187f617742e685e29683331407e8ce8883f100c20f4b3b880610046e24b3188060ffc6164b2b89da14145e74b1b872e0e8c01d41d580de3df458d821d04423dec1ce81d504d92c6e037806500ce099c010812703851ed605f87b4961f0ffc2008c289613081437985dc95f716d47e147ff88060ffc66941d389da141467941c1838201b48118221043a365420783b1003244e43da8ebf01861ffc8a0868d079907060e9806d2046088410e8d95081e0ec400c8ebf22820f3434681c095eb00641e8804a95e70fec7994af187f6176c1fb84b095cf101c81e4ae187fe004c7b24add8c4e104c11285af1eb52b6679d911895a7100455bc4710f892ad63128f6a93a711bc2358c90916716d410c81e49023449c24a47958b6a0864851463984f209ec1a0463784fa09ec072461989f614446e3449988023c9a001c1fd00050c76296904084ef01547a1831884df151c86240d588f640da064c07b020a0a3c04b40039ee6000c296826f01922c8c06981ed1c29032613780d5000614b47b984990a5a2c6c0649133165509be06a80031ee609bc18e8ab70a7e150429d861921362e2c379810f1be212dc28c82768c332adc1378d6b15c206c42428f9c863b0354001852d063a0fec379810f16e6410420184011e1e2f3218ec0030a5a0ee47178805202242bc7cc8bbf1ad62bc213bc5b51f3218c42f040d580063dcc06a831d0a5a3dcc13b849987721fbc7178f37100a014480881ed1e1e2d9a13bc52d163644dc57a40d581aa000c2968277160242c489e8ae084ef14b413b8771009e03a429686f307f60ee47178805084213a425b847708ea11e44e980eb0c3109de29686f307f6042423d8b6b096e10bc2748e8f077503560018f7301aa2c2459d8b090a5a12645a087851c5e0eec248905e81ab000c858913b1e6a417a001c00301aa0fec13b429983ce384c0f142778b6a42840c7901f0bc50356001883d0531032613b82731636032456c80f1009e1e046fb80cf01aa045423484711662104c45940c9819211ec8a94299800645347b98299063b2c8c069914f16010a667b9827704e60a6418e863703da01443c487810f061f5c6fb880319062b4c75180d507ba106a31bc27704e62bec56e8ea322a90c767b98299020e34346cb812b063a07b402887890f061f5c4018c830c334174587431d84de2ad47af818f051220da14cc27704e62c6c57a80f7009e1e043c18df71006) (ReplayFast.packedGroup 6 0x38543c58a931f6a1e243c1852d080221942178ead10061afc21084e90916142c8d381bf1d7600b48e88d84837f105409484e1037e00942a88f391d9e3e5423f8209045a111c11d81ad20ca2f1c7b341bf805a47446c6861d0e220e6c3b441979f9e06fc736917d0bce1594028878b15263ed47698785080210bc21a8d910a1611843be8e2f1b86375c6228551005e00d41dc883d021a187483381971942359c2a480f1144106fe09481be834715cc06b81a303e21f64777878b15261e0c2018865085e200c35f842122fa13a48328dc8834715cc31680d70d2e07ac0f681a30bde200c40287e70efa0ee41db852d086a469c1ed91871f4626d409b8a35006a02e4230846315022a240ba8e270e8a1d445378a8d0fc22a2a0d1c0d70ae61a5c0f681a31bb63b6c6b641a38ae6035c7e9918707b604a4209869703d618b40d987e3004a3b3c1e58e2103451f8e51a90c11fa614046ce89f51fe235d4543800d109e47140cf8e988d2f01443c58a931da61e1420184610efa376c5eb8bd523422ebc626457381ae15cc0f88eef22fa1e2c5498ed30802219421784e90d7e1a5c8328dc08d2f035c2b981f11dde45f43c58fb5152610bc769850b235a00b46c390671b3515ce06b8697082a1f8c0128ae107b60f2c2a28e6d00a21e2c5498ed30f12100422f87731ba231140d9857295c32d9c01283b100d603147998fd08fc7179c7e791cd15c2438c6c887831006417234bc0d702523f4c0dfd1ab22fa179c8e68ae11b12438c3f187831e0a367a06bc1bf0fb21e0c40187850efa1e046fb81f101ae3ed43c58a93202210841ee83fd0802219421784e909161afc28684610d2e2c6458b8cf119d2334c23a84b5004a04b40748c63161636547f084e300e6111c76f8f449617009458b8b19022a04c409980d11e8a00040178c008d2f06fc0f88a930fb21e0c401842108c2142c286878b10ca1afc24584e9085e10041fe8fb50f0a1df43c48ead01ae3394012801f00e63e546ca9023015e08241b4823d06de1a5c75b8135020e12d234bcd9520460da40578ef316ce136426b8c0316161a5c6754c03803e12c47658eaf18053396666910b19a906fe67281eb03da06fc6618f0f19f63b6e8b39010837f33940f581ed01ae06fc401901122323b6c3f78f37009e03a40758f0f22ee375276dc3b90a5a3c3c8998d72837f07b40f587830fce013c80183b901d614b48998f27031e062c5b28d5f18fe0a240df913c99db10042798e8c99cb2a4c06b80510f0a328c3c18803202233ec3be84211f0a118400f80731d5e2ffa651c0510f063c9206bc0d70fb21e147178e170f06200c3c08df703e23ed43c58a93202210841ee840110ca10bc24586bf084213a4791850b199e33dc6728ced19f20ec401284b50fc603a408381151db6317a06bcca3004a0ec406b81eb2002200c3c187e7239140068088f0f2001472602781ed03d60ee429691c9229a3a6c63f40d79946014454987831006404480080d7085e2d9c01283b108423afc2868c61086604b467350019e4633ea06bcca300a21e0c40187811bee00941d8841b07ba08ac00580d71d9d340607880eb1985328e8f391e903d63c3c2808d0123d2013c8e581eb03da3c3c80083d1077214b48a68ca31a95472e0758cd107fe472a8f4c05123cf1e0c4018f859e4621b4668483f907e2d3468e883d18d13b5e75a8c95081e009476791c51f0a04546d7809908e20a3c76b80f101a50f7e29980131bfa0f7c1f0903d084642728f2cbe3156e30ca8f1ceef1869432e20a90ca956f101455b50cb831a08ac77e828921963c6a8f0c1b31465425e7648ece9f9703ac84b8fcaa3bf0dfc0a951dd876a002a8edc1a70ac13f2e0758fcaa3b304bc17a51c1880647028ebc83d229a31bc0788d089e9b44cc6834e3f8f06200c7a691d71c7e32a488c8d12a3af2fc488c8c0ca3ab14b48a651d3805a362c8e8c10f096916b600680308b5716ac2d651cf8b7e078a8c3cc4d2022200c3c187e700a20ee40f6852d230d4736615886d10061e0c87151bb859a0ad2800c5010836200c3c187e700a20ee40f581ed0a5a461c8dd9001229a330a800c41b10061f9c1dc852d0f0601440f690012266352a8c3d133183d17be808841b080237522b7ccb50b4e32c431685311c2e151c3f68e2f09ca210c3b988050b8e17bc2b790a50d7e1c04394869109d2461a7eed13510da14b47ee8802994718b489a886d0a5a200c3c1805103d624b400c818b13ea2a1c74d8ca50a8e328a8e5d1351e5614b48e4c0f101d644cc66151c7831a0a246a951c5882604a403451c3882a16ec77e81e303f62e04425857d0c2947062d385f2a37f100c1ff8d18a37b04546ca51bb95c236728dcc28901312b86570886ca36f100c62344e18d1e1a2c27051b58a8e256a8d9c1eb053146c676791af8452089c0058079056a45a677b91689d770ec40128eff1f2908be049902901821ebc1178ebaa35b04a48d5c22b1d9d035e08a80d69e53048479451a9900a41728d3c0bf009146961e8815b1b29354e1d8840f20463654752800b034e397c1e64049803201ac0628049008e0ec42078b671b2a06f479981271ef503160628d52a3470d741d351a180d600643da80bf037a07340248ea51b29467e000807687870f7423991590785467603c800aa3370ddc670518f8fde))) (q (q (ReplayFast.packedGroup 6 0x8b20f7ce390fb21e143be87811bfa1e2427281f1152610bc70a852f0a6614b42f381ef1af22e3c5c58c8f1c0e004c1e18f6f0f8a08fe147802c83df3ac40f7423b9c7204a420a8c31045b145423a84e322662e047a0415982b20b6a0cbcdfd0efa0dc20acc5310a5a07c4042803f0142056461c8ba9175a36dc0288a930f021e1421784331bfa1df40cb8db11bca36041d880252362103c01283b1024e049477b81550417082c81141979b5204345d68ba9082604a4755851508ea10f427184b307ce065c0128ecf088e3b7c77b820a832f360481e8013005a0a3c7b741598a5a07c4042803f014205640cb822d0475082e75f820a8477208c2d381f10fb22a4c3c087850f8a1df423481b1047632142388d7a847737f41b891e4832f07c4042803f0142065c116c3b1004a2d9c7678ebf04121f643c48ead047606b4105c18d00160a248a941978b4e07c43ec8a930f121e043c2842f086613946fe877d20aa1afc0cb81ef8a2a41920acc5a70a6214b40f8803f014204a409081591b5a08b46494159807e0494094812703e207bc1d88025081e2d9c75f8ef7238e05560aa815902c22a4c217809300fa397c83783cd0b020f220f7c03f0242049409485a703e2021405083d3089e07bc10589af08823214116c051169a1e02105cd7b1866004c0288a93135e1e1422b8f8a83df169c0f8815502c21f6454987890f021e14217843309ca37f43be90550d7e12d40cbcc3106e235e2062c06b003203147e983b116ce3ccc6a94085a34e00fe050803f00e615240cb8c37016e02140f781ed0a5a034c8c783b883df11fc042cc3700a22a4c3c28787085e10cc3be8e2f0f3a369c788822d1afe034c6ca81150109065e0f88e15032e00fc03984dd03dd021607b808483df028401f81f1152610cc21784150fb21e1c3ce87851c5e1df42a48f35045a034c11580f71bea02120cbc0a1007e1524039820b03e22a4c29681970fb21e1c3ce87850efa1e2475680f703de0214104811520460184612800d00ed082e0f88a93086610bc29785330a5a1f643c28e2f0efa1e046fe878910863ab42728073077a3c441e98f3523c630e45648ac5045a169c203919501a641544da86a706ea1b24317823f1346082c0d6875d0a8a167a2a4c0a1007e01cc5fb8cdd03e21f6470a8a930f021e1429685330a5e10bc21984311bfa1df47178cd7045a034c2a48cdf0ae6137466445739de610545838b031bca004c66c8d43231115263ec87850efa1e046fe878910863ab4272842f03e22c145808b071606169c82a86c50ff22124417886f06e23324096902318b208245a6823b047a42a487485f086e345ac573431988a63fca042c375029611843cf403f86e207c470a837103e200fc00c80a10a5a14c4299852f0632337c66d85a703a244cc0c6818b01a615243ec8a931d8610bc66b8cc901a6169c3c4878109ca210c8ca90550d4e1afc36480848a9307441e78d9301060132042cce11bfa0a242d38b0516022c1c5818cc9005a465410584690a8a02142898cd9169a316460b913d03ba06aa042c4b1096a0f9c04243198a5a0dc40f8801901421f643c487871d5a1f5c3ce913301a60dd4759818d152614b489980d306ea03dc0f8827904fe0a4c0f7831904120b840f48c9907e20fd42df8f1b0016045403e807b222e2b9432a4371814233741b8877100a2013c80181ed01d6369c06980d519290dc60508cdd007e0064296837103a23f6c54980a119ba00fc6dd801906e2074429680510f120634144827f0f0e1e743eb87810aca2e945d08ba3173e10d421984311b4e16ac89980d301ee0dd418c82e1182e32545a691171b5e045406684130f8a3c6c016883700f2364a1b8c52d0c5a0dc423fc1ed032d0dc66da852d00a21e24756913301a603dc1ba823f035a15b40c682d312c20214511403f86e207c401f8e1485b707c470a403f86e202842968531007e2c0c5838cdb01b3074400c822b1f9a3a7477e8def2196036405e91c3009900fe1b881f1152610cc21787d90f121f5c75685310a5a028401f81d105b500fe0f88415007e36921b8c0a119ba39b402887851c5e0ee429680a11cda01443c487d71d5a1054549842f0866369c01fc03f05b744cc06980f706ea08ac77e8e59031900fe00c81ad047608fc104837500ca034c01f9126845b0a3c16d8111034701e404b4197a266034a06bc6eb1ef902860d180d7014207ac0f681f10aca065c1b885ef1006200440287e70efa0ee41db852d0cca10c47809187045a3a8c1d8914d1ae6359c5b18b5f001616ac03d8ad318fd0dc68be8fd30252461c116802516ce3b3c1b888032022108477d8d7317aa372c2748de1021e3aac1cd86eb088e05ec8c2834286e31e0c3f3804f07720edc074852d06e244cc6af4371885e04a420984750a2a12d42718edf1c7a1d04833817b16c2089c3d7422d8a02106c40191810fce352c0dfd1d50771028606b81a3032e01443c28e2f077214b43c1880320221e046fb87891d5a2a4c219842f19da1e2c7da8ed307ba13a4285845f037e219435f91d3076200945b38ebf234241946208b3b177e2f0c09b8e39238a082411e90e70476327c0d791331ac22d5c17e8371014106fe1fe8dd51b9614046f081291c72043425a90671e2a3b3c6528d730e7e1cf40788a22832f10540cb81f10fb2) (ReplayFast.packedGroup 6 0x65e20685511db105563c187e7074104c60d2800a81b300941e440c981d6045c87d40bd88f6042425b40a19c2e374a01fc28f1f85007e08390ae802f2d9c5bb4015803e39b401f8017002a348c00f81eb1a7a100c81d8d2b014234cc279841910061e0c3f3804f077214b48eb40a1807e005c00a8d230142303c69e8403207634ac086801f03d62cdc59c841302521454755847509c602f468b80251d9e111c76f8227056a1ebc144817b05aa062205ec017002a460c691403f802e0054691801f196600fc2018e6d1a79028600f81eb002e005469191a7196600fc2018f0f1a7900fe28684191d26200c2178783009e03dc0758d09019231ba00fc017002a348c00f91a7181e2a4c0288ced08661e146998d2b0efa38bc08681af238a08ac00a80171a4601443c18803202234f200fc017002a348c6518cb2802b005400f802b002e00fc05081eb03e604c4012840f017a3c3c1178d0a817b0ec40128ebf16ce07cc0f584032022055484f88031d9e1f9c0938125077214b47a68ef70315028601f8015002e406c70a8ced0a5a02f406c83b1004a3afc5b3822b0142471469840d9817a0ec40128ebf16ce005470a852d21c2406c01f8017014234e205ec015003e01443c2877d15264384676901b002e03642858461184602f4689403f802a007c015801700e600fc0f581f302620ec40128b672046055478781971969055675f81f30806404484f88030fce0ee429691af1e9904c60f981310836200c8c087e722ca33fa01fc01f005601cc0aa84dd002a007c02890e1203600ac00b80d91c7e142c01f80bc82ab00548708017196a143406c401f802a005c00f91a702aa07ac0f98c0522663c3c2968d751821055600b801f234e00545498ced085e10cc6068c0b021a145423a8f47096503667698014803f005400b801f03d607cc06c8155032f14345b3840f004a0ec4787800b00f6065c89991510af20f2c1e6859103de3dac72f41979a163194852815981d63f8a0aac02507623afc5b38bf1194e0a3c6c990b3050a45ea06cc01f03e607ac00a801701b21434098909f0832200c3f383b90a5a3d348998cff22663f740e88c04826339b48df40d9802a005c5f88ca71952454478783ff03a215ba00fc0151946007a05ec0171a2a34648858d1a803f00548708eef002e2fc4658803f196a007c654403f9f6a005600a802b002e00fc0f581f301a644cc8a88f0f0a5a06b42bc8d250772169c3f287ef0efe3ba4655883f1a3e104c0f78e070062343c00683ca810b127c19e403f802a005c5948b251526014470a8eef08661e043c2852d1a4234746fe877d1c5e00fc08681af010a343c050c40f076246bc00591c5204601a403c8154810b06bc5948b2500260dc46f28e071e063dbc6928d1f035a01e41448fec807f00ac5948cab00e602dc03b8f11006a003468781ad0762082a016c1f32315005600b8c0916522c948d0802d1c2a3bbc00a852d1a420364692402d96522c940f581f301a60a3c89990b306e614b486d81d9017a01e482640158b4e005c6048b29164a4684655801900a22a4c70a8eef0f021e1c2178435086610c4296852f1a421e7468e913301a603dc0168d1f0826005468783cf07920f2c75384470aaa2d2a00accab0b4e10bc0168d1f1bfa37dc2038015232900b627b8b4d18d201ec0838d0d012604547ef4015981234840e8913301a6006400a8413181234840e8801916522c945918b27031a46bc113822903160a4c14487d50e2a07745a5913d0d4602c46348849087a1e941e083bf033a06dc46280cd11a500562098cab16522c945918b271e3604540998131025e31a4239884906320f041df8001033a00542a280cf03560b8c15a82b70edd005e0508085002e30dc5d28ba1007e05642f384151cda438c5498785085e10cc3be8e2f1b4e0ee4086852d035e065c7ca822d1cda2e945d091c5005a082470e8db4832f1e1471783b90a5a1df46bf80131d7a3dbc11f8f9682b302840428017186e36ec0ac8d7f004a103c0cb81ed01a608be89991510af20f2c0f7c59107b5065e0508017010a30dc0ac8d7f17462e7c01f805115261e043c2842f086a10cc218877d1c5e369c1dc883d0a5a32540cb8daf169a16ac0d98e1d006a08240598ed6832f00941d88ba5174247141048e1d235e36d20acc15903da034c89991510a5a06b41dc8f4b1c0d05660288a930f02065c3c2402d804a3ce422391c522d2203200bc1ef02b210540428ebb03e2005c02887811bfa2a4c21981ef014200b46bc8de51b4500b60f8801700a21e14717877d007e043401681af800a44a2016c03f03de07c4549842f021a06bc050802d107a3214042815907a638542969133082a034c0788a1308a608ac8558a14835f113c72f8e08805b00fc41e81f1002e01443c2877d0f0237f405081591c2a14bc2968a93086210d40f785e71bca381c0098b93172e32440d783c3226600b484e401783de0564042803f014230cc5628acb158e2b2420a85e703e21f6470a8a931dde1e043c2852f085e10cc7178c31107a04345f18017184a00947ca822d9cbe08ba00bcdfd080a110455b85a9002d07be0f88a93086610c4050808502b207c470a852d007e04a411d91ab0fb21e143be878103e238542968a930bce07bc1168d79171e2e2c70381af07bd08b671c8129082a)) (q (ReplayFast.packedGroup 6 0xcf40248bb31536331429683b91c5e2014111d01101a5087e10f8222867b0cf401644dd820a38da0e0c06d03822bd2252c27903110f7e209812f00c50d962dd8e188447088c15a433d8392454217ac3b90a5a0cf20d1c21909b9054607b80f91831031610b915103760ec48a881c7056a009c8ce4031806206b47a440a184f246ea01fc4a5009d00b602480c5014200b45fb8c350a620ee43f78f370ae2400c07b80eb07bd00b60a88e170fde1dfc05080c50ae23bbc07481eb03e6034c01680eb21720a3c0d681bb038e00d4059803f01222b94571917a805b07cc06981eb1c2e1f946fe8049160e2c0c5d98cdf042e09bc6648219005a103c7678f530376071c2de90db228215746f3415182a23854028852d0f0a1df40fa82191d463d4c0f082f507ea16fc1b291331d361e320a8c0a1018a2e6c2e081eb03e6034c10c8f530b7a068a050c0c501420544777815121c22ecc6254151809207cc0a885310a962ecc2b880eb01d214c46ba8ad9188e365c5f6454b976635d4600415197fa30745d98c4b0b4e100c20d88030f061f1c027846901d640dc5f440a1843203140a880510f06200c3c28e2f0efa38542968eef21c201245d981f51ea633dc0f085bf2232028489991d905e9122638883cf84363cba0a8c0c503d607cc10c84890b822ecc7a985bd03c209ec0a885310ae235d456c80e901d6068c6b48d97190105460f581e104f63d4c2de8bb303e612242e08151034635ba0a8d0110a6608c48088151100a04541e741a3a2660a3c8a8852d1c6a150c0dd81c703b218f486d80e9034514ce7c78802891301245d98f530b4a0fac1fb84890a62385c2b88d750fda38bc07484e5100a171c21086bf091e13a425b8ce8891333dc76d8cc082a345bc0a8444f864602421efc0d317c6035461843cf8efa0bd67a983f103ea0864751806884d340dc1fb90a2845b394c02740c58396031413440db84323b3a062c0db045a2ecc17a90e100922cc40628e8c80e301c478e43c981d63caa17ac1cb03e607ac0c591510a5a44d460a422d81b60bd411681cb03e607ac0c5852d03b22b64075821922a23b3c60d812f17bd0bd606d81970092300402490e103e6072c8a88bf281b708b40f581f30396036c17a83c922723c3c8a88d4c87930f7c80842f5839607cc0f5821905ea0124787915119890bd60248573202211a440187830fce013c1dc83b701d214b42178489032245bc65c856f1995036e10c8ecf004a0ec40f585491ea616fc0f082f501b6002a1d0c75102f1054680888031012201440587e710861df43d083b900ee004405b8ee90a1a054416081b50f4620ac3d5854b23820d241064385952611847464269805a08aa062c50d180101260378a17009101c61128efd109607dc35c82f480932ecc024806f03de0864811914700e236dc6d88e170fca37f42f8407180de08648a39023104601c43c5404983de01bc10c902300e20e842d38049026e08c406283d50746218c17b82010d4e09a45218a3f13ea0d241c28a4710e21f7c2f5853310ae29343a18a4b058a1a520f7c06f0432072c362412581fa03c464740c58b4e21c429890e11b7101c60378219009207ac0f980710b82218c7a9859f042e07841f885bd0376071c13d8f7b0c7a150c89940719636072c1314049824a03145d98071009204940f78db7079e38ca0f7c125009201c439085c10c56169c89d85311c060f546be8a49080e08040f780d31b4a0f2441e8c9280e307ac78e804903e6034c1cb81eb024a1c8403785c10c5608641344049824a031403781250092113c0388553044a408c8a38b0f0f15154e1ed87210b8218ac62585310d262a1470f8a88889f00ac3c5844f07b63b1c028899304ae1e0c4d188030e661082024c12500e21c8403785c103d607cc2a98a970c5601222a9c7210aa63c74037862b209230822a9c72100de1fc422740718e4204942e085e70c56169c037844f00e238cc2a980c59bf203141e845538e4217042f3862b07b6292420f82011006307474086c90b9501c639081250b82179c315806f03d6154c024cdf900e2469402445538e4204942e085e70c5601bc8af444f8056457a0f7c6c70b4e172c760883510721f147178489076d0496390806f039607bc1128415098a2a5c30f81c50c3a408c8a3826b024a056c2dc839d02c6113c38d860d07a6154c2ba89e883df16a40f78871079f169410c8f5283df14b454d81cb00de0f3c0f78862879f1c8429683cf039616a40378e0307a61a5c362c8630d4f0e5c76246978e420914110824f03221c745218179149a1cac52543cf839601bc731914703160f4c12283ce8c3b01bc1129147038a2a443088f9b0c9e1c6a2f8cc391bca36022f7c219228d16a60f581cb0b3f01bc43183970432098a2cec8470319154e2ce85a31f62154c34e86450569164632686f4842b06ec10a82628af31a2c3064573a0ae40422b7c1e303c20fac19384b88a93072c8a8452f84f209ec19d44dd83ea099a23fc1f503cd10d610583b887bf3e7c40143cf8b4605e40c643c98d9203c476041ef872e07ba1e1c805083d0f062aa859a874314c489d433d851e08040c742e3896a43bc3b642db8402320a11fc3ff207508ee217822f9d22106a116c1cb04573854105c52d1e9107be100826c836f1c7c0bd41af8fce06fa0cec4331525) (ReplayFast.packedGroup 6 0x3c6403348cb84f6428241dc83b00a521360f5863890930f74249464983fe18e613d90448c6f081c29f8c2e8c6b0ffc79545cf86ea2382236c231002905060d990c0827b04f40a08139141d04f64f2813d13a902f608880bc839309ec403408583ea07242524039807202140d18f73162502f63798638810b021401c827b017a068c23685cf1ee62f522e7c40304f6305c7b983c915dd172e2869090817b068c5a4827b176e2ef44d78ae901d6013c3c18803017a01145e040bd95ba3c2c5e340858072021413e85cb007e173c4eb80bc8b9f09ec236403f9f9603ac000803e8b97068c7b98aee817b01b4567802d1585021605e80850a3b1004802446d844a3bf205ec27b182d021601c84fb080210644018783009e03dc5418b52807300e41d88ebf004a00e65908085017a11b455e851d0ca60aac2288b2116662bdc153827b182e2b6c09a8117088228bc4c788cb007111b60428b33017a13a457b827b08da2cb460b8adb022e11c46a4446d810a2ccc200900515ed021657b8085165a0bfc0568b2085ff00941d88ebe810b02f4153829d04f209f428983ad16860bfc04280b310920242042c0bd09d22bdc13d8c1715b6021458e837901da08b40a9408585520a9c14e864904f609e4088808508d90bfe14e80bd0a26191434e8b43054e0eb423a8af70c9e0aac55e80c7016e01cc43c896f12ea1cc4395897712f20bfc4b944af8f06013a17fc4a31cd100e601c8ebe817b2bdc05e82ff0a1a0a9c14e83ad0e420e9417b8af704f609e44d0899d095e270c35486630b9e0cc42e585c10da6219c43087bb0f960a0414a82e48b9f261c07c80eb165a18dc56d45cb84f22674390827b137e1d740f389c10b761ee4297c5650c5912be3758335165a03e44c342ff95ee02f413d827905fe2c74257852f165a141c07c89a1133a261c1a382b90b96270c19c899512f6173c31a884c8b9f193c322827b0e421bd42e781e692f72bdc2978b2d0a0e02f407c898705fe2c7425785cb13860ce479345cb84f2267415c827b13422cb43278645054e0a742e5884d0e421b1c3988727166e26fc4e089c50d36185c38c45cb8cc63932297c2ff163a04440fd852e895f14344d242ff95ee02f413d827901ee25ec4be899f1336269444482ff0606144428384fb00a626ac5a18b2d16661e2437384af093a139459b85cb20262cf24becaf7017a143413d827913420be44ce497b84f609e44be897b05f225fa05ec0bd165a2bdc13e8073003202b46448b20817b28fc57b82a9054e0a74324827900e600541fd80bd15b603ac712842f022211b231bc47b0c6d28fe57b850d163a0a9c14e83a51486245451f4a4384f609f4521890700e600640054a4384f20be447c8a3f9e6601ca51ac205039614fc55a833703211abe1fd86af0dda1772511c53d15e50366012840f0762036250bc025081e0ec41ed80d99dfe036239dc6930e752856012840f16ce06ec0e38fef0491284e1218ece8c3b009486345bd825e036a2aec78310060112294c5290ab9154e3c3879d029a045406d44079b5613c46d94031805a01b401881a3142500c60168a1500623cfc0d18f7319e900c62a4803103463dcc3f0861c806328542038fb503d60a3c2a98030880f068c50a802d080e3ed40f582191ee6072c2528f49162a16f421e852d1aa240f250ac02d034628523d5cf73187d00b650b8a2303d600b403681a31ee6101c20d8f2b100606bc3d54a23880e1e2a510c53d2041285e016806d142d1dee4fa90c3031516f60fa81cb1ea6403c0c485bf0b7a0a4c32a84371f7900c686a8e06805b288489c8f73002601b4016877b009e07643c2852d0efa00c2510c2f50fde1dfc7884a1783463dcc61b4a159ee63372509cf7317fd27a61fd80bc8feb1fd46f2424980d20924031481f882620723fbc4070882379438187f7103e13224d7c12f1f751e561028794934711ac1f1c3e31bc901b60e4806d0b3f07d42cf49938b6614c2036c01900da08647ad49898f0e143482548b38f06200c83e480783f222ca265c4cb103e201a0acc1592231234e7ec87f58fea46a2462c521154921962098d428b8f03e42e3484f88663722424c4a1012920fe10c8ec490732f545eb82b48edf1e0c3f3804f07720edc074876e815b02b487f40bd8de602f2378c6e10de118662838618906b14246d141f783ee078a3fcc10b051e0cea21ac43501f203ac5f247f186f23baa3f6c7ed01e203f464e47ed98fe03cc6af47e39a0231fc07b8c608fc31f8407b80fd19cd1f8666180f91abd1eae5ff80f7183d1dee06980f719b9154e2a9877a8ee30ee41db876f8a5a10bc5a847518dce146457847459e5a0a6239ec1f90bc111b6236809704fa0ad238fc475021a356a38ac0fd1c221c463658f508d8b0ffc7fc46a7840a425234bc3f7097118f62968f768c3b072c2f8c20b03b1171e0758c9c8b5314b457d457599ce03cc63045739d1e0ee22b8c53315f515be1fd8afa8aa71f9c1dc852d031d152e37983fb0a6207041fb842f15664582298c6f307f6178a21ace6517f10cf60858988845716d404c901f03cd07063798b508347068c01681c90381087e15a821f04d6075e1b086108347068c01681d70455068e19e81f301a614c40f9802d03ae0cf421a88031e1600ec314806d034510d601681d70fce10d2298c02d03e6))))) (q (q (q (ReplayFast.packedGroup 6 0x2c7c02e84fb22323a3440181eb020e305c3538d5915661eca361c6c3194d2ace29086e70edd2ac63c18155211e11ec63246c381a60ec400a840f156203ac3614ab1809e1e0c4019011223201744b98d0a955b034c4368c052302034a553c5b503fa42842ef85e10a8214ec3a286b30faa195424183f895373d7c29946c38d863192109c21b04252a1e35a871694ab04440e048498866212481d47f587f611d437389c5096e10bc3fa4a3b9c56083251cc4151c1527be28c86e70969268e1f590088d771aec14c43d787620f5a1bdc4d306f522ce20289a28f1f029426a81348abb157451c8567147515762b6856b154d0bb6176878f1a5d0bb617683fb00290bb6176855d1a350bb61768d3713de1c7c65b8d2705da34dc14b8c731166423a2aecd2705da34dc4f7871f196e11d414b801518e63ee4847855d1a8127be1768d3708ea10bc21b8439076e38bc4028d2705da34dc5a18b45002a104c2d983f9076221b468d47f581d238923c7c9ef009e0bb469b80f9196e03cc71c8c7285db349c1768d1b004a10043c78d2f0762413c401878320723a6c6394327864e178a3c7c0150f1e32dc6938401107a13cc676841903d6200c3b786f314a91e3e693878f02b231ca3c7c2ed1a3611ec1d88fb300290bb669382ed0fea304c00c8fcf017e01ac6a088d310be34ea176c4f30882101465b878f083231cc40187832006013c69780f705da305a542c01315350bb6176803a94ab00ec0f58a850dba29462da8298949f15b43d34a47832a08cc0da4a2b8af640ba167c279059e0ad2514c5771f01289e5138a4f1452131c52a4a27948e289c25f8a2a948f13042618a509447288c5568a4314f128be0129023238a01ca511c701148d267e1fd8a2e805b04dc016421583ea08520e9c50703a508061008fea93372d9c4cd45578a76155a353c07b18ed0a0e334828288fb11f47f340b18c4e1a9a00dc01b01611ed603587b4933b104c6b5442b815e2a1a055c0ab085525b601c8b0290830cec5d047b39f521eca3f1c3fb1ec5133620484cc8ee70fdc65d45338a66034a2f7c12100de365229bc1e322460782299c371183e14cc66185372272352a29bc53319860dc460f80150bde35cc1128ecf022a14dc1ee840100ba04bc63f87e3009e1e043c28df70efa467c06845378a66330c2e585330a6d17be29984030bde200c3c1804f0a6f14dc3f145ef880614cc83d8cc28a6f14cc66190051abe2d945b080e91b2e017488c88030fce0edc217812c8a6700545b28b6100de14cc6b982251de6408c6a58fb503d63eaa299c01500de14cc2f7805c8a67100c1b88c1f002a01bc2798419230221046a543bf898201720e2cef3038a3dea02ec05d158501fe7cc837080bb017403f806d1a0901fe069807f077e3ed402e81f10e26359a1dfc07f01a6100c6b2854710da200c40488010fce1dcc6fe83bf076e3f740d6896c80ff034c03f8d6703e2438203fcd470762034c11884030bce01745ad8b590a66106c6ba878b100614b40f587830b6a3d7c8508fa1031e0d8c6ae807f207231ea299c71300b9088e29b8a2280bb2acc6b38ab1133e01746ae9003207232fc63d81b100f60fcc85e8f5e80bb2ac44cf805103d62acc6b38b5b16b2088c1fd85b51ebe42842f1805d0d661bb48958744844714cc5598d6701a6267c02881eb044635a44ce8efb0075267e069878310062acc5628d668aaf155c4cf4ac5a0222b12564c6270dce2f3c5174ab3959207c45594ac981a62ad455880510f06200c210806f0a1a32fa55ac5c100292ac65588ab515872b0c562cf991ad12ad655a8ac39ace2af60d18014956b034c20183fb20763572558cab11a0a3dcc55a4ab79daa3bcc8034ab59ace2ac4559c1a31a09098e1d18262956308c400a8ab31aca306c0698ab11a8e14fc7da8fa521812ac61d88d95081e2ac2559cc1b01a6159421f8cf31a8e3654069843f1a8e103c1188015156342842da80dd07f12a6e1ff9082952f0dfc01d4a919c72048482783ff0806351c8d58d68950f134c7bc4a8583e607b469f4a8182f20242526c32303cd292e301836b0e31292615d81b8948f2ab45238a438e56290a523c72314ed290e3988ab0947f091c16a91a28c0f3db41dd45298c0e069c2944a2f8dce3f1a507c50d1ffe01da244c1dd00cd1046208848893af0ec41e8888a93ab13dc8a749c587f63dd24e0c2d90cda26f63af869c935f05cc84583ab06ba421c02082668f4f1cc483c41b985021e9c0dc4283857a0a0a4d5c6850a4a4562329c6530c8a10ea180c9d913c60c044f049a59d5226f44e084551371268639189aa933f16c4295443f80260ffc7b2841a86d301941b4806280ff062c167843f003a01fa4cec3fb0dce41824cdc40f1799263e28491de92ff19bc34e497d9fd22db24bdc3eb07d20d841ad86bc92f309ec4bbc1f503c125d6012840f0795232e322865304f209f421d80968677232c19d49738b5e0fec80a48398a5a03cc0ec433b86762b341b8c06d00290cee01c80150676100c2008bd51f5e2f2a19dc01500720cec074804f0f06200c20c8371025213cc5e54371802a00e4037833b01d2013c3c2877d0f0237f471282a9054e0a7415584c51b2a20e41b88b7a867700e4431827b04f20e5c100833a807300e4118896f9196005243bc02510ee0f2a470c4151bde) (q (ReplayFast.packedGroup 6 0x8c005403d807a06a413f820b0d9e0e2c0b78083017e0f5c0e5813116ba03c45764131814206840988266839706a40ef85a0807b077c01e824f0352078201ec1cb01d209fc0ef83c10cf6163429f83c90562191c34583c7007a1bf43b186132116445402487ec807b0b440e583c10cf60f241e38647010614fc074827f011a12d437b83a3090a00f4005448587ce0fcc25943c7856203a413f808d05a205cc1e3908b210a1d6413b83e707e612e21e4c1cb078219ec29c81a901d209fc0468279079237c4242826706ba02840d2908507ce1f5425984b90db626ba1e4c1cb079212160ef81a90d850f2604181a901d209fc0ef82d104f2099c1ae80a107921a3c05f83d28783062c0d4c0e904fe02341298257035205cc1c58187090a12d426080bf22123ec41e983c1014112160d481df04aa0e2c0ad84850a5603f40798adf0ac114ae0d481df04aa0e2c0ad848505a214ac0788aeb0ac30874050452b843a2e9a242c0e9222906a60d483e704fe0b4410fd085007b00f406341a984aa03a404681a9043e1e5c25c83f3035203a413f808d05a212d41c6c3c72109087e074808d215e03a40ef82d104f2020c2b08277043e02820d4c0e903be19dc10180830352305c07284850df906a607486970406061c33b825704a6082c04682790d9e1e5c7d884b313460fcc3588df10dee14ac0d4838c8d2f09fc16883c70eb24214309908b07da0fcc87b83610dfd168e0188bf484ff077c13f82570b43093c0f0459b87d61a5a1c7cd8f01a509fe14981df21420e3c0b783a302f2166c0ef808902b644541c580830416168437d85a30482091c3d680a117762bb4079827e8f5b06940c591dd0a85168e0ef89768b430e3c0ef808902e602343d6459b8396168c2d081870b36099a3d6c9a308fd1bfe27385208d9f1b3c63e80f718bd1b3e07880eb19810e3e168838e8d8709340f0420b8aca0b4c105468f8f2e087e07283ef0dfd082e0ef820b049a09540f0420b83be087c105825703c10f1e01e83c68b6f12e4291455d8d160d84050420b843e1574133820b030e271a10fc21f0aba093c2cd89910ad627222cdc35d0d1a069c050421f843e093c4e5456186be0e2c88a8796843f077c10f81e0878f05cc063421f8aba082c2b282d104f2061c12b895720b2120434681a9210a0f1c2af85610b6e105410f455d830a096c12e89c70417077c105824704a607822abc0411bd912262448960898302fc1ed448d87ea07a2244c56d11b512062ae8a3d15510f2616882790762009c84241a98352421213fcbbb17a209fc5ae41df86b6077c16883a5071f01b4063427f83e61b3c505427784ee2d5407b8b0c84ef03e407e8afc83bf02340b9815b0f66020c0b2816f071e077c1e4902904fe09dc5b78e3707e6008c842427f9c7209fc071902684ff38e486c4277871e0b841b7827f04ee02340b9816f02b605943d9838f03be0f240f584811c6e409c8e781a510f64212240c3f307ee42140d281e287930d6c050868f0d1213845dc80fd1309077e1c7808d02e6056c3d9829302ca05bc1ad84bd0982077c24680fd01e20f240508aeb1c6e0fbc2408489144d120634480fd03da2cbc1d189a48793123407880fd010640a4011908507e638dc6438441111d077e1ad82790d16392c5c086b90e960f2405087d503ba077c2409084898305940ad835b0d1e155c050448d891a130450c84c7143d130626184c1143512365038a05097e28221c7c0d302b605bc6ca808d02e6056c3d980bf05a20d6c059838f01422e9c5608b4709fe2a121c7c08d02e6056c3d980bf02ca05bc059838f037a0e8c0dd817900761eb4282848d0d8606a44d8899507b2061c12b859a8d87020c87a421d80460874030448d807614140dd81eb0316023436189871372069424882670fd212323d6cc191a8a142c542438f811a05cc0ad87b302ca05bc1ad8231071e1b0c3d681a503e22a6a3d9cd0d20ca1acc81347ad811a1eb47da8d448f5b13fc4df898713721d5c248848c8d87020c046908521ea223487b86a788a6223a246c98d137612344e14481800a06a407083ef0902183c7c14557810640a4228864d085238dc81343c9859a09e43458f83101a3c320d0c2d104f20ad40d09084839b1f343d641bd839a01740de8d0304ea034a0dec1bd039a017424b8ca701a62ab42008cff0aae00520e6c1bd092e329c1e48aad1cc633fa0dec497194e3f4c0de84970f6a329a0dec0d303a2341c0de81cd00ba125c65383c9163e2c748758ea51a1636544698cfe892f125c68181370792034c00a86a70a1a3a341fd841903d6200c3b7878315621b9c84784a70a4221146324497a2b6034a1e4c0d30792340c24b806b22b6329a24bc07301a60f246818ed11d7240ec0798e2f080231944028a90892b11bc24b849487930f240698073155a0054353855719fd0f261e480d28aaf103c1d88b1f163a043441e8c650d86017423887b3158600ec27c8ab31d1a106468581eb10061dbc37685571be12b0e28c86e71e124192559c025081e13e4381841f082e3f1426647b387f6267c1fc803b0b4a13e47fb46c387f6043420783b108ea3aac78383f9088a16ca353c40307fe10046858cff00ba0ec44b9801487930f2467f806b0d8508ae6b8822a879301ac65383ff0d4e0f2463246a7852e11ec00a83fb194e) (ReplayFast.packedGroup 6 0x2ae40db824307960f6a1eccf71073e13021e5c28f0a82081c29f81910b2e1aba121c1b704860f645f0840f004a0f2c24d807310ee408c293ce210d89126e37983fb040a1bbc2a589d117d90f6637983ff20a201440f583c38ede4482121c1b70de60fec1218be107fe414402881eb0c2e1dbc86f8bec84872aec55c875e836f2af45f5418183022f9407e8bdf036e07fc0db818117ca03f45ef8abb1572090c16d819f036e06045f280fd17be0b8e29f86c484871b1429686e917de14142b94203825205ea058c52d016106de10180e903022f9407e8bdf17d606dc1218721051e159489981fb22a2162c2c78a571481090e5f58bef0a0a1b1c5f581b7226607ec8a8858b0485080e1018bea84870a3c52c8a53132e05c40ba80990ff21acc83b420397d201248968bdc836f07c43d6418181d215c45f4871b17ba06040248bea83032fa438d8bdd15762ae41fd820317de14641d1899f1592189c7fd86e50dce0fbc1fb847508f237c429382e3036e183c121818084072fa438d8bdd0e421a4c101842f224a0f6c54483b70c3638bc1e18bec84072fa438d8bdd0a160fec38f8be720ba200c40487e710320f64101877087b32fa4349872107f61afc37687370d321c0c5f6861b0b5e2a2455083d909363cc238dc71b225a2faa38dcabb15721c6c0f68bdf0f6b150489987b385de42b238dc3fb1da633b454984e91eae2f9a2b8cabb157203a43d9871b17de15c45ee850b1da645842b981eb03da10bc2968a5517bd15c63d9862501d22ae455d871b17de0fec7cd8bed0ae2107a3d9cbeb08da1eb60248bdc8f332a84551873114e11c6e4cf86230e3506de28c876905c606da3afc3b1081e1b7a38dca211ff5185e30b90188dff16d437dc1ff1ee11be66f88f9c8dbf07fc2da8e0d0dbe14c237bc80303d61dba377c61b20311b8e37984c08dbf11dc1f782228db31ac410382928d8b081c8a646c38db21b8c3ea46b18dbe1bbc3ea4697844e38ea26bc4d7213115fe2bf8dea8c7b066c2f5885082370d4473c811b0c731e643e945bf832a08dc0da406180de3ca4090800500c115663a285e08a931d1c38c42f38d52099a02fc05f08d90bbe2df82ef226d017e0f681eb00be0bcc2da90a10c7214b458380d3207e0bbc06290ad03b203cc66b854180fa1522179c5b503c618e42968d75226a0ee40ec8e2f100a106c1fe84010a820bcc2ac853f1f3200947108cf1088a0f322accf990ffd0bce85090ad05e60bbc1d88cb88a832d9c57f42f38a76150485090ad15e60bbc17987968a9304441478437012d017e0f581ed00be44cc65e917d01a50e7e1fb8f0708cd017e1fd85b50c72178c29885df0dba1bb457e87d503c61d1423d8e0d0c0a331423d83fb01a640444018155094e017c71b41978a261fd2062c197018a314c2a4819703d6031462981ed18aa06bc4018f9918c6404462c419fa1420bbc7af913321720a3c29690ad033e076403e839f209915260f88c6086d30da409a4197832e3162014c0290ab20f2a0cbc19718be03146298549225a31822a4cfb518ae0ec43c5840108063174631897322fa316a0cbc197018a00520cbcad715aa3164028878310062a4c219901118b6153463140c5818a01b45ed40c5832e03140d18c60818b316406280510f06200c8088c630f0a38bc31e83fb0a92316a062c0c51ee63182062c1f3018a315231ec63d077115268be8c58832f31640368bdb0a92315462f8f7318c207cc0cb80508a93152462f41978f06200c8088c63032e1b1462b40c595ae2b545d980c522a2318c62b81ad1465124e079846f09251a3e1ed908c8947128c898467b85b21a6a309c2d90ebe25fa01bc03700e5171e331830b0501168633785c28b370cdc37c4575950e396c2f0455789ea1fda252c5a711650aa6250843a84f7127c21d41d183b607420f0c1210989076e10c897883a3155c59241c983a2076c0e481eb04f238a40e481eb0949076e0f081c903d60aa414e81db094907460e481eb094a074413d884d039109ee0f0906b0c5907860e481eb04f607822b0c025081e45fa23fc4130a2a04a478f424b881e0094846857d079907264b7827b04f207d44bc81c908fe092c42085a50ac206420f0c4a504960782042c08512dd158629688708aaf2ad419d44cb880213e4265453989b20db4057871b0c9a1142295c355013a1f020d0ccaf034232b21ddce6b077513c635e87d4898718c429f862e8983166c7b844b386ba09341d6448586ba093c1d64481869e0b921ebc3610e350f261b0874707590f1e2e3857487830dc4039438d8d1a3ec42408bba806f00dc0344023851e008a173cce301d6326a149c3e707ea178a13fc45f1131099e1a882e6843f130c1ac90fc841722dc00541df87da434a0e5c01900c106a63ae8178834b0b2452341a189e213b4655413182e6464a050cb6f00b9008e01181df0107428400a403d86ba069405040238046022409881790342020c01e41a184fe155c0448023011a260a041c0230112020c13f845f0342020c01180891bda261a0d0c041130d020e168808d004602241498083071a09fa098c2d1011a008c0448293010609fc1d1821e810722e487b88bb08aa114c45f89bd117900f613f803d02de262a01ec2d1018e01044c54023807a03a40ef82d104f2020c88a8c1701ca056c1f982771d92))) (q (q (ReplayFast.packedGroup 6 0x210645687311141204622a8912901b0fd48d183a706b607a22adc5fd0ab51fde26884488fdb15a446d47bf8d161ab43ea45c78572171a0efca3f0f7e077a3f4c3f507da1bf416a84850c29186e30d89288f67010404a46d98762010c1ea46b1925e24c4391893289cf139c47545e38bc6237a30dc567125d062616e81888b9f173c4af45e391aa1cc446e45cf92ba1cc448c4385921e24bc3988930864f25944b0872b12350a4e4b189610e62246a0cfc94d12c61cbc4b0414192ca1c9c4b1402f870a1b6401785e3064e2032017c1410bc60e140178327033e189417680731102222c3f685971fb9067e0a083f5005e0f9c78941418c360bb43fb819f052605043194293864e178c38d85cf1f6a33820a0c38503921b642f1802f07661ecc14987e90d6205045da47b38a5a0ee43f7877f1d7a2b443d9419f8fee072419383850c361b640178cf917a637740cf85ce901b36f4627913919f9186e30d87f78fee24b230dc7f70db2178c193880d1bba186c0188dde901b0ec41c286d90bc60ed4406861b0ab624ac2a38dbf087e3142406cdbd087e313a36cc1a30db11fde1d8838507a91bbe5d580508db30bb40f8802f070a0c9c40645e387621b642f18d9f0fee068c17645e387620c9c66a8b89170e00bc1fa83e707661bbc2e786b10f66178a377c3b1064e33545c48b8707ea0f9c1da83ed0dde2e0c6c690031dc2360a36cc6d905da0ec440881a31b3d204636c82ed07ea0f9c79e46d987622e241938cd5170e08c42e7881103e21b646cf4811864e08c41c2802f101b01cc4404385864e0ec41c28cd500da173c5c48b87076620444068d9e90230ec41c2806d05da17043fb83b1070a00bc1938cd500da42ec2e746ef876200bc1fa83e70bc61bbc2968da11aea360a2e7c71b05da00bc19385cf00750e161c2806d05d90e161c2802f00121fb4471888115260104217889f012a118c0bc88e88fdb2ec40f888411b790e16017832700720ffc81d806d05da0e1402f81f10e3641f428688031d261e0c3f3842f009e0ee4074852d0fda1b146e647ed805e0fcc1f383b5076612e40e087ec870b238c44083850082227a2e7c3ab0b9d1f8e497879f88b224922ebc8a308ca24ba245c3b307622264232845910f2422444740e7800e002487a402f83f600ba029c3f301cd00be193802f03d60ec40298fb519a9014e017803b03d603dc24582ed00760dd407b80530f0e1e743c48ead000e0fb411e820900d20454286879e891707ac03685d700a61e1471783b90346122a2ebc00707da091412c8064891714b4029878310061e1c70783f507ce0ec42458507015a20447c38d9e89170c9c01c85d722722b4424545d787ea0ed41f683b11712367c7c88d8c89170fd41da83ed189e3e44621402f864e07ac01d8ce101ee01543c2877d1c5e00bc1d582ed06ea1e247568ee3064e33840f580f700aa1e143be8e2f005e0bb41ba83b7085e00543c3879d07e60f9c00383ed00d204547a1891b09d2175c258891f091636aa017cbb1176a0ec46c1832707ea0fcc1f3800707da00240368031187636fc00983b70772068c0178ed5044a10bc2968dbd0166096404a85db0fc6378c33b8e46909b0fd40f347f988ba244a36cc53f0db10c9e42683b1064e360c5d8806b00de126c61d801505da1fe40fe88410a7e3e8c7c64327909a01bc1d8832700a21e0c401849b20223ed46d04327802a0bb40f5871b07ea079c19381f106760bbc1d990ad0a5a078c42683f307da126c02c84c31ee23b9c5e48b2b0ae50c9e1fa83e7064e063a426c84d10bf0ec41e9888a909b275c00380bf10bd21161d883d090832ed411883b30e3620363d986d88ff308c431883b1076a156c6c18db9236a36fa3fbcd9b225a367a3fac92521ee228a3f6cbd90de11fa656886d9189d1f6e49b893b0f5b0ecc1d8846508b22294844893484ff09fc87a4771916a240c183891e86530a8c73a40e78012038419480e68ebf1d4c33d471b807607b417640618432018237ec2d504ba39f2374c7230d4a40920d2c56d03490cbe1978757059a093c8d146e582de3d52142c1fb05091ade35986fc89cf23cc39888f0814b02941b684d5026a392c60b851e814f029c05284e68d6b1d7473b4699a20a1f3a333c4a70eaa395a30bc2d504a60e92300c34907010cae166832b074915c616e85dc89b7440c07f87910fa50e4e2b882bc800b1a64002858f09b60e4c3a583610d1607242fd86012191046e065811a8bf73f2403442bd857a443a26fc0cb09bd163e130874b09b60014349860311c1136e26d80050642185a0dcc6670371136e1b082610e96176400283310abe1c642c786b50d6e09843a5918d09b617ea34cc0050e960984301869383fe18ba2ecc16f1c01163e004809089bf027408d400584c20d843a583a70b1e1adc35a864d1ce641fc0af8005054605d430b918d0bb2104c26f83f90762113230bc6031df917ee1fc85d98bb218ba2c7c2610e960d84739907f14961c640af80050bf607a22b8c7db0f6d001635c8e4b1702292c38c8ef5000a37ba2afc2cd06560e9a2a5c58907a1069e30581a70c2115068ee855e81ab035429944c186ea03dc70d449b97660f667cc80148437086c0fb418183022f8a1e5c6e9051e081c85a42438de60f620dbc207132506060748181018a10d407b8bdf1576) (ReplayFast.packedGroup 6 0x15ec2ca892b11ae06640bc88f704e20aec0a08925089a43dc1bd809b1146232414183591bf5050615d8199005e1c94493865f0d4a108c0a087750f52115c14081b511460bdc11881308283149434188310c7618f4138827311da23dc482824f063e468a034c037123626e44874037805e00dc380872711a605044dc8930806f0dbc017803712d607341498967041a256403485650ace12cc2e74069806e25ac01781cd06de259c162820d12b20e1414983b100d2180c10784e710621ea41e885970b7e178a034c03712d600bc0e6887106de259c162820d12b20e143fb894505260ec41b3890b08ba11541e983d1115e24f4015857d0b2e02342e785e300d223fa107c2930bce180c2fe84e70b9e066c428420d805e0dbc0e68385039a00bc1b782930762152a0e6c037039a24c42c68844839b00dc0e68962823b00242d0897f023a3a1a0e6c037039a164c49841cd806e211c4d241938b264492034c56903320be40dc4037805e1ccc148803700d2064c47589c3149618fc73b81cc832701a414880370326083410789b90bfe24cc3fb8a4b0c7e1a8c35c85c31cee235c491892911462494482892b05820664330809f0d0e108c13983471bfd083e106802f076a0ec40a0893912aa1fdc3048661125a25044ad85990d0e108c3f6852502f223ec13885c70f6e1ef43bb88290d8214d2106c02f0cda170c0ab8141127222ac3fb89a280d30a4401b802f00d208340c9820f046a05044dc8932846b0fd41f683b10fee261c83a8a1b0d46091411a8e4f02ae183a122c3ed108a26e42c0911e846b179c49688d7124624a449289050bfa19842118273135624aa107c5991266286c31f8e77125908360178733041d073610681cc841f270c886820f039b07344a4815782ae0b72107c02f138608362c98926839b14b42ce4193876619bc08e88c1087501a600383ed00d1055e2ea89d0823b0ecc25089ae814b0ed41d8892b1cce235a01bc02f0e620dbc00383ed117e0a4c46980a5006e242435c8a4b00d100de052802f06de1cc435482fd02ae210401b82b9011223f201bc02f039a21c413982e106de234c21588cf06960a4c01b910109a2250c051819311d2091417287cf0f8604741bf8693092d064e1fa8a8e806f07344388167119e0d2c1b78293076a0fb41d884e7113200dc474823509021f443d8820d0326066c2b185ce839b21c40b388cf0696234c1b7829307da179c2fe86030b9e139c0cd8899006e23a411a8481039a083a01bc259006d055e17e86a904e60dbc017873110e2234c21580a5119e0d2c14982c3027e02740ab87c309b704742fe86030b9e066c273411d832600bc1da83b10ac6173c0cd84e7220212f408e863905c910ae0178293076a0ec434286870b9e250c2fe856309a20ab438e4157805e1cc405288cf05fa0d2c3e78e40814b00bc469887106de0a4c1b688bb09aa3a7c30185cf09ce0db426a802f0e62261c48488bb0c0629741d885391d3e2a644a18157014a00bc398819b05fa09cc45682c3013e289a148c02f0e620dbc00480e9062227dc149887111a6282c3c98091115a3f5c0498291028a24241a384db119e0db426a8e9f0855136e1d980cb09b6121c21d479381d200bc4fb887111a6282c188873107621e3c467813b12760d2c04690d711fa287c4a182b9221e242405187b71c961e4c25e811c927704ec18880e90012025c49d8291092224241a38a3d8196136a4fbc0e9001227dc2d08179012d27de0748009150110ae2e789f70d0a03a4017887111a6282c1b7829306221cc41da83b3090e10e4722890904e60d1c50f808d115a0b0c0a284db0196233c45d842b0c06250c273809f0336289e3e187cf1c85287e18880e9001223f404882b9221e1edc3e582f3119e1e3e1b6815d0f1d27de342802f11a621c41b782930e620ecc21d89f70cfa407452588fd1286139c13882b9221e0d240cd87b70f82028c4678a1b86da447250cc457124926f64de891a9387258c399894c9027270c4094291876a0ecc5c082911c89282e1f9800901ca261c07048d391a61cc4395896a82e305c44444a098d161ab40e487d4940f19d4502c3b3087527461da866d1393161c2a141898312063a4e3c94d0e6a25824e1c9c312a61cac4a749c38e6a1cb44b449bd92ca1cb44a649bb925226e61d8859307a11fde1d983b10fed019600383ed00c601943019074935f19bc21d49a5831a166449848c1805e0fcc1f38009118212e439888bf0b422a024d1c4571281265e4b089650e46258a4cac02f0012024404b81730b42067a4c9c3f51165075e1fa83ed06ba075a4c8c6030c5d156e12b855a931b0fd40f1498b81220b5c73e498789aa392a4c2c25707ea156e12781e289670ed41d8855a891312244aa4325805e0fd40f181e70966180c19282d912f1260e1268f5292f325e44c189530e4625424c1c7290e5e25aa4bcc96712d21c944a7496f863e079a26fc8cd117a241c26f88a892af0ec41e949198b26222a2ffc3b5076217fc55548eb91d625ac396895091d71ccc393895290e321c44b3873512a12386004809491ab115449f427b8cea09ea469c9690e4e259a45dc02f10e21cc4393907512d122e6017891f123a1c8c397892120ea245245bc3a711670c9419981e6913f011c1e942dd85ba40ca43bc455122121c63988733129d)) (q (ReplayFast.packedGroup 6 0x173c1aa819b053620bc8158455122e19e4488409d806e008c490802f123a1cbc48a84d11226135404e808b10ed027601b88c7123a026c47a82bf0cc60a0445a409b804600dc490802f076a0ecc0bc891d0e5e245407088b501ce391407f891301361354463809d027222840468876813700dc1d983b5004624840738e45120609cc04f8179123a1964017872f122a03843b8868b04f21f543518a0b0d020a4c08d88c711720db43c785e70c0617f409a88a109ce173c04d82cb069e066c3e4851f042221a42438231156a1b5a08dc3b3076a008c01b892101ce391404f8179123a00bc397891501c222d41f983e7022a027409c88a1011a12e428f40ff87660ed401180371242039c7228179123a00bc397891501c222d41d884d10a7237a4463809d02722282073c037013e05e448e802f0e5e245407083f307ce19f42db40e1806e008c490808f122224743fb8810813f00dc04f80e101ce245448d80ff05be243c2c98e8281ff246c45080ff08c2244207fc193121d039e0708037013e047401189210fee244c0b8891108ae2282070c09f01c205b408e800902e6024a070c09f00460fcc1d983ed0762038415782a706c20d7c1ad82350712254c48688d109c619c42288901128e0c0c1df40e181c2027c16c83a701ce03fc04f832101c2008c1fa81e903fe1a844c8893281ff027c07083f503ce03940c440e781c2027c16c83a707ea039c0f3832307ea25bc4ca40e781c2027c16c83a70662157c4ca40e1804626144b2838b013e0b6407085e50a9103861fa8f1d048207a4011898512ca0e5c04f83f3000e0fb400483b11702392c1b3812306ca3c74070825504a60594023892d0b020f5204fc02f028203fc0ad809f0e5e008c08d80e682b709840ba819e81ff0504017809f0e5e00dc003891501fe22e40b08ed481ff00dc04f802f0e5e24540ad88a101fe008c01b89211c9613443fc415b805e027c3978037122a008c4908141026e0fd40ae8167141602745c0821b06cd0506017809f0e5e008c01b8141124224540ad8e4b09a2244c22e81711141056e017809f0e5e00dc0a0891502b60584444415b806e0504017809f0e5e245407fc137013a05ac444409d806e231c48186a9116a1dc413380cb0f9e1f4c3dd879101fe1244488809d1142023447a82bf221d02761a88273004600dc490802f0526027426d9072828300bc04f872f026e008c1f9800700120504074811b12f2067c87a8361000a057c2ec88e5119a03844548317014e241c13986a906a20bcc26f87cf097a41cc8c68e9f0c06252c0cd88ee823700bc397814101d204dc1f9800902c605d40b980e1112e21f444e88790236029c443411b813a0d8444b82730d520c1c1a8826702361f3c25e9073231a3a7c30188950336220a0a0c14102da05d443d4141800e002445e816921e9029e0538b8081cb0d6c166831f074d027e011803707ea24744b48361013e0b34072855f12de0e9a072c037123a00bc10780e5033d027e01b891d013e056c1078037132a247204fc8fd006e247404f83150489027e01b891d11fa039404f8141057a22b2122c8bf02b705a444c4141805e067c4a78037123a008c4b48361026e0b5c0ad8165074e233c45f848f014e24241a88a3c814f0fd4053409f805e00dc48e802312d203940cf836107ea1edc3e5809f115a0b5c0ad8165074e233c45f82f31212029e35c83211496078a04fc0b3006e2474004889902d20242011c037005e1c040a08979132e008c391891d014e027c072c1751131027e0178723041e027c1ad800907560eb41918ee4813f00bc39188fd0d4a1a0c1fa83f3001224241a9820f0756213419888bf01ca027c46e82d5090a07a204fc3290606198c15d824511e2065404f83ad06be233c140c69904cd027e138829f05ae22b488787b70a56027c3e0424585760c0c138835d0bfe12144ae82d7033222b488787b70f961f04133809f813e233c4a184d30269029e0a08037005e008c391891d0e02265c4bc83f5059a029c242820d03d1083e1308898841b0b341ad831f0751029e166802f0e460fd409b816302e605b446788ad117e0274053890906b60c7c2ad83a6814f1a941d983b1060e046c25e84c70892250a011c02f02821c044bc8037123e259c106820f127a008c23188ae80470fcc1f681730046029c290420f828200dc48f802f0e02265c10782611135083e380802f0282265c0e48037123e083433e823512f20b3410783ac846b0fd41f982b106b613c2107c175113508360a0802f0e02265c106820f0b2e1ac2107c02f02821c04107420d828200bc380820d041f2114358420d91be05044b388ff0cba0afc01b891f005e1c044cb83b10aca08344ac86b10afa257c1e98525005640d43d187a51056208431e885d0a6a23cc2f385c1049e18ba106c141005e1c044cb85890d61073615682a104c2055e0ba83ac828300bc034814102ae047449c8179041a23fc3348e2d138215940e68930841b00bc0a08157023a24e433080691c5a27042b2892d039b16642c0802f12c61a0c35288fb12aa236c4ad8271057614940e690f71282108c3bb87b7104a0a043648534839b10bc470415792c61c944a6414180d21a844988157137601a4350802f0e4a05040dac927023a248a0a0c02f0e4a01a416c868307660ec44938e2d0aca) (ReplayFast.packedGroup 6 0xc441c087df0fba215c41386950dd21b4c2b289230b8238d20dac04703921d5433985d3005e1efc499872b121e09840ba83c0833f02344978929033e06d40c48930836b0b24003800900361c843b087492226243c499885b149e0d3472888f70702023c188820a833f0234497815d924604d622a84630fe9023627483b307621d6c0da801b1262331c70288a30546113450c4047912e04d4023808d1115011e0cf8046811b225c1d883d1000e0f4c87290f70119050613c86770ca9027e0b28a0702b9012e35b81e6808f225c025802f008e1d3c0a0408d9132223422a888e8097012c04f8889011a2242107c9c71235027e023866b013e22420efc0ff0fb643dc22f88d483af19d433580fe8273196c2b38694813f012c44480470e5a225c504889c811b1cd444c404b8272011c025888d0cea027c0038009140a127c87a808d03ae0a7c406408d8012001c046804683af04e4023804b111a19d404f802f074e0a7416c87bf11321ca444e41399326011a098c2a505620e9204fc047013e1d5c44b409f8462011c0e881310cea1efc44e809f027222420d2c66b0f7d067e0238189876609ea09cc047076609ec098c04b1119013633a87be8097001c004804b009a43d444b80470d5a1a2c1da83b303921954335848a809b011c0258833111e225c09a84551131012e44e8897008e0ed402586730ba6150c2c4888a8097013404f8891026a226402583b11126222c2b68139110604c431e820f112904c609c8883026a22640258893008e20c43d481a508c6220443c8257066604c209cc04d026a2264127835d02e6118c43c41359372222a04fc02f008e1ca444c88971232027a026c047000e00243ac875304fd012e43f804b009a225a046c7590ea604d2026c04704ba1d5c44585970c61012e43f804707ea0ed41d8804b1cce1d5c45981de809721fc1fa83ed009a0624025860a809b075c02682d5008e0fd43a088b6809b0fd41da83ed07620974123860f1cc2012e2c2888a808f226c0268139000e217c023804b0056225c87b8211011a1d6c3ae819f0b260b4c1d78657043e1a9c46c894911f224540cc85690435087e09c800710be011c0258897011a164c877888c84370c2c524408d811a2262108c8970272001c42f804b112a0ec4107c57d07a1069e1d8862307a10236046813910be002400390f5008e43dc22c888e811b04e4003885f008e43dc026804b112e0ec43b0854b07a215940d38889009a226c1648139000e217c0238897111e224c0468a4f10f60224442408d86221c8432c869510aa209c3a4889d0dd2117444688790f720234442420d9a42343c2a38d2483c70ecc71841cd9d0a008a0d5c3f507ce176c0c385e0834f04e443f417382e638020cfc66d000e012c023858d075d06261fa800707da00241d881a70a82182a0b8c8e7062623ea070c0e1128104e609c889681ff1f6c07f846308c2253a07fc8a901fe22b20aec171114e0574452417182e2057422d893682e324fc230893482db1d743a5816782ca057e0b3815f127e11944a14167915222b422c88a682cb0fcc1d983ed0762112422680af09c5058e1d983b1015e11420b0c6630cb223f20afc45d08b6253a0aec45708a622a209cc13913ad056e2f583568283001c00481348273165c4454135891643d201bc0370036247a011c01b004625aa091ce51070104761a382fd0701046e1b0823481ff117c3d640e78d120e32065c7610399029e392821e81470ce4333409f8cd61d7a04dc42909ad00a6206802880371afc00d406988ee450a032c3eb0ee5014e2e08abc809b226c00dc069005e026c00d819f009a0984029404d809a00bc04d801b033e25e4034809f07ea0eac032832506ce079a032c02f0136006c029c0070012226439790f4809b01a4017809b003625e41b0819f013e002412b90ed0abe262a00dc0a300d2027c02982d7090a01341d89071000e0f442be81ab07a6010429083b321120724011889d0d160d8426a801b0569014e0518069013e008c004806501ce0eac029820d089d014e011809f00d2029c03288b10146039c42683ab022a43b419080531186032c4864065814e045402680a300d2027c07f83ab00ca43b42c7832100a621e444380cb10f5019604f8069014601944c640ff8dfa001c1d8811c814f01340518069013e001c1d880a701fe1bf408d811d84c2227a08dca0b07560194191848c81ff029c04f802311a204bc29040a78146026c034809f0046029c4b488b111a20d7c0738329026a134c22e894681cf098444e40a7814601a404f80a700ca1232065c13901960312051c04d07620f4c05188ab009a010444b40a38146008c4b287f72189038622e88aa8147026c4b0409d87ea09540f1404d925a026c034809f005e013437e86b080cb0fd452586b903ce163c032404d804624cc051800700d2027c04e82d7009a01cc44540a3930a01a204dc069013e008c16c809b137224cc04ece7d04c2222a04dc06905b2027c011809b07520d844b2409b80d20b6404f802307ea1a7431f896506c20f2410d854880d301a40178037013e247439789150a4200dc017891d0e5e245404d88f5057e09c4011892109a2135448988c70146240c3548303013a117445040a3814600dc48e8681005e0a4c0118921076a0ecc35c8e4506ce292c2f385fd09ce)))) (q (q (q (ReplayFast.packedGroup 6 0x6c046876306c21a2c02383f307ce0ecc1d8843b096e04440b4808b02921f54387844902bd0236021804d005e011c1fa83f307ce0ecc33782d9027210ec25b811102d2260c1d24023805e02544b38963005e0134337813905b21a2402381c904c21d743ea8023075a073435c800502d202341a04095805e010c4a883b3076202744a2908901290276021802f08b2254204ac465115d023e1f983e7011e12dc0f14043809a00bc1d983b10c26001c0ae809d03c6010c4b388af08ba25143fb84490a26008a021c04d0c26001c01783b1008e0f441e9802b008602544b0804d000e0ecc1d8809d03c6006c2898449005e011c1e883d30056010c04a815d01c1027601780070762011c1e883d30056010c04a88fb005e013430980070762011c1e883d30056010c04a809d0146027c12a81708147258400d872107620f442b287b8813f00bc0268613000e0ec402383d107a600ac0218095013a006c39081610aca05d418a809f057e420204fc047005e0fd41f388bf0436176c1e0409d8762011c1e883d30056010c4b180958aca011c0ba82610ec2032c2be858906520eac00d802312be25642ae82f711be066407288fe809b00bc0268361012a027404f874d02e61fdc00d894512ce1174457409f812a03fc04e804d06c2011c1fa800902de1b9404f80a312de025a051c04702de02741fa804d06c21b94526809f80120cac1988096812b0134017804707ea260c3a3801b127a0b641b08047014e1764457846112a101361d8800707a20134023809502ea02741e04095809a011c0178023000e05743b0817507ea0f9c00485db0bc214f412a813906560252026c007008e055c02680fe81270a8c74a404d805e002404a80230eba1a2402383f507e6002413c86710faa1af418f809302d20b6402380091de2025433881ab02c6046c1d2825b04aa062a025c3b30762077c3ed80ff129e114c844894280831634003402f808e00241d88007009a012c0528041005e204c4de859303260f5442387b28083012c0268007008e255c02080a30dce027a051c007009a012c09880a5026a011c4ab80430cd6058c834819f0db6028a0b1c3b50b1a150a098c007034e04c4073414184b20f02098c0070096011c020874f02c502960528335008e05a40b28231075604c40b3814102921b0a0b3c46d02cb029419a804702d2074404e83ab02621b0c00a4149853a074411883a4814b001c004814902ba05943448091014a1b6c0bc41658096001c0ae8163809a059a0a4c007008e0ec40a4804b009a027a073c3b107aa18a400a40a38082027a025c007001205740c48093008e058c1d0804b094e05ac0518755030609e41d881870912039c3618f490781039e0738fb116222e740568b788147058c00383a1009606240ae804d008e0024017809302d6028c0b2832681130224023404b8012012c003815d0312024a044c5970db1012e044875502c619dc253833701d20fd402583f507ce417c2ef416382c6129c003815d0012281c04a419f8d1219ac3ea4165866641fa044c089008d058e0038009028f0574048404d800e0ec40a3804d05560a74255815d21e6194c24f815e82bb011c0abc3b10291051e00380470762051c0a4c04107a5051e004868b0d5a029404a414185620a9c3614139854e046a09ac20f0ed600ba072c2bb0371029e0238157006d02961da83b30281023602380050e9609841fa80e503cd02260b59106800f023449380a5125a04d409c890f028e24cc396834d000e00bc3a78931014e0c3c185887511c623dc72881830112235c1608386828f07240a44135925a0724052808d026a051c0a4c743034a00da0a3c08d0272249a09ac90f124e24cc09a8139925e175c49383b108be248c86b879e826b1cb4017874f1262001c187830b05fa238c47b89050306235c11b81dd11d9001e396802f0e9e24c405388751ca221bc41386a5000e00246f98923026a0e0c0a381490416022c451413585820b0c46b88a30b2a43ba053d0e9014e12f425f88c902c62492044c0070012051c0a4820b0112228a052c08d008e029404e813506c21d042ec892d0392075c3df4135814a02344938933125a1d5c0178729221224ba04ec047049a0272052c931003602943a5892c813b027402340a59262006c046892702ca1f8c3ae892c811b24b404688d7014a0844497815d0e421d843aa8749121e24c449986a50272162c09a815b036a23b20aec08d11ae084449781c9005e006c498819f121e1cac49987bf0cea0572108c75b221904d600d87210cb20ed41d9886f104e04d44918679087638d424385c10da106d602383b3076206d48744139858a006c3908691008e0ecc1d889290c3604e4429882b10d618f487488ed036b12f42248059124a131c464419f8eaa0ed41d88e67008e097c0ba83ab0a461fa4379862e811b011c046892f033e08c40da821112621d54017821f121e05d41d585230de6005210fc72b046e24cc39f88ec84230234497892907660ec400d87210ec21d24889890f1266214c11b882b10d623b487485ff097a24ac2249191215106d60da893100361d844878237047223b447185ff1256061c2b587a711ed067e046892f0592001c004819f036a24c400d87610e92243c49982110416057410dc3b30cf20aa2108c34d0d4a006c3908659076a) (ReplayFast.packedGroup 6 0x29c37386bf01ca0ffc1de886d0f1618d4117880903d61c6c40c819f008202fe21780e9017e08aa0cfc0590a221cea056c33b077a02b40208fcf06e2067c59f80a4833f0ffc3c5913503da14b4052913316d102b600a833b1f3202b45e280a483330fec6bb41938872119a0c6c4772159062e1fd847b027d062636281bc830b104c23a8101021a0e7c38f418381e201720bdc51b137d01361fd804c8197032c20c4175840a411a0b9d0cf1f3505c6311875082df14c40de416d81fa1c420b3c5b51ee202320b2c7af2372355a0b1c20721b905860fe81cf106d057e0368c4082471054091415d88f6046a0adc52d02af16d40a4c1ff0a61016602c82ed06f206f2077c47508260402051c031189901661ba8a96808703ec0778bde8083010402c804317ea0dc402c8ca900be45f46658149014633b4666414980be1ffc3c54007800e1b7a0a3c0070df1050e00384a28283001c842413f800e28e209ec007103d04ee00391548273001c1114135800e2bca098c0071039048e0038f20823b001c75f411b800e3832080c00707f1002e003800a81ff03cc06240e785d208a40f240e58de6029a070c1d319d5032e7449038814f0f0c0f58fb480b3010c02c80419766010c0204059802a029c01c805915f20292053c3ff00962fc2052c007003207f47af837322a9028e0038972813f0c745a7409d80f245e204cd17d19590256310841081271aec0f3408f8c463e22038c225082a019c76a8a7b0b7607a4010861f03860f3c038826b0d7204bc55b83d6811b16d42ac408b8d1a15e2044c3ff208208bc436843f12fa43042928665100a06643be900b058e308a021d1830085016602f8fb480a703f478b404d8b524102025c05f0f15010e0218aff005600e4654807300461e0c401901119a6012c667801522fa1534665404b80be01443c188030366387420d8fa704120ff47c940478062010e7b9805319a1010603685a3180100de0038e9a805f040488a402380be014200ec13d028604fc09d89d880371c9c39589ce800b27f4002801d000a276401186db1402006c18383170082278a00dc64d0c8e192c3278065006e008c23c86db096e0fec02189ff1402196425a8721000a121c35186d510ce00bc3dd86bd008214cc0de85c521f227e400d89e0808727fc36d8a010cb21c8423c84870d460bdc36a802f1d99008e01b89ff000a11e424386a300460bdc3708a01096e19641fd862f0c66179c301856514061c8c36a89ed10ce0a5442b8694804700dc4ff80050c9a191c325864f00ca276423c8023140212dc1fd862f0c06280c35e872300760c5c020c1dd13b9008e003803713fe001432686470c96193c31f86ad0d661b7450189e30c5e008c302803b0df21cac25489e5065e026201bc00700821b8436d86b313c6008c01d86dd006e1ab4501835304e639744ed80050c9628ac4fd864d0c8e193c4ec86a30c7e034c31786330bce18142c386f913f212a442e89f1105a20bc33287cd10e626ac133870b084a108c2654041800a11e401b84b5096e0fec4b883c1008201640bd404185b21d744bf4037800a00761288970800b1934323864b0c9e01944ec8479090e277c4fe801d0086280425a84b707ca0fec02089f90cbe011c002803704621a8c32587210e861d7431086d51406279c4f2886913da39442f5860113f60b042bf89da808f0c5418889e103522792002c65f13be18fc00289db0d6a165473b89e50c5a1c843a183490bce27b450140058cbe277c351863f000a011c39087430eba1b544f289e710d20b04091404793be1a8c31786330bce15ec4fd861510ba1ae441689e30f9a1202002c9df046e08cc4f289dd12e20b643ae80050d3618bc2bd8614808700744fe86db006e010c2c989ea8087211c04c40418c9618fc4e44037832627aa00ec64d0c8e192c32780651eba27fc4fe89df0c9a191c325864f00ca276423c8487140212d425b83fb003a00dc398872313ca280c35c81e5000a25c200ec0071402193c3238315062227844f282cd12f6021c005801d004e0f4c4f540378cb21a8c32586d510ce218442b886b006e280c1ab815b0bce27ec2bf89db2222444c2b28e3513f100de43087cb0d461ae424089e2805f1ae44f188691ca2219c42b86590e961c344f282c5023a1a54118852e80470b8432686470c96193c03289d905ee0bec18383050602279450089dd059a1b6c011825713f9008e8d181e88037001c0c289db0466277c4b880872179002600480eb1cf5002674b80c4800f00bc1f383f5008200242ed800706e2255a004c0230012164c00340098762001c1e8804300960024017801b006e011c0038623011201040b5814103150026021802f003600dc02380070c46002440d80e68087001c04480410086078c0c64043808e00bc00d80370c52188c02187670a320f02021c047005e006c01b86230c520fcc1f38749096e04341e04041804601042c480068083008c0218041005e006c01b80070eda25840ae87f701c1010e011802f003600dc020876480470ec41e8800680370134011801b000e010c0ae816c809b00bc0218007009a0024047814707ea00bc026808b0cf2010c0478023003602343b18361008e02548498095008e05a41fa8a4d008e0ec437280930956057a04ac04702d20cc430b818c811700bc02680430046)) (q (ReplayFast.packedGroup 6 0x331205fcf99017d01ae1d5805914e1015e02b84f900d5039620780250e06100427c80e480d710040358e8c81cb20040e684cd0ffa08242a28ecf099e0f3205fc5751189027e102841d2122200c07487e716121a7c371406b83d6027a02bc4f900aa1c847cc851f00ae1c0c55282430e3a3e0c38b8e5b22020abc156834506da29ac326864b1546297c518827305fa3b3c02084510ac60df408c8117152a2a7488186870336418a02bc0551f32015c696851d1969015e20084f91f32015c05f909080af13e47cc80570a3a057c01f8795193d015e102840119d2106489788030a5a1e0c806903701c9015602a883d00aa05b437f805580d6015c0738da32162017407e8f731a3e07b402a87890fae062c170819e80af01ac0738c911b46015c02e86cb0e423dcc68f81ed1d52371a02bcda301e60cf45cc8b9500ad039e0358f9902d6017407381ed21c20492073c05d01ce05d47b98d2882eb100c0dc416b8e42081c7548421024f06bc4014125833a3712073cf731a6901ae073883d00d5039e03583fb01ce0232014ce5b0052061c2ed40e78dfe01ae0ba812700d61c0c7cc80e7024a05ac7c1819e82d7034c0f681fd14b5049607380d306ee1c0c7cc812502d33e0c8504125824a289453c81691399039e85887030e423e640b585b503fe039c38e8b8d172206c20b5c7030e423e6427785b50c9207fc073871d154a05ac51280f315ca06c602b89cc82d705ac4e64127824e20f409386ff02db0fec046412780d63dcc68e81f702ea1c0c3908f99024e034c0e186cb01fa05b440a881921421ce439b83670612290c5128a670d66166a093cf7303ee05d438187211f3216d40ff80e70e3a0902035c7211f3206c438e918d1cb6440403581271d9e40c41e98a8915161cc453741b182ea13e43818aa503ca072c0d841e589f2009420790ab041210840e6c40f004a13e420487031012200426688430ffa151453f83cd07c207320d8c3d3151901ae03581b0839701ac4e641b18e3a440409381ca82f70c5c186873882eb05d40d8817b01a63e640f6823707f620f4046417b83623e6437f823903621c840bd8f99175a2ea402bcf5f05de015c89941b182ea3e640f2840109f2170419d8089083a4244401878300a207b45b48d4d081e2a9c1f483fb03622d5a0f2c4f90802459c20e41759f3205d47b98d2482eb05d40f28f731f320fec0e88b3f01123464100c40f154d07967cc8f731a5a06f4365821a82eb1bfc0e88f9902ea09d469641758e423e640378205072e05d413691010402159424c88030fce1c841dc852d03ca1772100c06f040207544cd8dc9047e3662122c71d220229b2121caa5231a29c210bc6cb042d06e628281b8846f08dc6d442418a362a920f1c1e304821cd43968aae8483078c53c872914e908e66d484ef1b6108de38a8db0846b16d40fe85e0846709347af422b96ce425a0e2c4150389062e0f6818a835316d40d4408d83fa02320b3c3fb02cd029604280a480e3433c03840bd817a08aa05fc0bf1681064670f819081270fdc049422b8222090a111c1ed098104b65b3812c843f0c0c1c940078c92001a10ac4ff1091015e10a80570015086e23584ed042f03f4216421580fa42b2108cc7501e63512107c0411991082e68784f91a2500a61bb802883a70ac4323878d2141038607081d3041620d466c41e79542079c5514191908e389c0c841e59c920792070c0e1080e3382105c4fd09de335a0e9c51103a613e467141f783ee13bc2828d1e83ef34a427c8d1c8343068427d8d5483df2a94551872714e1079e3918aa483cb269c4e5872b139900a65348a63060629da013c029004d006e4d6801b134226a2092c12501a5063e0fe818e83c72a94550872b14e1009e8a080270f35038630c80e083bf142c17641dd8a0e45d20ebce390301073e26c83cc839b10f4264406386d2018a0e4cff5009d070e1768d1d0e2a347a0dcc0fd212106d6147810b017627ca0d5c4fd1e7506a60fe87450bb9069e0f581ed1ee2034a0d2c0f30929067e090802e831703f485f414386fe14240a740e5a072400c06240ad81a601648cd8caa814f44646224089a3060222051c3970432085c2cf821503ee071c1f88f7a811302b4044801503462ecc0518c4d014e07bc62440a780de02b41de85650a8e0f547da89b5136607ac31591db13ea098a044cf730112039405683bd1f32029c0de863501ee03c4020883d0301029e7da8143014e1b9c00180e5015a0ffc0f6871b157e308420f8f5f027a08bc89a880904120174332884309f229fc38185ab07c2110c20b4143814e1b9c1ff85650f1618c40a14089831608c40d18089047e062c0d180ad0f55062e8c1818b015a0ffc81d8c0b034a30620c5c015040e455c0df40ad80da2ad40564141803200da056c06d002a01b43898141015a179c80888030fce07f42da8f591f41050631a833b07fe1e2c117913503d610bc29680190d8a16d4052818f0282191c13b8eb50531050e89a81eb0a5a2d3a09fcfe3202102b603680ac817f03e407b8d60815b005438980ad002a0cec1de83fb01ca029c373819f017e2cd469c81bd05da43ac20a813f0b5e01041d58143093a016407b90d0817f029c07283ff077a069c0c580411f6a18d411781eb017d069e6b781a583da3ed20c5c13701ca062c3678634833f) (ReplayFast.packedGroup 6 0x1f9c71c8c6b01e202ee0df81bc815740ec1ec814280af02ac01e80bb00ad04ee7af818f051204ea02bc3cb00ad044e20184011a69015e0de8f9903a2015c5978b3b1a5213cc82e8e93100610bc3c1804f1ebe08a411380e902c902ee0898089007a07440a28d11145e0e6c28b812909c202ea0a2c0ab1f3200f481d8143880638e476880f318e102ee08580ba822700f40de8057007a02ac71c8f991a5a100c0de8c6b01e23caa055c03d0029015e07e8214807b3dcc01e4055880610046ec403d80ae074401e80ab011201540d18d91007e446464588030f06013c07b811280ab00f402a40ab80aa0104037883d021a068c05583d5011226046c88c8b01e2417429988030fce0bd2055c1a300aa01040b980891b2220f464584711b3a1404086806f07a62604676905d09e603c40f58803136214cc10c87c70a3226642f4833f136d00f602b81d1007a02ac0d1808916fa104c14b8143191606b40dd81c7211e3fbc3c282490efa16b20a1c089052e322c07585f08157074450a8057052e025a032c4d309b2111403286f10c2209641a1403d80ae074414b803d0082285404bc21903ea454429b80da807b11d40378eab02521fec28a899d021a04e44328ffd015605f4255803d012d04e6037914681930fec06440e79b8a3e646e140ad882a089401280ad1d9d015e5d981a31ee6015c8a480e722b633ea073c0891c06367202bcf730112372c6c48403028a04e40a180570832200c3c180e7009d04e667385bd027105160448e031b11001e0fe90a10236001c04982f11f5104962b083db024a4232051c06f0146218a0a1cce7193a00fc6e140fb816e03ea09cc3c70b95048e23d812281bb103c06d880701ba046a092c3fb081e11d408085b10a523b3c0c9810482272a0c2994109881e009409c8445232e4232064c6e70c4e0322082c475088a134c09a86ed096103ee4c4804e81eb100c84840e795061f8202ac0250432036c701805512ed015e02b8dc281bf039478540c181f603d406240bb8406030405d8836819b022461640cb83462faa064c5b50e7902fe00e803a80a707cc02940ad8c3e15440e7860c814307b4737409f83da4382048c6331f3218c2046c1ed107501ee0ec806b8a5a06a2034c28f003207ec142800b216645ea02dc40507c50166206917080af13b427d8ce6809b397c026809680a703f4708805280ab02a4005404d9c460242014c439086e051a011c78909ca458c2e4401d8052007402a87211f3201346d88cd91a3e0dfc02b83fb0b6a1bfc0d3805d0756014407b89a7148a1e243c08a1100463ab43eb823d0bd217b43e284690236016c516810719b2347c1bf872100ba03dc64880cd06361484392806a80af0074026805519b200a468f837f1f3236c439080e10a3e368c035824314e203e48018705143a1e1c19a832d06461e745518a6514d6087c0a9404d803a013402b806900b2027a034c05707f6023402cc6ff00af015401487210a3e01342888057216201aa02bc055009a007402b404d80aa00a400e8f9919e232bc02f90e080530074014805519b201a402e80f7009e1e1c3ce8f991b621fc408a803101b635ea014c029003a01543908059009a01ec04fc05d06f21444785880b0f420322026c029003a01547cc8cf10806013202cc029003a01547cc805900d2017407b905280d31bfc014405999e20314201850b013e060c848402980b20154390851f01c20074014805d06f229c411989be80533e6402a872101c2147c0148059040a02b40828a1d0e021c8428f80e1137e01a4126826880d31c8453881ef03c6051473f89fc80b3015400e8f9919e233648a48ce280530154390851f01c2007401480a102262872014cf9900aa007401487210a3e038402b8da313a603e402c87211f3246341028a1d066a17740f3866d146a19ea02ccf99040a02b407c8a710e4e10b202bd05301f20b9a014c72101c233c466c8ce3018a100c06540238e4229e47c18a8700510076011805500ae00747b980690dfe1c8402c870309fa3e64290824280d33e6469280bf192e0dfc5d68ba909fa1c8403481eb00a21e1c3ce807b01a603268cc8f4280d30dfc390806901a60eac0f68a4480d30fec379819902123dc42ee80690cf216ca05fc0c91ca6423a059ca131b2901ee29089e8803b015c27e80550e42147c00e8f7300d50076011805700aa1c8428f80bf1f32007438184fd048a2a9200ec4fd1f3236a4692846b01f2205c80186bf0f0e1e740648143131e325c08a80b3020a01ec26e801d01be0c845e740bf80aa1c8428f805709fa008c7cc8205015a1c0c6d4846b0e0613f407c8a1d200610b43c387270f3a04140a78117192d02b63908243154a0dbc72d91010f3215c41324057804601543908f9919be1c0c02b80bf0dfe0eac056816914f102fe02a80230e423e6466f870300ae13d40fc83fb017d015e390851f01c23e6466f870304862a9438e8f831cb644045358aa305fa29b4069403996ce2e12011c05709f2015407383fb004644644048819024a4464401878300723e6404483fb00a21bfc0f68d4d16d20802092d1730d7e08d208cc39f0201008e20084f91d16008a073c057046213e402a87211f32147c0739119137e200c03987830112400c00b80a481cf13e402080e701ca1082073c4f919d2017c38a8a53040e))) (q (q (ReplayFast.packedGroup 6 0x10a01fc0071f3200fc411878a807f04f401dc007001202247cc803b1b1600fc0f68d4d21e244cc41c8c8c807f0024003803b01123e640ce8d8a807b07f48508f5f1f5a063c34b8363059d00ee0448403202243848208803100a07b429687830efa013c36281eb04223a8c01b4007801201140f6803d081e2d9c01d85c106763e64003805f1d42012456c803f0a5a055c08d847b1901001e004804503da07ac2078b67007608c42e0833b1f3204f4024840108360264401876f0de602fc0038630809301740ab811b05de0632022c009007a00ec118804500e601443c188031c2a14b482e81571b2a04547cc8ea100ba33c407b80fa808b0024028878310061e143be8a93085e3854296803d00763e6409e878b08421004285846100aa2ebc0b88dd2807b00ec00482312022438440181eb03da1dbc37986e70e360394750805c80770124022803b007a07ac2e0917d01ce049c82e403d8b82014401e8a928093100c820852d0d8a00ea022c009046228bc01d8f9905c6149c2b040438862010c2d587c70bea17cc35585251efd010e34186850bed00ee01d8009046201140398d95022a00947cc83df0f2e013c71287850f0e1e0c717879d100640440048049008610cc88b8ce8808b011401dc009142e18747cc85c100762d5c0278e25007b1e0c401905d0866039a01dd01121c200f40f686230076039402e4045801208c451782091f3201142b08529205a192c71c805716ae013c71287851c5e010c0f68e1d109d015e8d990e0808b00241188a2f00ae38e41048b671f320114125844700ca2d5c02787851c5e010c046837722fa373a032c5c10676100c820852d02c1015e3118e390089012675c8c9e808b3e6401e8b5700f5010e75c8d60807b100c0359040804f010c020800d0012009c01e8045011e0bdc0d180a710061e0c027908f01aa0602022c6f3040a01147cc876f100644648088c46808b1bcc1028bfb08021dbc25d403d801200340208043004e00f4047915b015d00f67cc8045007a30f462080df009100f680280f9080600f2024cc3d188602c456c404597f24524600402780860104006800903a20124750804508162d9c01290cd1e7208946f780ad07b642348538027072204441438064808b068c5ff804510061e0c027908f052e0602024c009008600340208f73015e42dc21a82148087010c020800d0012015c0248f99040a1bcc598841b0ede200a024c089009230aa02bc057161e018e044903b184d015e0448c27086613fc10a849303ad010e701800c8083025404480570012010c60a804101760332021c043001a018c06e81a30a65018e004800d00ae010c03180b301ba03dc02787831006029e0d180a6817703dc09f40b3834603745ff406380c616f4006409597660032031c49b0086015c006800900c6022404a804117c20564614409581ba02ec6008bf3018a2ffc5fd84030b4e11c41e28eec80c70224021800d001207440318c15034614cc0128b67082611d41fd81250202042431285b1032611f4357813501661744082908d079a16042aa867f051a3fba031c043001204f4031804f0f06200c006800900ae068c022cc4d008a2ffa021c057001a002402180951f3202be0d18c3e812b2fe46208151027d010e0218057001a002404a8f730112400c05580db1fea04bc0d18c448157068c615409597e6010407e80db025e02aa047c1a317fd010e0048057001a023c0218095015d02ee06581a302b23112057c1a3009e30fc7fa8c44812b3e6404a40ab83922fea04ac4af100602545fc9119187902560ee905b236e1062021c04318322fe40768be4808703040218bf2811f015c00680091ee6068c61f853317d62ffc2378507200a085c2018c4f012a3132031c0f10301015e431800c807b0854620400d802a002401e8c0b001a2fc402b8c0d02b22f7423d80891f7e301a02bc009007a302c0448ea1180d00f6004800d22b62fc2006c015001a00247cc8c11080600f4606805705da107c27c870301ea20247468573045e03a440c81eb0a5a10bc0bd80ba80af1b9c20d86f70f1500f61fd8475032e145402b400d8012302c7cc91491821002601e8015007a3e640068113011200240318d13011e010488c84fb10063a343c181eb009e1dbc07b86f30379023e7cc80891a32044c086883d18ce023c176820b01ea050c746408f8a321b9c11d84b480c700f40068009015601cc0478d95004a103c7cc82ed003a18c412580af02ba018a047cd95004a103c5b3800d00120744373801f011e018a00fc3fb08f6041c08c801e811f103c7cc82b3015e379c2da908d07b628a404740ab807a00347cc80ab1a6a044c004810d107a026463882ed09f23a348488143845e41040f580f1085e14b405dc1c1037902ae01e8f99001a044c004810d107a0264176801d083e08bc82080e5100610bc2968c6d0f06013c02885cd01e207ac0b740998a321b9c11d906480af05541768803083d003609e8009807a015c00481a1013232b4694840122323a3440181eb0f061f9c02780f70175002601e805700e602641ec8d2d080632b4507907b001a200c1ef87830012013a04cd15b0131015e01e8015015600f48be8d2920ba0224688805705da3e640728d2c815700f402b81df0156005401e805705da3e646968403083e03d4746880303d6) (ReplayFast.packedGroup 6 0x1e6094851709c2104c033806500d2435c322807582fe01bc00a40698826015c3fd800302620052033c1290a2e138402b8003138a028c00a40658a2e04a47f0800300af3e647d78014809b19ac37a404b89d61faa01fc5b5007e046c177818d029101060208019234e02b2021c7190266010a023cfd502f9010e1b58066806b01ec05791e1041d0066021803501a604dc02381eb003201b400583711f32000c08886f307f60a3c1b9863706820d0c1ad83ad1ec2013402b80bd0ec2012a02bc68d02262d9c01b806502120f4453e404b87f610dc21c811d0b6603bc05e80850de6044425b83ef1be228848ee8091010e01e41a0834306b602a41ca8c78808f010c005842f006a034c023800306e2056c1dd4047806a01a2021c0430202068c00a80439f3202fc03e803501a6010c1fd86f316d60254075813d0196102402b4043806a034c03e8157085e14b401a80d30c0e03ac8788094806b00d40258043008e005a025c03500863dcc00b404384620dd400a808d1ebd00de5b3804a806b0bdc00c803706e2074c052400b80fe000c1b8800b0282027c8d3813d00860414062807502ca00d203ac5b503fe030c04e404386e20504005807500863f2c0a780a480870dc409e8042813f01b407280a506e1002e00c800a811b082407b808c8133023c0318014811f2ecc001407d80c6011c00a40218a7e0082034d14b01a5018e7cc800280bb1944320853b036d015e27b8117009e1e043c387fd0f3a426c18c8e24806b469c069804f0f0e1e7401a89d5008704240524035820a0292003c10d07f6104c094847508fe2dcc773899f1c7a0a9c1fd81848007001c00181a31ee6037a019c153006203ea001c00700063dcc01a802f0066400c3c2877d1e22068c07d4035800e3dcc021850301f200d4023c06d03460402021cf73000600f60d180ec806b02dc2a99002806701b405f803100b900be0238126805b0334060802d00c5000e037823103a201b47b98863072e000c2f781211c7200bc175821d227e044c0a381510212129402540039ee6218c00181130145000e0368003004705440514003843204e40018e030046029c04784a5013d008e0378397107e06b410c81391c06008c00980fd0ef2203c019816b0349008e701804b0145001e011803d006a05040738015000e02aa004c1ed1df1001e02180b7001203dc00380d2806b005401a8145014900d6055809901d6010c05b80150086039c004c04f03b21e14296877d01ba00d400480d2807b008c03e8057007a0394034407d804601f201ec0af01f2140c00b8073016e400c3c287870efa1e74788803c80fb2d2402f819c80af034c0b08ed0807b01548de814c804700f403e80e70176015c06f81f100461f6202bd1a7000f010c10381bf0fde1dfc00391511f82015a03ec07d002903f66fe88230f8a169c0c080f480fb00f408588cb01fa042c0da82072142358c17791330d2e0ba40a790ad00fa3d3a07ec0f31da100f600a803d01ce034c06ec1ed028a037470a852d004100f606980fd1da1001e17f8b67004a001a010c13b004200f207fc0f901fd061e06b80d283071bc47be41819bca03ea0bdc6430b2105d68d3801682e33be406940858a62064c52a4069810a01a20b7c1fd14a1028e0ed80a282db12f400e4071a0d601c2040c4830101027613e809c82d71afc16d415582aa1fca001c00313a505a6001820c82cb000c1c741618006384a0afc003158d05660018ba282a7000c6dd415180062b2a0a7c00315c9051e0018ba4828b000c5c840d38006034a0a1c003172904fe0018b70824f000c66f412580062e7a08fc003160104660018b048227000c5d6410980062e62082c003160d04060018c3681f7000c6bf40f5800636ba078c0031b7903b60018cdc81d3000c69240e780063472072c0031651037e0018da681bb000c5c640db800636aa06ac0031b6503360018cd88197000c61940c1800636c205fc003187102ee0018da88167000c6df40b18006347a057c003195502b60018ce08157000c66b40a78006325204fc003192102660018c8e812b000c5f1408f80063212044c0031a4101ee0018cda80d7000c6dc406580062e72031c0031af501760018c2480b3000c6be4057800635e202ac0031a1d012e0018b74808b000c6c14043800630c2020c003187500e60018bf6802f3024001c04300aa005c0218f990112000c01c80a4802f100c020808900960114802801700ad0116201804104620112025c003234e012a02bc043014a000a020c40300b20104286906d0a5a424407b805680b3010400191a715f2029402140578312010a02ac713000501160218d750f1614b40f58d4e80870dc4001404180da000a013c157008500362948100801306b40b14003800611b40448009001a009c00180aa80771e6c02c83da8013000c236800880073e64001803b019a01540228003011200ec020809f1829015601d80031f322cc40314049881e0572022c6f320221bdc87040079ebe001c09d40438b6a00fc0fe83ef228a1d14081811f007900fe8508f5f02360d8c7d4403b804a2d9c2e0833b1ebe04ec7cc80078a7e38842b04003800e00240448f99007600fc0f680031a9a055c09e852d10464102001c1eb000608c42e08403202241041178803101214b433288430b6a3d7c7f282090aca)) (q (ReplayFast.packedGroup 6 0x20f40868015007e07f41f78167133e0092001c00500be469c00140058006446c005400387b600541fd8005004e001c06c40018936000c00b80010032004c00a80110036002402880d303d61bcc3b7828a8037005c0008bab0031004600a81d1003e008401180170002006400a802b004e0ef41ea8011005e28cc13789b3035a1fcc861877b02c61e0c0f581708007000c00b8001003239b437740178132006c2178015005a007400383bd1f32208c8d3801700263da422081090286008200ecf99234e005c0038025003a00a405991e100d500b6086883d133e0f2c23c816e8037043400a89ef234e005c00383bd002a3e64411803107ee11a400d803303da034c362802d0df500ce0288a930f021e146fe877d22d900c600a83fb021a20f425c86dd0de605ba00dd1a7002e001c00d80230aae00a2000c031002e00547cc8127020a25b41de8021000100c6005842f002a3e64093810512da000c1fd819301de0edc06687e5088237f47db871300f500060008034805f00040b4402d8002130a014c00105d900560008014804f0004039402580020242011c00101d1007e00080e480370004058401180020222007c00100a900361ed8005881e42344ba90231b2a026c00640019ee6068c00080ed000a029c0368017211e1e143be8f1101f63ba40d68096800301b400b8005014e006c06f8147000208c40e8800700de266c0e2810d01ea03ec0a9882308e2004c02d84410aae16947b480f1085e419c1d18519043207a402390648003006c11881d1000a01b400b82a505420a7c05380df000203b4003806f073a04343d780f5208605dc23884e9022a352470180fa800300045d98152800301b400b80b7000a029c84787850efa308c07d8077001e004400080eb0f0e1e7476e8ee90f0237dc3c4884303b2056409282b704620864767811501a201740a580cf07ba0f84239850f068e0a6c3e4882f10ea28ec85487090bf1006e002802300360014053401b800e03cc00d80f4800b2a0c069803b000a3e640f0803d01ee013c3c3879d004e045409781a301e206ac07a4005804e04840018005004a012400f40058006009c090812f022a2a0c0698005081e0574025803d01ee08b40d540058006041c0138121025e2a0c069800500da0f54017803306f203dc506801c804f343404c400584620744002817300060184002c045000a009c3128032804f0114002802f00da005c013802d0d9a0132012c03b006202ca00fc03b00a50016012840f008a00e4021803b046207440368017004e1484020824b211a0f342bb854f0aaa1604032871d00ae00a400f81a3020e10dc21c913d01e203b432a8a2319de02dc16b8004805300e411881d1095a12a40144057804e00ec38e8521007208c40e888590102060c2b780d32116012c02b81e309ee02b2020c219004e103c0228039046207440208f79046207440968042808b009c112861f082a010c01d804507d618447258c16808b048c021c0270006010c30f884b0076392c0388255042500c6018804480cb08c40e8829f044208aa029c1a301e1013601d804502da00ca021c03b01c2147c11881d100da000c20a82250c3e022c020805300861c1c4fe40438076000c7cc82250c3e014c021806d0a3e038411881d101161054020817900ca179c00b80b7016a047c08c80ab015a03b43638a6114e62dfc0ca819b146e160c54f4043882a0134356804280cb005c15b80b9018e279415c89e080a708c40e880030c3e0894045841500823e6401d80e10a3e01b400b806501b602b406a846b016e00ec7cc80f10462074430f822501161054020856500da2a844fe80c705a2299402987b880cb1e640f1817b202e1ab422590870dea19d442c403b8076023a021c5b90c2100ee021803b09d2032454180d300af343408a806d002e068c07680b701ee017201dc04300ae3e6401e823103a2015c3108225011610540208f99004e01b400b81a301ea02dc27b86cd01f634340128115007601747bc80f7030d015e23d8043020e39c401e8027008611ec0838e71009601b400b80b709ee343460b811502563e0c02e803301ee015c069405d845a053202bc02700da0e6437580d70ed23de4314868e8097068c07a404380de04841d184c50006040c28c817c8067068c019404185460abc09585fa807300dc0188112804f0a5c047402381fe3b4200dc46b0095005e00d80170029006e0118038802f00e403e80270a320fec3738e550036034c0a880a303fa005c04980a0804f3e640a8807d000e010405180270986007200dc07d02a2057c379810f040e017400d899f20ce37c433c915c803701f4103810f0de63e640038041067e0074021801703aa01bc1cb81910035010e1188f9900fa130c0ab4039803200e2003c0650d16019c00380570826010c01287fb1dbe1c64326863f0c96000c09a80148087015c034800300f2019402b84750a2a3aac21e804301d201d402a4043800e015c209804280f301940038057082601f40ba8eab008701bc43280e3008501a6003805700ca0d9c0344075802a0fec0aa8ae680d308c4041406580ae0192033c00700ae0a9c327871900cb11fc0014007800e019423681d080cb001c033806500d2435c094851709c2104c03a400780f2019c032842700ae001c21d407980ae104c03c81310005) (ReplayFast.packedGroup 2 0x1000a04fc001803700420052002c01501320bfc0024003802a018c00181d1002a0004002800e8007000c00c8001000e01640d9813f006e005411187b501a5001e0018137003200ac013801507f60032002c40f000200dc01f40038006000401b813f041e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28546 : (runProg 6 (evenMask 217) (s28546,get4 s28546 0) p28546).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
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
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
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
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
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
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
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
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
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
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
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
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h34 h36 h38 h44 h56 h71 h74 h82 h85 h98 h104 h108
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u6 (R u1 Z42 1) 6) 34)
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u70 := (R u6 Z247 6)
  have u7 := (R u71 Z300 71)
  have u10 := (R u74 Z459 74)
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u18 := (R u82 Z883 82)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s28546 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3689,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u82 Z1132 82),Z5040,(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨(R u37 Z1960 37),Z6791,(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2840⟩,⟨⟨(R u65 Z450 65),(R Z3992 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1330 u10 10),(R (R Z5770 u36 36) u56 56),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u101 Z2317 101),Z7351,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u74 Z698 74),Z4468,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1506,(R Z6317 u104 104),Z1506,Z1506⟩,⟨(R u44 Z2447 44),(R Z7635 u104 104),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3211⟩,⟨⟨Z829,(R (R Z4758 u8 8) u36 36),Z829,Z829⟩,⟨Z1628,Z6594,Z1628,Z1628⟩,⟨Z2681,(R Z7774 u104 104),Z2681,Z2681⟩,Z3372⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3756,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1182 71),(R Z5183 u56 56),(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z6837,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,Z2894⟩,⟨⟨(R u27 Z524 27),Z4080,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u91 Z1380 91),(R Z5847 u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2368,Z7389,Z2368,Z2368⟩,(R Z3103 u108 108)⟩,⟨⟨(R u71 Z752 71),Z4552,(R u71 Z752 71),(R u71 Z752 71)⟩,⟨Z1528,Z6458,Z1528,Z1528⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z7663 u104 104),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3264⟩,⟨⟨(R u91 Z970 91),(R Z4842 u8 8),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1651,(R Z6618 u104 104),Z1651,Z1651⟩,⟨Z2698,Z7796,Z2698,Z2698⟩,Z3475⟩⟩,⟨⟨⟨Z185,Z3823,Z185,Z185⟩,⟨Z1229,(R Z5439 u56 56),Z1229,Z1229⟩,⟨(R u44 Z2175 44),Z6872,(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u74 Z603 74),Z4184,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u27 Z1399 27),Z5988,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2389,Z7440,Z2389,Z2389⟩,Z3160⟩,⟨⟨Z784,(R Z4636 u56 56),Z784,Z784⟩,⟨Z1551,Z6489,Z1551,Z1551⟩,⟨(R u82 Z2585 82),Z7687,(R u82 Z2585 82),(R u82 Z2585 82)⟩,Z3294⟩,⟨⟨Z1021,(R Z4886 u8 8),Z1021,Z1021⟩,⟨(R (R Z1787 u33 33) u36 36),Z6666,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨Z2753,Z7833,Z2753,Z2753⟩,Z3572⟩⟩,⟨⟨⟨(R u71 (R Z347 u69 69) 71),Z3873,(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,⟨Z1247,Z5570,Z1247,Z1247⟩,⟨(R u44 Z2236 44),Z7304,(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u57 Z2952 57)⟩,⟨⟨(R Z666 u69 69),Z4328,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1447,(R Z6261 u104 104),Z1447,Z1447⟩,⟨Z2431,(R Z7467 u104 104),Z2431,Z2431⟩,Z3194⟩,⟨⟨Z812,(R Z4712 u56 56),Z812,Z812⟩,⟨(R u91 Z1586 91),Z6522,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2645,Z7721,Z2645,Z2645⟩,Z3310⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z4984,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u37 Z1885 37),Z6770,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2803,Z7852,Z2803,Z2803⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3694,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1148,Z5072,Z1148,Z1148⟩,⟨(R u37 Z1972 37),(R Z6821 u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2850⟩,⟨⟨(R u74 Z497 74),(R Z4008 u8 8),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u82 (R u74 Z1347 74) 82),(R (R Z5783 u36 36) u56 56),(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,⟨Z2336,Z7365,Z2336,Z2336⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z707,Z4504,Z707,Z707⟩,⟨Z1511,Z6325,Z1511,Z1511⟩,⟨Z2451,Z7640,Z2451,Z2451⟩,Z3234⟩,⟨⟨(R u82 (R (R Z930 u66 66) u81 81) 82),(R (R Z4764 u8 8) u56 56),(R u82 (R (R Z930 u66 66) u81 81) 82),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,⟨Z1635,Z6600,Z1635,Z1635⟩,⟨Z2685,Z7784,Z2685,Z2685⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3780,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 (R u71 Z1188 71) 85),Z5215,(R u85 (R u71 Z1188 71) 85),(R u85 (R u71 Z1188 71) 85)⟩,⟨(R u121 Z2102 121),Z6851,(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z2903⟩,⟨⟨(R u91 Z550 91),Z4096,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1384 91),(R Z5857 u56 56),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2372,Z7425,Z2372,Z2372⟩,(R u57 Z3112 57)⟩,⟨⟨(R u71 Z759 71),(R Z4568 u36 36),(R u71 Z759 71),(R u71 Z759 71)⟩,⟨Z1534,(R Z6464 u104 104),Z1534,Z1534⟩,⟨(R u121 Z2525 121),Z7673,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3270⟩,⟨⟨(R u91 Z982 91),(R Z4856 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1655,(R Z6622 u104 104),Z1655,Z1655⟩,⟨(R u37 Z2708 37),(R Z7806 u104 104),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3515⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3835,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1233,(R (R Z5469 u36 36) u56 56),Z1233,Z1233⟩,⟨(R Z2217 u108 108),Z6878,(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u121 Z2938 121)⟩,⟨⟨Z618,(R Z4216 u36 36),Z618,Z618⟩,⟨(R u27 Z1403 27),(R Z5999 u104 104),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2403,(R Z7453 u104 104),Z2403,Z2403⟩,Z3173⟩,⟨⟨Z796,Z4652,Z796,Z796⟩,⟨(R u27 Z1558 27),(R Z6501 u104 104),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2616,Z7701,Z2616,Z2616⟩,Z3298⟩,⟨⟨(R u82 Z1027 82),(R (R Z4894 u8 8) u56 56),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1813,Z6672,Z1813,Z1813⟩,⟨(R (R Z2776 u38 38) u56 56),Z7838,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3579⟩⟩,⟨⟨⟨(R u71 (R Z352 u69 69) 71),Z3879,(R u71 (R Z352 u69 69) 71),(R u71 (R Z352 u69 69) 71)⟩,⟨Z1251,(R Z5659 u56 56),Z1251,Z1251⟩,⟨Z2276,(R Z7335 u104 104),Z2276,Z2276⟩,(R u57 Z2956 57)⟩,⟨⟨Z671,Z4360,Z671,Z671⟩,⟨(R u85 Z1475 85),Z6270,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2435,Z7477,Z2435,Z2435⟩,Z3199⟩,⟨⟨Z817,Z4728,Z817,Z817⟩,⟨(R u91 Z1596 91),Z6528,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2651,Z7725,Z2651,Z2651⟩,Z3314⟩,⟨⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),(R Z5013 u36 36),(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨(R u101 Z1891 101),Z6775,(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2821,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3743,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1173 u7 7),(R Z5144 u56 56),(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u101 Z1998 101),Z6827,(R u101 Z1998 101),(R u101 Z1998 101)⟩,Z2856⟩,⟨⟨(R u74 (R Z506 u66 66) 74),(R Z4024 u8 8),(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u74 Z1352 74),Z5793,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2348,(R Z7372 u104 104),Z2348,Z2348⟩,Z3052⟩,⟨⟨(R u74 Z716 74),Z4520,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1516,Z6336,Z1516,Z1516⟩,⟨Z2455,Z7654,Z2455,Z2455⟩,Z3245⟩,⟨⟨(R u82 (R Z935 u66 66) 82),(R (R Z4795 u8 8) u56 56),(R u82 (R Z935 u66 66) 82),(R u82 (R Z935 u66 66) 82)⟩,⟨Z1643,(R Z6608 u104 104),Z1643,Z1643⟩,⟨Z2689,Z7788,Z2689,Z2689⟩,Z3456⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),Z3792,(R (R (R Z164 u2 2) u8 8) u36 36),(R (R (R Z164 u2 2) u8 8) u36 36)⟩,⟨Z1201,(R Z5294 u56 56),Z1201,Z1201⟩,⟨(R u44 (R u34 Z2119 34) 44),(R Z6857 u104 104),(R u44 (R u34 Z2119 34) 44),(R u44 (R u34 Z2119 34) 44)⟩,(R Z2910 u104 104)⟩,⟨⟨Z560,Z4120,Z560,Z560⟩,⟨(R u91 Z1389 91),(R Z5871 u56 56),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2376,Z7430,Z2376,Z2376⟩,(R u121 Z3137 121)⟩,⟨⟨(R u71 Z768 71),(R Z4584 u36 36),(R u71 Z768 71),(R u71 Z768 71)⟩,⟨Z1540,Z6473,Z1540,Z1540⟩,⟨(R u34 Z2553 34),Z7678,(R u34 Z2553 34),(R u34 Z2553 34)⟩,Z3277⟩,⟨⟨Z1006,(R (R Z4861 u8 8) u36 36),Z1006,Z1006⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6626 u104 104),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u101 Z2732 101),(R Z7810 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3540⟩⟩,⟨⟨⟨(R (R (R u6 (R (R Z270 u2 2) u5 5) 6) u8 8) u38 38),Z3854,(R (R (R u6 (R (R Z270 u2 2) u5 5) 6) u8 8) u38 38),(R (R (R u6 (R (R Z270 u2 2) u5 5) 6) u8 8) u38 38)⟩,⟨Z1237,Z5487,Z1237,Z1237⟩,⟨Z2222,Z6883,Z2222,Z2222⟩,(R u121 Z2942 121)⟩,⟨⟨(R Z640 u5 5),Z4252,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1423 91),Z6028,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2414,Z7458,Z2414,Z2414⟩,Z3179⟩,⟨⟨(R Z802 u8 8),Z4668,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u27 Z1565 27),Z6509,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2626,(R Z7706 u104 104),Z2626,Z2626⟩,Z3302⟩,⟨⟨(R u82 Z1031 82),(R Z4902 u8 8),(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z6692,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2788,Z7843,Z2788,Z2788⟩,Z3594⟩⟩,⟨⟨⟨Z396,Z3883,Z396,Z396⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5734 u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2291 37),Z7341,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u6 Z679 6),Z4412,(R u6 Z679 6),(R u6 Z679 6)⟩,⟨(R u85 Z1487 85),Z6285,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2439,Z7481,Z2439,Z2439⟩,Z3203⟩,⟨⟨Z821,(R Z4744 u8 8),Z821,Z821⟩,⟨Z1608,(R Z6570 u104 104),Z1608,Z1608⟩,⟨(R (R Z2670 u36 36) u56 56),Z7729,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,Z3322⟩,⟨⟨(R u6 Z1111 6),Z5022,(R u6 Z1111 6),(R u6 Z1111 6)⟩,⟨(R u101 Z1896 101),Z6781,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R Z2828 u56 56),Z3642⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3750,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u85 (R u71 Z1177 71) 85),Z5165,(R u85 (R u71 Z1177 71) 85),(R u85 (R u71 Z1177 71) 85)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6833,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,Z2887⟩,⟨⟨(R u74 (R Z511 u66 66) 74),(R Z4040 u8 8),(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u27 Z1369 27),Z5829,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R Z2355 u38 38),(R Z7376 u104 104),(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R Z3099 u108 108)⟩,⟨⟨Z731,Z4536,Z731,Z731⟩,⟨Z1521,Z6344,Z1521,Z1521⟩,⟨Z2477,Z7658,Z2477,Z2477⟩,Z3259⟩,⟨⟨(R u27 Z945 27),(R (R Z4816 u8 8) u36 36),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1647,(R Z6612 u104 104),Z1647,Z1647⟩,⟨Z2693,Z7792,Z2693,Z2693⟩,Z3465⟩⟩,⟨⟨⟨Z174,Z3813,Z174,Z174⟩,⟨Z1212,(R Z5404 u56 56),Z1212,Z1212⟩,⟨(R u74 Z2162 74),(R Z6861 u104 104),(R u74 Z2162 74),(R u74 Z2162 74)⟩,(R u57 Z2925 57)⟩,⟨⟨(R u44 Z585 44),Z4156,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u27 Z1395 27),Z5966,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2380,Z7435,Z2380,Z2380⟩,(R u121 Z3144 121)⟩,⟨⟨Z778,(R Z4608 u56 56),Z778,Z778⟩,⟨Z1546,Z6484,Z1546,Z1546⟩,⟨(R u82 Z2571 82),Z7683,(R u82 Z2571 82),(R u82 Z2571 82)⟩,(R Z3288 u56 56)⟩,⟨⟨(R Z1013 u18 18),(R Z4869 u8 8),(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38),Z6656,(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38),(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38)⟩,⟨(R u101 Z2740 101),(R Z7814 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3564⟩⟩,⟨⟨⟨(R u71 Z334 71),Z3861,(R u71 Z334 71),(R u71 Z334 71)⟩,⟨Z1243,(R Z5504 u56 56),Z1243,Z1243⟩,⟨(R u44 Z2229 44),(R Z7299 u104 104),(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u57 Z2947 57)⟩,⟨⟨Z647,Z4288,Z647,Z647⟩,⟨(R u91 Z1427 91),Z6245,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2427,(R Z7463 u104 104),Z2427,Z2427⟩,Z3186⟩,⟨⟨Z808,Z4688,Z808,Z808⟩,⟨(R u27 Z1572 27),Z6514,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2639,(R Z7710 u104 104),Z2639,Z2639⟩,Z3306⟩,⟨⟨Z1035,Z4914,Z1035,Z1035⟩,⟨(R (R Z1869 u104 104) u108 108),Z6708,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2795,Z7848,Z2795,Z2795⟩,Z3613⟩⟩,⟨⟨⟨(R u74 (R u65 Z434 65) 74),(R Z3976 u8 8),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5749 u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2310 101),Z7347,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u6 Z686 6),Z4444,(R u6 Z686 6),(R u6 Z686 6)⟩,⟨Z1501,Z6304,Z1501,Z1501⟩,⟨Z2443,Z7485,Z2443,Z2443⟩,Z3207⟩,⟨⟨Z825,(R Z4750 u8 8),Z825,Z825⟩,⟨Z1622,Z6588,Z1622,Z1622⟩,⟨Z2677,(R Z7770 u104 104),Z2677,Z2677⟩,Z3351⟩,⟨⟨(R u85 Z1125 85),Z5036,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6787,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,Z2832,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33),Z3690,(R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33),(R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33)⟩,⟨(R u82 Z1134 82),Z5041,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R u37 Z1961 37),Z6792,(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z2841⟩,⟨⟨(R u74 Z488 74),(R Z3996 u8 8),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R (R Z1331 u10 10) u18 18),(R Z5771 u36 36),(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,⟨(R u101 Z2320 101),Z7352,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z701,Z4472,Z701,Z701⟩,⟨Z1507,(R Z6318 u104 104),Z1507,Z1507⟩,⟨(R u44 Z2448 44),Z7637,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3219⟩,⟨⟨(R u82 Z920 82),(R Z4759 u8 8),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1629,Z6595,Z1629,Z1629⟩,⟨Z2682,(R Z7775 u104 104),Z2682,Z2682⟩,Z3373⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3763,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1183,(R Z5187 u56 56),Z1183,Z1183⟩,⟨(R u57 Z2067 57),Z6838,(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z2896⟩,⟨⟨(R u27 Z531 27),(R Z4084 u36 36),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1381 91),(R Z5848 u56 56),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2369,Z7392,Z2369,Z2369⟩,Z3105⟩,⟨⟨Z754,(R Z4556 u36 36),Z754,Z754⟩,⟨Z1529,(R Z6461 u104 104),Z1529,Z1529⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z7664 u104 104),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3265⟩,⟨⟨(R u91 Z971 91),(R (R Z4849 u8 8) u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1652,(R Z6619 u104 104),Z1652,Z1652⟩,⟨Z2699,(R Z7803 u104 104),Z2699,Z2699⟩,Z3508⟩⟩,⟨⟨⟨Z186,Z3824,Z186,Z186⟩,⟨Z1230,(R Z5454 u36 36),Z1230,Z1230⟩,⟨Z2181,Z6873,Z2181,Z2181⟩,(R u121 Z2933 121)⟩,⟨⟨(R u74 Z605 74),Z4188,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u27 Z1400 27),Z5994,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2392,Z7441,Z2392,Z2392⟩,Z3166⟩,⟨⟨Z787,Z4640,Z787,Z787⟩,⟨Z1552,Z6490,Z1552,Z1552⟩,⟨(R Z2588 u98 98),(R Z7697 u104 104),(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3295⟩,⟨⟨Z1022,(R Z4887 u8 8),Z1022,Z1022⟩,⟨(R (R Z1788 u33 33) u36 36),Z6667,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨Z2760,Z7834,Z2760,Z2760⟩,Z3574⟩⟩,⟨⟨⟨(R u71 (R Z348 u69 69) 71),Z3874,(R u71 (R Z348 u69 69) 71),(R u71 (R Z348 u69 69) 71)⟩,⟨Z1248,(R Z5604 u56 56),Z1248,Z1248⟩,⟨(R u44 Z2239 44),Z7305,(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u57 Z2953 57)⟩,⟨⟨(R Z668 u69 69),(R Z4332 u36 36),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1450,(R Z6262 u104 104),Z1450,Z1450⟩,⟨Z2432,Z7474,Z2432,Z2432⟩,Z3195⟩,⟨⟨Z813,(R Z4716 u56 56),Z813,Z813⟩,⟨(R u91 Z1590 91),Z6523,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2646,Z7722,Z2646,Z2646⟩,Z3311⟩,⟨⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),Z4995,(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R Z6771 u104 104),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,Z2804,Z3620⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),Z3696,(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,⟨Z1157,Z5100,Z1157,Z1157⟩,⟨(R u101 Z1995 101),Z6823,(R u101 Z1995 101),(R u101 Z1995 101)⟩,Z2853⟩,⟨⟨(R u74 Z498 74),(R (R Z4012 u8 8) u36 36),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u82 Z1348 82),(R (R Z5784 u36 36) u56 56),(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2341,Z7367,Z2341,Z2341⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u74 Z709 74),Z4508,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1513,Z6326,Z1513,Z1513⟩,⟨(R u44 Z2452 44),Z7641,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3237⟩,⟨⟨(R u82 (R (R Z932 u66 66) u81 81) 82),(R Z4765 u8 8),(R u82 (R (R Z932 u66 66) u81 81) 82),(R u82 (R (R Z932 u66 66) u81 81) 82)⟩,⟨Z1640,(R Z6605 u104 104),Z1640,Z1640⟩,⟨Z2686,Z7785,Z2686,Z2686⟩,Z3380⟩⟩,⟨⟨⟨Z141,Z3784,Z141,Z141⟩,⟨(R u85 (R u71 Z1190 71) 85),Z5221,(R u85 (R u71 Z1190 71) 85),(R u85 (R u71 Z1190 71) 85)⟩,⟨(R u121 Z2106 121),Z6853,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R Z2906 u104 104)⟩,⟨⟨(R u91 Z554 91),(R Z4108 u56 56),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1385 91),(R Z5863 u56 56),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2373,(R Z7426 u104 104),Z2373,Z2373⟩,(R u57 Z3117 57)⟩,⟨⟨(R u71 Z761 71),(R Z4572 u36 36),(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1537,Z6469,Z1537,Z1537⟩,⟨(R Z2537 u81 81),Z7675,(R Z2537 u81 81),(R Z2537 u81 81)⟩,Z3271⟩,⟨⟨(R Z985 u81 81),(R Z4857 u8 8),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1656,(R Z6623 u104 104),Z1656,Z1656⟩,⟨(R u37 Z2712 37),(R Z7807 u104 104),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3536⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3837,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1234,(R Z5470 u36 36),Z1234,Z1234⟩,⟨(R Z2219 u108 108),Z6879,(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 Z2939 121)⟩,⟨⟨Z621,Z4224,Z621,Z621⟩,⟨(R u27 Z1404 27),(R Z6000 u104 104),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2404,Z7455,Z2404,Z2404⟩,Z3174⟩,⟨⟨(R Z798 u8 8),Z4656,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1559 27),(R Z6502 u104 104),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2618,Z7702,Z2618,Z2618⟩,Z3299⟩,⟨⟨(R u82 Z1028 82),(R (R Z4898 u8 8) u56 56),(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨Z1814,Z6678,Z1814,Z1814⟩,⟨(R (R Z2777 u38 38) u56 56),Z7840,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3589⟩⟩,⟨⟨⟨(R u71 Z384 71),Z3880,(R u71 Z384 71),(R u71 Z384 71)⟩,⟨Z1252,(R Z5689 u56 56),Z1252,Z1252⟩,⟨(R u37 Z2278 37),Z7337,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u6 Z673 6),Z4380,(R u6 Z673 6),(R u6 Z673 6)⟩,⟨Z1476,Z6272,Z1476,Z1476⟩,⟨(R u44 Z2436 44),Z7478,(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3200⟩,⟨⟨Z818,Z4732,Z818,Z818⟩,⟨(R u91 Z1597 91),Z6530,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2656,Z7726,Z2656,Z2656⟩,Z3315⟩,⟨⟨Z1095,(R Z5014 u36 36),Z1095,Z1095⟩,⟨(R u101 Z1892 101),Z6776,(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2824,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3746,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1174 u7 7) u21 21),(R Z5149 u36 36),(R (R Z1174 u7 7) u21 21),(R (R Z1174 u7 7) u21 21)⟩,⟨(R u101 (R u71 Z1999 71) 101),Z6828,(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,Z2857⟩,⟨⟨(R u74 (R Z507 u66 66) 74),(R Z4028 u8 8),(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u82 (R u74 Z1353 74) 82),Z5799,(R u82 (R u74 Z1353 74) 82),(R u82 (R u74 Z1353 74) 82)⟩,⟨(R Z2351 u38 38),(R Z7373 u104 104),(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R u44 Z3069 44)⟩,⟨⟨(R Z721 u70 70),Z4524,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1518,Z6338,Z1518,Z1518⟩,⟨Z2464,Z7655,Z2464,Z2464⟩,Z3246⟩,⟨⟨Z936,(R (R Z4803 u8 8) u36 36),Z936,Z936⟩,⟨Z1644,(R Z6609 u104 104),Z1644,Z1644⟩,⟨Z2690,Z7789,Z2690,Z2690⟩,Z3460⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u36 36),Z3799,(R (R Z165 u2 2) u36 36),(R (R Z165 u2 2) u36 36)⟩,⟨Z1202,(R Z5309 u56 56),Z1202,Z1202⟩,⟨(R u44 (R u34 Z2128 34) 44),(R Z6858 u104 104),(R u44 (R u34 Z2128 34) 44),(R u44 (R u34 Z2128 34) 44)⟩,(R Z2911 u104 104)⟩,⟨⟨Z565,Z4144,Z565,Z565⟩,⟨(R u91 Z1390 91),Z5890,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2377,Z7431,Z2377,Z2377⟩,(R u121 Z3138 121)⟩,⟨⟨(R u71 Z770 71),(R Z4588 u36 36),(R u71 Z770 71),(R u71 Z770 71)⟩,⟨Z1541,Z6474,Z1541,Z1541⟩,⟨(R u34 Z2558 34),Z7679,(R u34 Z2558 34),(R u34 Z2558 34)⟩,Z3280⟩,⟨⟨Z1008,(R (R Z4863 u8 8) u36 36),Z1008,Z1008⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6627 u104 104),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u101 Z2734 101),(R Z7811 u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3546⟩⟩,⟨⟨⟨(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),Z3858,(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38)⟩,⟨Z1238,(R Z5490 u56 56),Z1238,Z1238⟩,⟨(R u44 Z2224 44),Z7295,(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u121 Z2944 121)⟩,⟨⟨(R Z642 u5 5),Z4268,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1424 91),Z6233,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2415,Z7459,Z2415,Z2415⟩,Z3180⟩,⟨⟨(R Z803 u8 8),Z4672,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u27 Z1566 27),Z6510,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2627,(R Z7707 u104 104),Z2627,Z2627⟩,Z3303⟩,⟨⟨Z1032,(R Z4903 u8 8),Z1032,Z1032⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),Z6700,(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨Z2790,Z7844,Z2790,Z2790⟩,Z3595⟩⟩,⟨⟨⟨(R (R Z405 u70 70) u104 104),Z3884,(R (R Z405 u70 70) u104 104),(R (R Z405 u70 70) u104 104)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5736,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2296 37),Z7342,(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u6 Z680 6),Z4416,(R u6 Z680 6),(R u6 Z680 6)⟩,⟨(R u85 Z1493 85),Z6289,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u44 Z2440 44),Z7482,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3204⟩,⟨⟨Z822,(R (R Z4747 u8 8) u56 56),Z822,Z822⟩,⟨Z1617,(R Z6571 u104 104),Z1617,Z1617⟩,⟨(R (R Z2672 u36 36) u56 56),Z7730,(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,Z3326⟩,⟨⟨(R u6 Z1115 6),Z5026,(R u6 Z1115 6),(R u6 Z1115 6)⟩,⟨(R u101 Z1898 101),Z6782,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R Z2829 u56 56),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3752,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 Z1178 85),Z5171,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z6834,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,Z2889⟩,⟨⟨Z512,(R Z4044 u8 8),Z512,Z512⟩,⟨(R u27 Z1377 27),(R Z5834 u56 56),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2358,Z7383,Z2358,Z2358⟩,Z3100⟩,⟨⟨Z747,(R Z4540 u56 56),Z747,Z747⟩,⟨Z1524,Z6449,Z1524,Z1524⟩,⟨(R (R Z2482 u104 104) u108 108),Z7659,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3260⟩,⟨⟨(R u27 Z954 27),(R Z4827 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1648,(R Z6614 u104 104),Z1648,Z1648⟩,⟨Z2695,Z7793,Z2695,Z2695⟩,Z3470⟩⟩,⟨⟨⟨Z175,Z3814,Z175,Z175⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z5408 u56 56),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z6862 u104 104),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u74 Z592 74),Z4160,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u27 Z1396 27),Z5968,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2381,(R Z7436 u104 104),Z2381,Z2381⟩,(R u121 Z3150 121)⟩,⟨⟨Z780,Z4612,Z780,Z780⟩,⟨Z1547,Z6485,Z1547,Z1547⟩,⟨(R u82 Z2574 82),Z7684,(R u82 Z2574 82),(R u82 Z2574 82)⟩,(R Z3290 u56 56)⟩,⟨⟨(R u82 Z1016 82),(R Z4874 u8 8),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),Z6660,(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z7815 u104 104),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3566⟩⟩,⟨⟨⟨(R u71 Z335 71),Z3864,(R u71 Z335 71),(R u71 Z335 71)⟩,⟨Z1244,(R Z5505 u56 56),Z1244,Z1244⟩,⟨(R u44 Z2230 44),Z7301,(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u57 Z2948 57)⟩,⟨⟨Z656,(R Z4300 u56 56),Z656,Z656⟩,⟨(R u91 Z1428 91),Z6246,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2428,(R Z7464 u104 104),Z2428,Z2428⟩,Z3187⟩,⟨⟨Z809,(R Z4696 u56 56),Z809,Z809⟩,⟨(R u91 Z1580 91),Z6516,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2641,(R Z7711 u104 104),Z2641,Z2641⟩,Z3307⟩,⟨⟨Z1040,Z4945,Z1040,Z1040⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),Z6764,(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨Z2800,Z7849,Z2800,Z2800⟩,Z3614⟩⟩,⟨⟨⟨(R u74 (R u65 Z437 65) 74),(R Z3980 u8 8),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5761 u36 36),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2311 101),Z7348,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u121 Z2981 121)⟩,⟨⟨Z687,(R Z4456 u56 56),Z687,Z687⟩,⟨Z1503,Z6305,Z1503,Z1503⟩,⟨Z2444,Z7486,Z2444,Z2444⟩,Z3208⟩,⟨⟨Z826,(R Z4755 u8 8),Z826,Z826⟩,⟨Z1623,Z6590,Z1623,Z1623⟩,⟨Z2678,(R Z7771 u104 104),Z2678,Z2678⟩,Z3352⟩,⟨⟨(R u85 (R u82 Z1126 82) 85),Z5037,(R u85 (R u82 Z1126 82) 85),(R u85 (R u82 Z1126 82) 85)⟩,⟨(R u101 Z1939 101),Z6788,(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2834,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3691,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1136,Z5065,Z1136,Z1136⟩,⟨(R u37 Z1969 37),Z6818,(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2842⟩,⟨⟨(R u74 Z491 74),(R Z4000 u8 8),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u82 Z1344 82),(R (R Z5775 u36 36) u56 56),(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R u101 Z2322 101),(R Z7362 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u74 Z703 74),(R Z4476 u36 36),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1508,(R Z6319 u104 104),Z1508,Z1508⟩,⟨Z2449,Z7638,Z2449,Z2449⟩,Z3220⟩,⟨⟨(R u82 Z924 82),(R Z4760 u8 8),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1630,Z6596,Z1630,Z1630⟩,⟨Z2683,Z7782,Z2683,Z2683⟩,Z3375⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3775,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1184 71),(R Z5189 u56 56),(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u57 Z2070 57),(R Z6848 u104 104),(R u57 Z2070 57),(R u57 Z2070 57)⟩,Z2898⟩,⟨⟨(R u91 Z544 91),Z4088,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1382 91),(R Z5849 u56 56),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2370,Z7395,Z2370,Z2370⟩,(R u57 Z3106 57)⟩,⟨⟨(R u71 Z755 71),(R Z4560 u36 36),(R u71 Z755 71),(R u71 Z755 71)⟩,⟨Z1530,(R Z6462 u104 104),Z1530,Z1530⟩,⟨(R u57 Z2490 57),(R Z7665 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3267⟩,⟨⟨(R u91 Z979 91),(R Z4852 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1653,(R Z6620 u104 104),Z1653,Z1653⟩,⟨Z2700,(R Z7804 u104 104),Z2700,Z2700⟩,Z3509⟩⟩,⟨⟨⟨Z187,Z3830,Z187,Z187⟩,⟨Z1231,(R Z5460 u56 56),Z1231,Z1231⟩,⟨Z2207,Z6875,Z2207,Z2207⟩,(R u121 Z2934 121)⟩,⟨⟨Z608,Z4192,Z608,Z608⟩,⟨(R u27 Z1401 27),(R Z5997 u104 104),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2395,Z7442,Z2395,Z2395⟩,Z3167⟩,⟨⟨Z789,Z4644,Z789,Z789⟩,⟨Z1553,Z6492,Z1553,Z1553⟩,⟨Z2594,Z7699,Z2594,Z2594⟩,Z3296⟩,⟨⟨Z1025,(R Z4888 u8 8),Z1025,Z1025⟩,⟨(R Z1791 u33 33),Z6668,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨Z2771,Z7835,Z2771,Z2771⟩,Z3575⟩⟩,⟨⟨⟨(R u71 (R Z349 u69 69) 71),Z3875,(R u71 (R Z349 u69 69) 71),(R u71 (R Z349 u69 69) 71)⟩,⟨Z1249,(R Z5634 u56 56),Z1249,Z1249⟩,⟨(R u44 Z2242 44),Z7332,(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u57 Z2954 57)⟩,⟨⟨(R Z669 u69 69),Z4344,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R Z1469 u21 21),(R Z6264 u104 104),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2433,Z7475,Z2433,Z2433⟩,Z3196⟩,⟨⟨Z815,(R Z4720 u56 56),Z815,Z815⟩,⟨(R u91 Z1591 91),Z6524,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2647,Z7723,Z2647,Z2647⟩,Z3312⟩,⟨⟨(R u85 (R Z1092 u69 69) 85),Z5005,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 Z1889 101),Z6773,(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2805,Z3632⟩⟩⟩,⟨⟨⟨⟨Z88,Z3727,Z88,Z88⟩,⟨(R (R Z1169 u7 7) u21 21),(R Z5138 u36 36),(R (R Z1169 u7 7) u21 21),(R (R Z1169 u7 7) u21 21)⟩,⟨(R u101 Z1996 101),Z6824,(R u101 Z1996 101),(R u101 Z1996 101)⟩,Z2854⟩,⟨⟨(R u74 Z501 74),(R Z4016 u8 8),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u74 Z1349 74),(R (R Z5785 u36 36) u56 56),(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2342,Z7368,Z2342,Z2342⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u74 Z710 74),Z4512,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1514,Z6328,Z1514,Z1514⟩,⟨(R u44 Z2453 44),Z7642,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3239⟩,⟨⟨(R u82 (R (R Z933 u66 66) u81 81) 82),(R Z4766 u8 8),(R u82 (R (R Z933 u66 66) u81 81) 82),(R u82 (R (R Z933 u66 66) u81 81) 82)⟩,⟨Z1641,(R Z6606 u104 104),Z1641,Z1641⟩,⟨Z2687,Z7786,Z2687,Z2687⟩,Z3441⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z3786,(R (R Z162 u2 2) u8 8),(R (R Z162 u2 2) u8 8)⟩,⟨(R u71 Z1193 71),(R Z5264 u56 56),(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨Z2112,Z6854,Z2112,Z2112⟩,(R Z2908 u104 104)⟩,⟨⟨(R u91 Z555 91),Z4112,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1387 91),(R Z5869 u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2374,Z7428,Z2374,Z2374⟩,(R u121 Z3132 121)⟩,⟨⟨(R u71 Z764 71),(R (R Z4576 u36 36) u56 56),(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1538,Z6470,Z1538,Z1538⟩,⟨Z2541,Z7676,Z2541,Z2541⟩,Z3274⟩,⟨⟨Z989,(R Z4858 u8 8),Z989,Z989⟩,⟨Z1657,(R Z6624 u104 104),Z1657,Z1657⟩,⟨(R u37 Z2714 37),(R Z7808 u104 104),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3538⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3839,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1235,(R Z5472 u36 36),Z1235,Z1235⟩,⟨(R Z2220 u108 108),Z6881,(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u121 Z2940 121)⟩,⟨⟨Z634,Z4228,Z634,Z634⟩,⟨(R u91 Z1421 91),Z6018,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2406,Z7456,Z2406,Z2406⟩,Z3175⟩,⟨⟨(R Z799 u8 8),(R Z4660 u56 56),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1560 27),(R Z6503 u104 104),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2621,Z7703,Z2621,Z2621⟩,Z3300⟩,⟨⟨(R u82 Z1029 82),(R (R Z4900 u8 8) u56 56),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1817,Z6681,Z1817,Z1817⟩,⟨Z2781,Z7841,Z2781,Z2781⟩,Z3591⟩⟩,⟨⟨⟨(R u71 Z385 71),Z3881,(R u71 Z385 71),(R u71 Z385 71)⟩,⟨Z1253,Z5690,Z1253,Z1253⟩,⟨(R u37 Z2281 37),Z7338,(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u121 Z2974 121)⟩,⟨⟨Z674,(R Z4384 u36 36),Z674,Z674⟩,⟨(R u85 Z1481 85),Z6280,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2437,Z7479,Z2437,Z2437⟩,Z3201⟩,⟨⟨Z819,(R Z4733 u8 8),Z819,Z819⟩,⟨(R u91 Z1598 91),Z6532,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2662,Z7727,Z2662,Z2662⟩,Z3316⟩,⟨⟨(R u6 Z1109 6),(R Z5018 u36 36),(R u6 Z1109 6),(R u6 Z1109 6)⟩,⟨(R u101 Z1894 101),Z6777,(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2826,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3747,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u85 Z1175 85),(R Z5150 u36 36),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 (R u71 Z2000 71) 101),Z6830,(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,Z2858⟩,⟨⟨(R u74 (R Z509 u66 66) 74),(R Z4032 u8 8),(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u27 Z1363 27),(R Z5819 u56 56),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2353 u38 38),(R Z7374 u104 104),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3074⟩,⟨⟨Z724,Z4528,Z724,Z724⟩,⟨Z1519,Z6340,Z1519,Z1519⟩,⟨Z2465,Z7656,Z2465,Z2465⟩,Z3247⟩,⟨⟨(R u27 Z941 27),(R Z4806 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1645,(R Z6610 u104 104),Z1645,Z1645⟩,⟨Z2691,Z7790,Z2691,Z2691⟩,Z3462⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u36 36),Z3810,(R (R (R Z167 u2 2) u8 8) u36 36),(R (R (R Z167 u2 2) u8 8) u36 36)⟩,⟨Z1203,(R (R Z5378 u36 36) u56 56),Z1203,Z1203⟩,⟨(R u44 (R u34 Z2131 34) 44),(R Z6859 u104 104),(R u44 (R u34 Z2131 34) 44),(R u44 (R u34 Z2131 34) 44)⟩,(R u57 Z2915 57)⟩,⟨⟨(R u44 Z574 44),Z4148,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u91 Z1393 91),Z5910,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2378,Z7432,Z2378,Z2378⟩,(R u121 Z3142 121)⟩,⟨⟨Z773,Z4592,Z773,Z773⟩,⟨Z1542,Z6480,Z1542,Z1542⟩,⟨(R Z2563 u18 18),Z7680,(R Z2563 u18 18),(R Z2563 u18 18)⟩,Z3283⟩,⟨⟨(R Z1011 u18 18),(R (R (R Z4864 u8 8) u36 36) u56 56),(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6628 u104 104),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z7812 u104 104),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3550⟩⟩,⟨⟨⟨(R (R u6 (R (R Z272 u2 2) u5 5) 6) u38 38),Z3859,(R (R u6 (R (R Z272 u2 2) u5 5) 6) u38 38),(R (R u6 (R (R Z272 u2 2) u5 5) 6) u38 38)⟩,⟨Z1241,Z5493,Z1241,Z1241⟩,⟨(R u44 Z2226 44),Z7296,(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u121 Z2945 121)⟩,⟨⟨(R Z643 u5 5),Z4272,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1425 91),Z6234,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2418,Z7460,Z2418,Z2418⟩,Z3181⟩,⟨⟨Z805,(R Z4680 u56 56),Z805,Z805⟩,⟨(R u27 Z1570 27),Z6512,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2630,(R Z7708 u104 104),Z2630,Z2630⟩,Z3304⟩,⟨⟨Z1033,Z4910,Z1033,Z1033⟩,⟨(R (R Z1867 u98 98) u104 104),Z6702,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2792,Z7846,Z2792,Z2792⟩,Z3602⟩⟩,⟨⟨⟨Z406,Z3886,Z406,Z406⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5747 u56 56),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2304 101),Z7344,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z2978 121)⟩,⟨⟨Z681,Z4428,Z681,Z681⟩,⟨Z1496,Z6301,Z1496,Z1496⟩,⟨(R u44 Z2441 44),Z7483,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3205⟩,⟨⟨Z823,(R Z4748 u8 8),Z823,Z823⟩,⟨Z1620,(R Z6572 u104 104),Z1620,Z1620⟩,⟨Z2675,Z7731,Z2675,Z2675⟩,Z3339⟩,⟨⟨(R u85 (R u82 Z1122 82) 85),Z5029,(R u85 (R u82 Z1122 82) 85),(R u85 (R u82 Z1122 82) 85)⟩,⟨(R u101 Z1899 101),Z6784,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R Z2830 u56 56),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3753,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u71 Z1180 71),(R Z5174 u56 56),(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6835,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,Z2890⟩,⟨⟨(R u27 Z518 27),(R Z4048 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1378 91),(R Z5843 u56 56),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2365,Z7385,Z2365,Z2365⟩,(R Z3101 u108 108)⟩,⟨⟨(R Z749 u7 7),Z4544,(R Z749 u7 7),(R Z749 u7 7)⟩,⟨Z1525,Z6450,Z1525,Z1525⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z7661 u104 104),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,Z3262⟩,⟨⟨(R u27 Z956 27),(R Z4831 u8 8),(R u27 Z956 27),(R u27 Z956 27)⟩,⟨Z1649,(R Z6616 u104 104),Z1649,Z1649⟩,⟨Z2696,Z7794,Z2696,Z2696⟩,Z3472⟩⟩,⟨⟨⟨Z176,Z3816,Z176,Z176⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z5412 u56 56),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2170,Z6869,Z2170,Z2170⟩,(R u121 Z2930 121)⟩,⟨⟨(R u74 Z593 74),Z4164,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u27 Z1397 27),Z5982,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2382,Z7438,Z2382,Z2382⟩,Z3155⟩,⟨⟨Z781,Z4616,Z781,Z781⟩,⟨Z1549,Z6486,Z1549,Z1549⟩,⟨Z2578,Z7685,Z2578,Z2578⟩,Z3291⟩,⟨⟨(R u82 Z1018 82),(R Z4876 u8 8),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1765,Z6662,Z1765,Z1765⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z7816 u104 104),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3568⟩⟩,⟨⟨⟨(R u71 Z336 71),Z3866,(R u71 Z336 71),(R u71 Z336 71)⟩,⟨Z1245,Z5529,Z1245,Z1245⟩,⟨(R u44 Z2233 44),Z7302,(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u57 Z2950 57)⟩,⟨⟨Z660,Z4304,Z660,Z660⟩,⟨(R u91 Z1429 91),Z6249,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2429,(R Z7465 u104 104),Z2429,Z2429⟩,Z3192⟩,⟨⟨Z810,Z4700,Z810,Z810⟩,⟨(R u91 Z1584 91),Z6520,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2642,Z7718,Z2642,Z2642⟩,Z3308⟩,⟨⟨(R u85 Z1070 85),Z4959,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 Z1879 37),Z6767,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2801,Z7850,Z2801,Z2801⟩,Z3615⟩⟩,⟨⟨⟨(R u74 (R u65 Z441 65) 74),(R Z3984 u8 8),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5763 u36 36),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2313 101),Z7349,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u6 Z691 6),Z4460,(R u6 Z691 6),(R u6 Z691 6)⟩,⟨Z1504,Z6308,Z1504,Z1504⟩,⟨Z2445,Z7487,Z2445,Z2445⟩,Z3209⟩,⟨⟨Z827,(R Z4756 u8 8),Z827,Z827⟩,⟨Z1625,Z6592,Z1625,Z1625⟩,⟨Z2679,(R Z7772 u104 104),Z2679,Z2679⟩,Z3353⟩,⟨⟨(R u85 (R u82 Z1128 82) 85),(R Z5038 u56 56),(R u85 (R u82 Z1128 82) 85),(R u85 (R u82 Z1128 82) 85)⟩,⟨Z1958,Z6789,Z1958,Z1958⟩,Z2837,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3692,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u82 Z1139 82),Z5066,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u37 Z1970 37),Z6820,(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z2845⟩,⟨⟨(R u74 Z495 74),(R Z4004 u8 8),(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u74 Z1345 74),(R (R Z5779 u36 36) u56 56),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨Z2329,Z7364,Z2329,Z2329⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u74 Z704 74),Z4488,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1510,(R Z6320 u104 104),Z1510,Z1510⟩,⟨Z2450,Z7639,Z2450,Z2450⟩,Z3233⟩,⟨⟨(R u82 Z927 82),(R Z4761 u8 8),(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1631,Z6598,Z1631,Z1631⟩,⟨Z2684,Z7783,Z2684,Z2684⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3776,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 (R u71 Z1186 71) 85),Z5214,(R u85 (R u71 Z1186 71) 85),(R u85 (R u71 Z1186 71) 85)⟩,⟨(R u121 Z2093 121),Z6850,(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z2900⟩,⟨⟨(R u91 Z548 91),Z4092,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1383 91),(R Z5853 u56 56),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2371,Z7423,Z2371,Z2371⟩,(R u57 Z3111 57)⟩,⟨⟨(R u71 Z758 71),(R Z4564 u36 36),(R u71 Z758 71),(R u71 Z758 71)⟩,⟨Z1533,(R Z6463 u104 104),Z1533,Z1533⟩,⟨(R u121 Z2516 121),(R Z7666 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3268⟩,⟨⟨(R u91 Z980 91),(R (R Z4855 u8 8) u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1654,(R Z6621 u104 104),Z1654,Z1654⟩,⟨(R u37 Z2703 37),(R Z7805 u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3512⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3833,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1232,(R Z5468 u36 36),Z1232,Z1232⟩,⟨Z2214,Z6876,Z2214,Z2214⟩,(R u121 Z2935 121)⟩,⟨⟨(R Z616 u108 108),Z4212,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u27 Z1402 27),(R Z5998 u104 104),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2401,Z7443,Z2401,Z2401⟩,Z3172⟩,⟨⟨Z793,Z4648,Z793,Z793⟩,⟨(R u27 Z1554 27),Z6500,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2600,Z7700,Z2600,Z2600⟩,Z3297⟩,⟨⟨(R u82 Z1026 82),(R (R Z4890 u8 8) u56 56),(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨Z1801,Z6670,Z1801,Z1801⟩,⟨(R (R Z2774 u38 38) u56 56),Z7836,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3577⟩⟩,⟨⟨⟨(R u71 (R Z350 u69 69) 71),Z3876,(R u71 (R Z350 u69 69) 71),(R u71 (R Z350 u69 69) 71)⟩,⟨Z1250,(R Z5649 u56 56),Z1250,Z1250⟩,⟨(R u44 (R Z2248 u36 36) 44),Z7334,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,(R u57 Z2955 57)⟩,⟨⟨(R Z670 u69 69),(R Z4356 u56 56),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1470,Z6269,Z1470,Z1470⟩,⟨Z2434,Z7476,Z2434,Z2434⟩,Z3198⟩,⟨⟨Z816,Z4724,Z816,Z816⟩,⟨(R u91 Z1592 91),Z6525,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2649,Z7724,Z2649,Z2649⟩,Z3313⟩,⟨⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),Z5011,(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨(R u101 Z1890 101),Z6774,(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2806,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3742,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1170 u21 21),Z5141,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 (R u71 Z1997 71) 101),Z6826,(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,Z2855⟩,⟨⟨(R u74 Z504 74),(R Z4020 u8 8),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u82 (R u74 Z1350 74) 82),Z5789,(R u82 (R u74 Z1350 74) 82),(R u82 (R u74 Z1350 74) 82)⟩,⟨Z2345,(R Z7371 u104 104),Z2345,Z2345⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z713,(R Z4516 u36 36),Z713,Z713⟩,⟨Z1515,Z6329,Z1515,Z1515⟩,⟨(R u44 Z2454 44),(R Z7652 u104 104),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3240⟩,⟨⟨(R u82 (R (R Z934 u66 66) u81 81) 82),(R Z4776 u8 8),(R u82 (R (R Z934 u66 66) u81 81) 82),(R u82 (R (R Z934 u66 66) u81 81) 82)⟩,⟨Z1642,(R Z6607 u104 104),Z1642,Z1642⟩,⟨Z2688,Z7787,Z2688,Z2688⟩,Z3443⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),Z3789,(R (R (R Z163 u2 2) u8 8) u36 36),(R (R (R Z163 u2 2) u8 8) u36 36)⟩,⟨(R u71 Z1194 71),(R Z5269 u36 36),(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨Z2117,Z6855,Z2117,Z2117⟩,(R Z2909 u104 104)⟩,⟨⟨(R u91 Z557 91),Z4116,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1388 91),(R Z5870 u56 56),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2375,Z7429,Z2375,Z2375⟩,(R u121 Z3136 121)⟩,⟨⟨(R u71 Z765 71),(R Z4580 u36 36),(R u71 Z765 71),(R u71 Z765 71)⟩,⟨Z1539,Z6472,Z1539,Z1539⟩,⟨(R u34 Z2547 34),Z7677,(R u34 Z2547 34),(R u34 Z2547 34)⟩,Z3276⟩,⟨⟨Z995,(R (R Z4860 u8 8) u36 36),Z995,Z995⟩,⟨Z1658,(R Z6625 u104 104),Z1658,Z1658⟩,⟨(R u101 Z2729 101),(R Z7809 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3539⟩⟩,⟨⟨⟨(R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u38 38),Z3841,(R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u38 38),(R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u38 38)⟩,⟨Z1236,Z5481,Z1236,Z1236⟩,⟨(R Z2221 u108 108),Z6882,(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u121 Z2941 121)⟩,⟨⟨(R Z639 u5 5),Z4244,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1422 91),Z6022,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2407,Z7457,Z2407,Z2407⟩,Z3178⟩,⟨⟨(R Z801 u8 8),Z4664,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1564 27),(R Z6504 u104 104),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2623,Z7704,Z2623,Z2623⟩,Z3301⟩,⟨⟨(R u82 Z1030 82),(R Z4901 u8 8),(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨Z1854,Z6688,Z1854,Z1854⟩,⟨Z2784,Z7842,Z2784,Z2784⟩,Z3593⟩⟩,⟨⟨⟨(R u71 Z387 71),Z3882,(R u71 Z387 71),(R u71 Z387 71)⟩,⟨Z1254,(R (R Z5713 u36 36) u56 56),Z1254,Z1254⟩,⟨(R u37 Z2285 37),Z7340,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z2975 121)⟩,⟨⟨Z675,Z4396,Z675,Z675⟩,⟨(R u85 Z1482 85),Z6282,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2438,Z7480,Z2438,Z2438⟩,Z3202⟩,⟨⟨Z820,(R Z4740 u8 8),Z820,Z820⟩,⟨Z1606,(R Z6569 u104 104),Z1606,Z1606⟩,⟨(R (R Z2668 u36 36) u56 56),Z7728,(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,Z3317⟩,⟨⟨Z1110,Z5021,Z1110,Z1110⟩,⟨(R u101 Z1895 101),Z6778,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R Z2827 u56 56),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3749,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u85 Z1176 85),(R (R Z5153 u36 36) u56 56),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R Z6831 u104 104),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,Z2886⟩,⟨⟨(R u74 (R Z510 u66 66) 74),(R (R Z4036 u8 8) u56 56),(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u27 Z1367 27),Z5820,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R Z2354 u38 38),(R Z7375 u104 104),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3096⟩,⟨⟨Z728,Z4532,Z728,Z728⟩,⟨Z1520,Z6342,Z1520,Z1520⟩,⟨Z2471,Z7657,Z2471,Z2471⟩,Z3258⟩,⟨⟨(R u27 Z944 27),(R (R Z4809 u8 8) u56 56),(R u27 Z944 27),(R u27 Z944 27)⟩,⟨Z1646,(R Z6611 u104 104),Z1646,Z1646⟩,⟨Z2692,Z7791,Z2692,Z2692⟩,Z3463⟩⟩,⟨⟨⟨Z172,Z3811,Z172,Z172⟩,⟨Z1206,Z5401,Z1206,Z1206⟩,⟨(R u74 Z2150 74),(R Z6860 u104 104),(R u74 Z2150 74),(R u74 Z2150 74)⟩,(R u57 Z2918 57)⟩,⟨⟨(R u44 Z583 44),(R Z4152 u36 36),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1394,(R Z5922 u104 104),Z1394,Z1394⟩,⟨Z2379,Z7433,Z2379,Z2379⟩,(R u121 Z3143 121)⟩,⟨⟨Z777,Z4596,Z777,Z777⟩,⟨Z1545,Z6482,Z1545,Z1545⟩,⟨Z2568,Z7681,Z2568,Z2568⟩,(R Z3285 u56 56)⟩,⟨⟨(R Z1012 u18 18),(R (R Z4867 u8 8) u36 36),(R Z1012 u18 18),(R Z1012 u18 18)⟩,⟨(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38),Z6654,(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38),(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38)⟩,⟨(R u101 Z2738 101),(R Z7813 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3563⟩⟩,⟨⟨⟨(R u71 Z332 71),Z3860,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1242,(R Z5503 u56 56),Z1242,Z1242⟩,⟨(R u44 Z2227 44),Z7298,(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z2946⟩,⟨⟨(R Z644 u5 5),(R Z4276 u36 36),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u91 Z1426 91),Z6236,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2421,(R Z7462 u104 104),Z2421,Z2421⟩,Z3183⟩,⟨⟨Z807,Z4684,Z807,Z807⟩,⟨(R u27 Z1571 27),Z6513,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2632,(R Z7709 u104 104),Z2632,Z2632⟩,Z3305⟩,⟨⟨Z1034,(R Z4911 u36 36),Z1034,Z1034⟩,⟨(R (R Z1868 u98 98) u108 108),Z6704,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2794,Z7847,Z2794,Z2794⟩,Z3603⟩⟩,⟨⟨⟨(R u1 Z417 1),Z3891,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5748 u56 56),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2307 101),(R Z7345 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u6 Z685 6),(R Z4432 u36 36),(R u6 Z685 6),(R u6 Z685 6)⟩,⟨Z1500,Z6302,Z1500,Z1500⟩,⟨(R u44 Z2442 44),Z7484,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3206⟩,⟨⟨Z824,(R Z4749 u8 8),Z824,Z824⟩,⟨Z1621,Z6580,Z1621,Z1621⟩,⟨Z2676,Z7732,Z2676,Z2676⟩,Z3341⟩,⟨⟨(R u85 Z1123 85),Z5033,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u101 Z1901 101),(R Z6785 u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R Z2831 u56 56),Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3754,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1181,Z5177,Z1181,Z1181⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),Z6836,(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,Z2892⟩,⟨⟨(R u27 Z522 27),Z4064,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1379 91),Z5845,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2367,Z7386,Z2367,Z2367⟩,(R Z3102 u108 108)⟩,⟨⟨Z751,Z4548,Z751,Z751⟩,⟨Z1527,Z6452,Z1527,Z1527⟩,⟨(R Z2485 u104 104),(R Z7662 u104 104),(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3263⟩,⟨⟨(R u91 Z967 91),(R Z4838 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1650,(R Z6617 u104 104),Z1650,Z1650⟩,⟨Z2697,Z7795,Z2697,Z2697⟩,Z3473⟩⟩,⟨⟨⟨Z184,Z3821,Z184,Z184⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z5421 u36 36),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u44 Z2172 44),Z6871,(R u44 Z2172 44),(R u44 Z2172 44)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u74 Z602 74),Z4180,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u27 Z1398 27),Z5987,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2388,Z7439,Z2388,Z2388⟩,Z3158⟩,⟨⟨Z783,Z4624,Z783,Z783⟩,⟨Z1550,Z6488,Z1550,Z1550⟩,⟨(R u82 Z2580 82),Z7686,(R u82 Z2580 82),(R u82 Z2580 82)⟩,Z3292⟩,⟨⟨(R u82 Z1019 82),(R (R Z4885 u8 8) u56 56),(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R (R Z1786 u33 33) u36 36),Z6665,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z7817 u104 104),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3570⟩⟩,⟨⟨⟨(R u71 Z346 71),Z3868,(R u71 Z346 71),(R u71 Z346 71)⟩,⟨Z1246,(R Z5568 u56 56),Z1246,Z1246⟩,⟨(R u44 Z2235 44),Z7303,(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u57 Z2951 57)⟩,⟨⟨(R Z665 u69 69),Z4308,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1430 91),Z6252,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2430,(R Z7466 u104 104),Z2430,Z2430⟩,Z3193⟩,⟨⟨Z811,Z4704,Z811,Z811⟩,⟨(R u91 Z1585 91),Z6521,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2644,Z7720,Z2644,Z2644⟩,Z3309⟩,⟨⟨(R u85 Z1077 85),Z4972,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u37 Z1880 37),Z6768,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2802,Z7851,Z2802,Z2802⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z443 65),(R Z3988 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1307,(R Z5765 u36 36),Z1307,Z1307⟩,⟨(R u101 Z2316 101),Z7350,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z2998⟩,⟨⟨(R Z694 u10 10),Z4464,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1505,Z6316,Z1505,Z1505⟩,⟨(R u44 Z2446 44),Z7634,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3210⟩,⟨⟨Z828,(R Z4757 u8 8),Z828,Z828⟩,⟨Z1626,Z6593,Z1626,Z1626⟩,⟨Z2680,(R Z7773 u104 104),Z2680,Z2680⟩,Z3359⟩,⟨⟨(R u85 Z1130 85),Z5039,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u37 Z1959 37),Z6790,(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z2839,Z3670⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28546 ok28546)
