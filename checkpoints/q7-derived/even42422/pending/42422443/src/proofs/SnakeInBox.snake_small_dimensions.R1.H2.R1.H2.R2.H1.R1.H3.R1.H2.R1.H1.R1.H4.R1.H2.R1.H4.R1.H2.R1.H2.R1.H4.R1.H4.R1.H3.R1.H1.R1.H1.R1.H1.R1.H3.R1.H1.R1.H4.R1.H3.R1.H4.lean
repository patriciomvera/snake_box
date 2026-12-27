import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s18613 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8486258964412544385052) (lf 57349) (lf 57349)) (node (lf 68723839311931) (lf 12616957966) (lf 68723839311931) (lf 68723839311931)) (lf 131407277777123) (lf 3547567)) (node (node (lf 12349284502) (lf 8265006135112823734324) (lf 12349284502) (lf 12349284502)) (node (lf 125908377215173) (lf 108864805060676) (lf 125908377215173) (lf 125908377215173)) (lf 1144045712696983758) (lf 1008913529116033048)) (node (node (lf 8412526037914533249156) (lf 15570231400) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12544308438262509879364) (lf 1062958370958917674) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 1153058410315284664) (lf 878300894926897196)) (node (node (lf 532521) (lf 1044942872669356040) (lf 532521) (lf 532521)) (lf 69825498701855) (lf 70926889590849) (lf 136352865214584))) (node (node (node (lf 1335435) (lf 7822284264148849655836) (lf 1335435) (lf 1335435)) (node (lf 103916399665325) (lf 103358119886862) (lf 103916399665325) (lf 103916399665325)) (lf 8121032805) (lf 3490133)) (node (node (lf 1279072875734867994) (lf 9372081002112122585152) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 8486466157489704943750) (lf 130856648556636) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1007699) (lf 878307490923020316)) (node (node (lf 101166412513444) (lf 1112516664463523908) (lf 101166412513444) (lf 101166412513444)) (node (lf 9076798001593970114710) (lf 8560289157077627813956) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9372081034554964132026) (lf 963865987097739310)) (node (node (lf 417831) (lf 11006148620) (lf 417831) (lf 417831)) (lf 9371950412022486253726) (lf 141304224555201) (lf 1035945575126450262))) (node (node (node (lf 1006706695) (lf 1144024267790204968) (lf 1006706695) (lf 1006706695)) (node (lf 4362592315) (lf 1071977664975962126) (lf 4362592315) (lf 4362592315)) (lf 1049465172316979368) (lf 3391859)) (node (node (lf 1581215) (lf 9150548947436481200212) (lf 1581215) (lf 1581215)) (node (lf 1925339) (lf 8707908122574102265882) (lf 1925339) (lf 1925339)) (lf 8389599349) (lf 878294296917508126)) (node (node (lf 33538124898317) (lf 140746078388232) (lf 33538124898317) (lf 33538124898317)) (node (lf 14832853203) (lf 9445795942803289505896) (lf 14832853203) (lf 14832853203)) (lf 141304224653533) (lf 1116999922052169780)) (node (node (lf 9076653869361316282518) (lf 990882084149297164) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 6913040483) (lf 3195149) (lf 1135032463510175844))) (node (node (node (lf 1206988890263601156) (lf 963880282963492908) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 8657575997) (lf 140748495257636) (lf 8657575997) (lf 8657575997)) (lf 139104127639781) (lf 3408255)) (node (node (lf 55528357437477) (lf 129754385448968) (lf 55528357437477) (lf 55528357437477)) (node (lf 16040845519) (lf 9445615761434799013924) (lf 16040845519) (lf 16040845519)) (lf 16980549813) (lf 109964250382376)) (node (node (lf 3154468879) (lf 17180917768) (lf 3154468879) (lf 3154468879)) (lf 12839492374438441861148) (lf 141304358887615) (lf 1026926277485690944)) (node (node (lf 12416524441) (lf 1062957271447273484) (lf 12416524441) (lf 12416524441)) (lf 125909316706469) (lf 3309867) (lf 1117002668952191000)))) (node (node (node (node (lf 548871) (lf 6862963500321660567580) (lf 548871) (lf 548871)) (node (lf 33539064438813) (lf 14898937870) (lf 33539064438813) (lf 33539064438813)) (lf 131407143526599) (lf 3260741)) (node (node (lf 85232590957989897410068490) (lf 1144024268998164538) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1026930679425286276) (lf 129755526299716) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1144045712428351662) (lf 1116976279800709144)) (node (node (lf 6912598055) (lf 882803944261713956) (lf 6912598055) (lf 6912598055)) (node (lf 120960574963908) (lf 8781532987974186729532) (lf 120960574963908) (lf 120960574963908)) (lf 8523849851) (lf 109964250415148)) (node (node (lf 1532083) (lf 999907975236206600) (lf 1532083) (lf 1532083)) (lf 140202833862875) (lf 8658034785) (lf 1008922874092453972))) (node (node (node (lf 1597603) (lf 954873082634993692) (lf 1597603) (lf 1597603)) (node (lf 106115557138589) (lf 140746078633998) (lf 106115557138589) (lf 106115557138589)) (lf 136904835916005) (lf 3473761)) (node (node (lf 120958896808090) (lf 1117010368754810966) (lf 120958896808090) (lf 120958896808090)) (node (lf 15638012101) (lf 130856782774366) (lf 15638012101) (lf 15638012101)) (lf 2007267) (lf 954870333855924252)) (node (node (lf 127555698237604) (lf 1153029268759904324) (lf 127555698237604) (lf 127555698237604)) (node (lf 8120967255) (lf 8707908145663846449220) (lf 8120967255) (lf 8120967255)) (lf 114852675792889672658419772) (lf 1035935128356700206)) (node (node (lf 1515687) (lf 13288128524) (lf 1515687) (lf 1515687)) (lf 8657838173) (lf 9482770506747171569856) (lf 1026943869671735392))) (node (node (node (lf 13356032135) (lf 9298113868637915480104) (lf 13356032135) (lf 13356032135)) (node (lf 8523341871) (lf 107762474844186) (lf 8523341871) (lf 8523341871)) (lf 7315742763) (lf 3408249)) (node (node (lf 1581213) (lf 9371954913417183887446) (lf 1581213) (lf 1581213)) (node (lf 1695823) (lf 882795691481841700) (lf 1695823) (lf 1695823)) (lf 8389566565) (lf 1008913529518686238)) (node (node (lf 7315234853) (lf 140746078404616) (lf 7315234853) (lf 7315234853)) (lf 16846151899) (lf 139104664527037) (lf 878307492936286266)) (node (node (lf 3825639449) (lf 107756703268876) (lf 3825639449) (lf 3825639449)) (lf 1876069) (lf 3326221) (lf 1135033563021803622))) (node (node (node (lf 9961593105863866925062) (lf 8265096202707324796972) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1153027620231151800) (lf 15570108458) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 138554371817700) (lf 702645114081869848)) (node (node (lf 125905692565667) (lf 12012830732) (lf 125905692565667) (lf 125905692565667)) (node (lf 1728595) (lf 8191345250811324891172) (lf 1728595) (lf 1728595)) (lf 991351) (lf 1008898684836642856)) (node (node (lf 12752117926) (lf 1153011673150554120) (lf 12752117926) (lf 12752117926)) (lf 139103053766813) (lf 9445881521099734106334) (lf 1116999922857476160)) (node (node (lf 34638576050203) (lf 1062958370958917644) (lf 34638576050203) (lf 34638576050203)) (lf 128108474179749) (lf 3424565) (lf 9150539907251877609496)))) (node (node (node (node (lf 1138821) (lf 7084360458003596869660) (lf 1138821) (lf 1138821)) (node (lf 68723839311925) (lf 17180917774) (lf 68723839311925) (lf 68723839311925)) (lf 9076843046387410583718) (lf 3227975)) (node (node (lf 8043618172539944263818) (lf 1144024269400817728) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12027736550504384708614) (lf 122059079008326) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1056879) (lf 756690508633669660)) (node (node (lf 15503581351) (lf 107764152565802) (lf 15503581351) (lf 15503581351)) (node (lf 134155184283844) (lf 8191246189211708604484) (lf 134155184283844) (lf 134155184283844)) (lf 16980599019) (lf 1026927928967725100)) (node (node (lf 93091568025198314593337380) (lf 1062970465587003400) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 140202699612375) (lf 141304359002361) (lf 1035944475614822484))) (node (node (node (lf 2483101701) (lf 9150593952646429409308) (lf 2483101701) (lf 2483101701)) (node (lf 103915996946589) (lf 1071960072789655566) (lf 103915996946589) (lf 103915996946589)) (lf 136904835915945) (lf 3424613)) (node (node (lf 14966579355) (lf 1035953272043389028) (lf 14966579355) (lf 14966579355)) (node (lf 876635) (lf 140753058660456) (lf 876635) (lf 876635)) (lf 2023635) (lf 1026906486276390940)) (node (node (lf 90068884532266470469812234) (lf 84664140267528) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 6510256153) (lf 8781641079862801956934) (lf 6510256153) (lf 6510256153)) (lf 141304224768237) (lf 878304193998700596)) (node (node (lf 1466535) (lf 15838576652) (lf 1466535) (lf 1466535)) (lf 15101321437) (lf 3252619) (lf 1117015865977405536))) (node (node (node (lf 1188972293469052934) (lf 9150593959243499175976) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 17114341567) (lf 140747824168986) (lf 17114341567) (lf 17114341567)) (lf 16846266603) (lf 3187075)) (node (node (lf 1843353) (lf 12012584968) (lf 1843353) (lf 1843353)) (node (lf 7449862223) (lf 1062939679261016100) (lf 7449862223) (lf 7449862223)) (lf 7852564533) (lf 774711504212951080)) (node (node (lf 33538124849165) (lf 12616957960) (lf 33538124849165) (lf 33538124849165)) (lf 9224371956933029675162) (lf 9335178535360133824700) (lf 1035935129162006586)) (node (node (lf 8120639529) (lf 127550328487948) (lf 8120639529) (lf 8120639529)) (lf 107598678076773038304280644) (lf 3260687) (lf 1144050657881211000))) (node (node (node (lf 2080579607) (lf 9372062976718496792620) (lf 2080579607) (lf 2080579607)) (node (lf 1614019) (lf 107764756545596) (lf 1614019) (lf 1614019)) (lf 138554371768492) (lf 837753102903230488)) (node (node (lf 125905424130181) (lf 107764152565774) (lf 125905424130181) (lf 125905424130181)) (node (lf 14698602707) (lf 1062952873400696874) (lf 14698602707) (lf 14698602707)) (lf 2089207) (lf 1035935127954047016)) (node (node (lf 3154485289) (lf 122052099260424) (lf 3154485289) (lf 3154485289)) (lf 1135030266232520916) (lf 2105473) (lf 116561655914580)) (node (node (lf 1126004373065261234) (lf 1044957166320730124) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 134705543946405) (lf 3359035) (lf 7822131141761518780444)))) (node (node (node (node (lf 1138823) (lf 9150422815860589019164) (lf 1138823) (lf 1138823)) (node (lf 33538661785629) (lf 1044919782924828686) (lf 33538661785629) (lf 33538661785629)) (lf 7047274597) (lf 3195211)) (node (node (lf 33537051025421) (lf 9298167925027583557696) (lf 33537051025421) (lf 33537051025421)) (node (lf 127008023109831) (lf 140750776959046) (lf 127008023109831) (lf 127008023109831)) (lf 1056873) (lf 878300893853155356)) (node (node (lf 7046766629) (lf 891820490371940420) (lf 7046766629) (lf 7046766629)) (node (lf 1108007568553951430) (lf 9445624786226239815748) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 17114816731) (lf 1144021519279570988)) (node (node (lf 9002857885867424759972) (lf 1153049056546455560) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 8265145767599913156766) (lf 141304358969537) (lf 1135023667417153620))) (node (node (node (lf 4630814725) (lf 7822284270745919422504) (lf 4630814725) (lf 4630814725)) (node (lf 7084401006900703232156) (lf 1044943972181000206) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 128108474212521) (lf 3424615)) (node (node (lf 12953313437) (lf 1144040762612105318) (lf 12953313437) (lf 12953313437)) (node (lf 1925327) (lf 8191237158922709663770) (lf 1925327) (lf 1925327)) (lf 1859795) (lf 1116999920441557020)) (node (node (lf 3020251149) (lf 108856348868616) (lf 3020251149) (lf 3020251149)) (node (lf 6376104027) (lf 9445777909713082318918) (lf 6376104027) (lf 6376104027)) (lf 139105067180221) (lf 963877534721294388)) (node (node (lf 2023615) (lf 1153006175592333324) (lf 2023615) (lf 2023615)) (lf 17248821469) (lf 3211529) (lf 1035953271707844708))) (node (node (node (lf 221195) (lf 7084360466799689891884) (lf 221195) (lf 221195)) (node (lf 12819226783) (lf 120957285662756) (lf 12819226783) (lf 12819226783)) (lf 1941613) (lf 3441021)) (node (node (lf 11208532131) (lf 12012830728) (lf 11208532131) (lf 11208532131)) (node (lf 1827023) (lf 7305793448880598712356) (lf 1827023) (lf 1827023)) (lf 16712114389) (lf 878300894658461736)) (node (node (lf 12617883812) (lf 14898937864) (lf 12617883812) (lf 12617883812)) (lf 68725987057693) (lf 115457138711704186634616894) (lf 954870336271843392)) (node (node (lf 12416622745) (lf 891816085010481164) (lf 12416622745) (lf 12416622745)) (lf 130307766132963) (lf 3490077) (lf 8264916047727113371672))) (node (node (node (lf 14429642887) (lf 1144024268192858158) (lf 14429642887) (lf 14429642887)) (node (lf 1613893) (lf 127555966140476) (lf 1613893) (lf 1613893)) (lf 7449927727) (lf 954846693215076376)) (node (node (lf 125906229436549) (lf 16577495108) (lf 125906229436549) (lf 125906229436549)) (node (lf 1744981) (lf 999906875724562474) (lf 1744981) (lf 1744981)) (lf 113643749955258445950943288) (lf 1144021519011135528)) (node (node (lf 532527) (lf 1044938474622779400) (lf 532527) (lf 532527)) (lf 1135030266232471708) (lf 8658083937) (lf 125357748478052)) (node (node (lf 1548349) (lf 1153051255569743884) (lf 1548349) (lf 1548349)) (lf 9003074083391570215076) (lf 3375425) (lf 900812294920142876))))) (node (node (node (node (node (lf 286725) (lf 9150341751067296202780) (lf 286725) (lf 286725)) (node (lf 33539064504365) (lf 13153894414) (lf 33539064504365) (lf 33539064504365)) (lf 131407277777095) (lf 3178821)) (node (node (lf 32437673631771) (lf 1144024268595511348) (lf 32437673631771) (lf 32437673631771)) (node (lf 125907571875973) (lf 120959433146436) (lf 125907571875973) (lf 125907571875973)) (lf 1144045712696983726) (lf 1026904287253135384)) (node (node (lf 8412526040113556504708) (lf 16577790056) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 121510330785989) (lf 1044956066809085994) (lf 121510330785989) (lf 121510330785989)) (lf 1121531563521933496) (lf 878304193461829676)) (node (node (lf 434227) (lf 1062957271447273480) (lf 434227) (lf 434227)) (lf 69825364418591) (lf 8658067553) (lf 138551888470140))) (node (node (node (lf 1597579) (lf 8265006121918684200988) (lf 1597579) (lf 1597579)) (node (lf 139100906021037) (lf 107756703268878) (lf 139100906021037) (lf 139100906021037)) (lf 7047258153) (lf 3277149)) (node (node (lf 12684861595) (lf 1117009269243183188) (lf 12684861595) (lf 12684861595)) (node (lf 13490512069) (lf 140752253354076) (lf 13490512069) (lf 13490512069)) (lf 111830139851395718072385586) (lf 109961632899100)) (node (node (lf 1044936279962468516) (lf 1062957276212330564) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 6510272597) (lf 8707863109667572662340) (lf 6510272597) (lf 6510272597)) (lf 2072701) (lf 1008901983371526190)) (node (node (lf 93696104730989123072213014) (lf 344076) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 1843297) (lf 141303956119745) (lf 1117010368419266646))) (node (node (node (lf 4764803079) (lf 7896161319033439420456) (lf 4764803079) (lf 4764803079)) (node (lf 4362592287) (lf 1153052355081388046) (lf 4362592287) (lf 4362592287)) (lf 1117020815994978472) (lf 3424627)) (node (node (lf 1843359) (lf 9150593983432754987092) (lf 1843359) (lf 1843359)) (node (lf 1794187) (lf 9445777885523826507802) (lf 1794187) (lf 1794187)) (lf 8121131109) (lf 878307491057238046)) (node (node (lf 59926403964941) (lf 114696) (lf 59926403964941) (lf 59926403964941)) (lf 16846135515) (lf 141304224653501) (lf 1135014320561684532)) (node (node (lf 1515577) (lf 999889283538255884) (lf 1515577) (lf 1515577)) (lf 15504023779) (lf 3244301) (lf 1144039659006836836))) (node (node (node (lf 1206988891270258698) (lf 1035937877001551916) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 11806492703664705601592) (lf 13153894442) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 130307900350637) (lf 3441023)) (node (node (lf 55528894308389) (lf 140749501890568) (lf 55528894308389) (lf 55528894308389)) (node (lf 1695945) (lf 8117459195324550135844) (lf 1695945) (lf 1695945)) (lf 16443547861) (lf 954855489308098600)) (node (node (lf 7449468971) (lf 90162772344840) (lf 7449468971) (lf 7449468971)) (lf 12839492372788973043740) (lf 141304358756543) (lf 1026927930309902400)) (node (node (lf 16711622825) (lf 990900775847247884) (lf 16711622825) (lf 16711622825)) (lf 134706081112293) (lf 3326251) (lf 1144024266716463128)))) (node (node (node (node (lf 286739) (lf 7084324429206577840156) (lf 286739) (lf 286739)) (node (lf 68723570860061) (lf 15570108430) (lf 68723570860061) (lf 68723570860061)) (lf 131407143297191) (lf 3342661)) (node (node (lf 120407060603027) (lf 9298167921729048674362) (lf 120407060603027) (lf 120407060603027)) (node (lf 1026937276495052932) (lf 130855037943876) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 7449976937) (lf 1116999920173121560)) (node (node (lf 11745435815) (lf 1112496871106445348) (lf 11745435815) (lf 11745435815)) (node (lf 134155184283858) (lf 8560181066288524214332) (lf 134155184283858) (lf 134155184283858)) (lf 8389615675) (lf 954870334929666092)) (node (node (lf 1466531) (lf 1062958370958917640) (lf 1466531) (lf 1466531)) (lf 140202833862871) (lf 8658034753) (lf 1008922877850550356))) (node (node (node (lf 7158066364012550996100) (lf 963880281889751068) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 139101174472885) (lf 882808885621522446) (lf 139101174472885) (lf 139101174472885)) (lf 128108608659657) (lf 3514795)) (node (node (lf 1302559) (lf 1144031966519083094) (lf 1302559) (lf 1302559)) (node (lf 127556839325892) (lf 140752387571806) (lf 127556839325892) (lf 127556839325892)) (lf 2007251) (lf 963856091493089308)) (node (node (lf 90067113590792198824411146) (lf 1153057307447263300) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6510272537) (lf 8781713136357328388164) (lf 6510272537) (lf 6510272537)) (lf 114852675792889672658288700) (lf 1116999921649516590)) (node (node (lf 1515671) (lf 14764703756) (lf 1515671) (lf 1515671)) (lf 1585337444088922204) (lf 1157564759124213952) (lf 1026943873429831776))) (node (node (node (lf 108862792450183) (lf 8265105207707556298792) (lf 108862792450183) (lf 108862792450183)) (node (lf 12953575611) (lf 108861986488346) (lf 12953575611) (lf 12953575611)) (lf 7449960491) (lf 3424633)) (node (node (lf 1843357) (lf 9298276029010826690656) (lf 1843357) (lf 1843357)) (node (lf 6375989319) (lf 891802890870800420) (lf 6375989319) (lf 6375989319)) (lf 8389566549) (lf 1026907585788018718)) (node (node (lf 4094009357) (lf 10334978056) (lf 4094009357) (lf 4094009357)) (lf 14967070875) (lf 139104127525053) (lf 109964250529850)) (node (node (lf 8120639541) (lf 108856349114380) (lf 8120639541) (lf 8120639541)) (lf 59930162520133) (lf 3162383) (lf 1144040762276560998))) (node (node (node (lf 9961593105864873598986) (lf 9150539918246993887276) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1597507) (lf 15838576682) (lf 1597507) (lf 1597507)) (lf 130307833233580) (lf 878287699444989976)) (node (node (lf 99517413531813) (lf 16576233484) (lf 99517413531813) (lf 99517413531813)) (node (lf 5839167571) (lf 8707854084876131860516) (lf 5839167571) (lf 5839167571)) (lf 1040503) (lf 1008913530189774888)) (node (node (lf 15973343398) (lf 107756703268872) (lf 15973343398) (lf 15973343398)) (lf 139103322218709) (lf 9445881521099734106302) (lf 1135012668542779456)) (node (node (lf 67623924883483) (lf 1153030364848504844) (lf 67623924883483) (lf 67623924883483)) (lf 134706081079493) (lf 3506485) (lf 8265105198911463276568)))) (node (node (node (node (lf 1204357) (lf 9297969746852769595420) (lf 1204357) (lf 1204357)) (node (lf 35738221912093) (lf 84665214124046) (lf 35738221912093) (lf 35738221912093)) (lf 9076870068535266164902) (lf 3260743)) (node (node (lf 8043618171440365453450) (lf 8265096213702441074752) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 127008023060679) (lf 127556637229126) (lf 127008023060679) (lf 127008023060679)) (lf 8657936489) (lf 878294296783290396)) (node (node (lf 1384489) (lf 135802839924778) (lf 1384489) (lf 1384489)) (node (lf 1761367) (lf 8560181070686570725444) (lf 1761367) (lf 1761367)) (lf 16980599003) (lf 1035935128222482476)) (node (node (lf 11363716799950966136882) (lf 1153042459476590600) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 122610245099679) (lf 141304359002337) (lf 1117009265149542484))) (node (node (node (lf 4630585349) (lf 9150611967044938924060) (lf 4630585349) (lf 4630585349)) (node (lf 139100905971885) (lf 990899676335603726) (lf 139100905971885) (lf 139100905971885)) (lf 128108608430249) (lf 3539301)) (node (node (lf 14966579351) (lf 1117018065336205412) (lf 14966579351) (lf 14966579351)) (node (lf 12175328519692063621130) (lf 130857722298476) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 2056419) (lf 1026927927893983260)) (node (node (lf 1417261) (lf 90162369495048) (lf 1417261) (lf 1417261)) (node (lf 8120868889) (lf 8560289158177139441734) (lf 8120868889) (lf 8120868889)) (lf 141304224768221) (lf 878307492533633076)) (node (node (lf 1466519) (lf 15972810764) (lf 1466519) (lf 1466519)) (lf 17248821471) (lf 3318163) (lf 1135030260728823904))) (node (node (node (lf 1188972293469052932) (lf 9298167911833444024360) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 12819325103) (lf 11006197796) (lf 12819325103) (lf 12819325103)) (lf 16040943843) (lf 3219847)) (node (node (lf 1843393) (lf 16575987720) (lf 1843393) (lf 1843393)) (node (lf 6375989263) (lf 7231970443788607258660) (lf 6375989263) (lf 6375989263)) (lf 7852433461) (lf 878296496611885096)) (node (node (lf 59926403915789) (lf 13153894408) (lf 59926403915789) (lf 59926403915789)) (lf 1810525) (lf 2089087) (lf 1116999922454822970)) (node (node (lf 8120639513) (lf 129749620178956) (lf 8120639513) (lf 8120639513)) (lf 107598678076773038304280612) (lf 3326223) (lf 1144052856904466556))) (node (node (node (lf 14429659287) (lf 7822284274044454305838) (lf 14429659287) (lf 14429659287)) (node (lf 1630403) (lf 108864268189756) (lf 1630403) (lf 1630403)) (lf 1957999) (lf 864774700667502616)) (node (node (lf 99517413499013) (lf 1466410) (lf 99517413499013) (lf 99517413499013)) (node (lf 14430134419) (lf 1071960072789655594) (lf 14430134419) (lf 14430134419)) (lf 2023655) (lf 1116985075893731368)) (node (node (lf 385069) (lf 127550328487944) (lf 385069) (lf 385069)) (lf 1008927827197329564) (lf 8658083965) (lf 117661167083606)) (node (node (lf 9224227824150620029082) (lf 1062971565098647564) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 9003074085041039229124) (lf 3391803) (lf 9150296715071022415900)))) (node (node (node (node (lf 1335431) (lf 9297996768450533867548) (lf 1335431) (lf 1335431)) (node (lf 68723570810909) (lf 1071941381091704846) (lf 68723570810909) (lf 68723570810909)) (lf 57731273498665) (lf 3244363)) (node (node (lf 51129237069837) (lf 9371954901322555981888) (lf 51129237069837) (lf 51129237069837)) (node (lf 8486466157489772093634) (lf 122060555403356) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 1657395038999380072) (lf 837755301926486044)) (node (node (lf 57727112224777) (lf 999906881429028932) (lf 57727112224777) (lf 57727112224777)) (node (lf 1108007568553951382) (lf 8191345268403510935620) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 17114816699) (lf 878300895061114926)) (node (node (lf 1098981675520925874) (lf 114700) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 9371954918371161194654) (lf 141304358772929) (lf 1008923977362178134))) (node (node (node (lf 13221798021) (lf 1026930677478359080) (lf 13221798021) (lf 13221798021)) (node (lf 9298023808194401697948) (lf 1071965570347876366) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 136904835670185) (lf 3285391)) (node (node (lf 1302681) (lf 1144050658216755320) (lf 1302681) (lf 1302681)) (node (lf 1695883) (lf 8560172040397571784730) (lf 1695883) (lf 1695883)) (lf 1728691) (lf 1134992877333479452)) (node (node (lf 7315234859) (lf 120952453169160) (lf 7315234859) (lf 7315234859)) (node (lf 6241869851) (lf 8707863122861712195676) (lf 6241869851) (lf 6241869851)) (lf 141304224719085) (lf 1026919680415924276)) (node (node (lf 1368215) (lf 90162772344844) (lf 1368215) (lf 1368215)) (lf 1843421) (lf 3227913) (lf 1117018061242564708))) (node (node (node (lf 352267) (lf 7084387488397454164012) (lf 352267) (lf 352267)) (node (lf 17114325167) (lf 122056797306916) (lf 17114325167) (lf 17114325167)) (lf 8389501029) (lf 3539325)) (node (node (lf 15235063971) (lf 103366105989128) (lf 15235063971) (lf 15235063971)) (node (lf 1958095) (lf 8117450188125295378468) (lf 1958095) (lf 1958095)) (lf 16712114357) (lf 878304193193394216)) (node (node (lf 15839109284) (lf 15570108424) (lf 15839109284) (lf 15839109284)) (lf 68725718556701) (lf 141304358985967) (lf 963877535526600768)) (node (node (lf 16711622837) (lf 1044938474622779404) (lf 16711622837) (lf 16711622837)) (lf 128108474425509) (lf 3490079) (lf 9150359763266782461976))) (node (node (node (lf 1253401) (lf 8265096203806836424750) (lf 1253401) (lf 1253401)) (node (lf 1459212463387459588) (lf 129754989428796) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 8523735087) (lf 954870333587488792)) (node (node (lf 6641602578041397330052) (lf 14765416540) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5704933445) (lf 1044942872669356074) (lf 5704933445) (lf 5704933445)) (lf 141303956283625) (lf 783720902490964012)) (node (node (lf 4362444841) (lf 891820483057057800) (lf 4362444841) (lf 4362444841)) (lf 1826911) (lf 8658083905) (lf 125357748936804)) (node (node (lf 35738222026805) (lf 10334978062) (lf 35738222026805) (lf 35738222026805)) (lf 1892455) (lf 3408193) (lf 7822176177757792567324))))) (node (node (node (node (node (lf 548869) (lf 9297915703657241051164) (lf 548869) (lf 548869)) (node (lf 33539064504349) (lf 13288128526) (lf 33539064504349) (lf 33539064504349)) (lf 131407277777063) (lf 3195205)) (node (node (lf 50031738724379) (lf 9298167918430513791028) (lf 50031738724379) (lf 50031738724379)) (node (lf 1026937276696404162) (lf 122058944790596) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 1076488969238724782) (lf 1026927927625547800)) (node (node (lf 8412526040113757855876) (lf 1153057304628690970) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 134705007206597) (lf 1044957166320730154) (lf 134705007206597) (lf 134705007206597)) (lf 1153058410315186360) (lf 864785695783780396)) (node (node (lf 483379) (lf 1153029265336860680) (lf 483379) (lf 483379)) (lf 105785658228184424664186958) (lf 8658067521) (lf 139651400097918))) (node (node (node (lf 1335443) (lf 9150449837458353291292) (lf 1335443) (lf 1335443)) (node (lf 139100906021021) (lf 120952453414926) (lf 139100906021021) (lf 139100906021021)) (lf 66527500738601) (lf 3342685)) (node (node (lf 14832345243) (lf 1144030867007455316) (lf 14832345243) (lf 14832345243)) (node (lf 128106595147973) (lf 127558247841886) (lf 128106595147973) (lf 128106595147973)) (lf 2023669) (lf 109964250284060)) (node (node (lf 127554691580068) (lf 1071964475467087940) (lf 127554691580068) (lf 127554691580068)) (node (lf 8120885333) (lf 8781650085962545086532) (lf 8120885333) (lf 8120885333)) (lf 68726792364093) (lf 1026916381881040942)) (node (node (lf 1515699) (lf 12616957964) (lf 1515699) (lf 1515699)) (lf 6510338141) (lf 1157564759124410592) (lf 1135024766928781398))) (node (node (node (lf 4764852231) (lf 8265096200508301541416) (lf 4764852231) (lf 4764852231)) (node (lf 8523358271) (lf 10335109146) (lf 8523358271) (lf 8523358271)) (lf 1925227) (lf 3252619)) (node (node (lf 1286297) (lf 9372062998708729348180) (lf 1286297) (lf 1286297)) (node (lf 1925259) (lf 9445795899922336022554) (lf 1925259) (lf 1925259)) (lf 8121131093) (lf 109964250300446)) (node (node (lf 4094009381) (lf 120952453185544) (lf 4094009381) (lf 4094009381)) (lf 14832853147) (lf 141304224522429) (lf 1144021519816441908)) (node (node (lf 4362543157) (lf 1062939679260966924) (lf 4362543157) (lf 4362543157)) (lf 15504007331) (lf 3260685) (lf 1144039662764933220))) (node (node (node (lf 9887652997285959254020) (lf 1117002670294368300) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12953575613) (lf 13288128554) (lf 12953575613) (lf 12953575613)) (lf 139104127639725) (lf 3473791)) (node (node (lf 55528894341157) (lf 1466380) (lf 55528894341157) (lf 55528894341157)) (node (lf 1843401) (lf 8191246171619522560036) (lf 1843401) (lf 1843401)) (lf 16443547829) (lf 954870334661230632)) (node (node (lf 7449468943) (lf 846766893925957640) (lf 7449468943) (lf 7449468943)) (lf 139103322218715) (lf 140204578824415) (lf 1035935129564659776)) (node (node (lf 1531963) (lf 999907975236206604) (lf 1531963) (lf 1531963)) (lf 130307766132933) (lf 3375413) (lf 7896161310237346398232)))) (node (node (node (node (lf 548899) (lf 7084333436405832597532) (lf 548899) (lf 548899)) (node (lf 35738221977645) (lf 15838576654) (lf 35738221977645) (lf 35738221977645)) (lf 9076870068535266394310) (lf 3162439)) (node (node (lf 6862900449933387776138) (lf 954873085050912832) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12027664488512300269574) (lf 140750642741316) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 909421) (lf 1134990678310223896)) (node (node (lf 15503532199) (lf 1062947929356861476) (lf 15503532199) (lf 15503532199)) (node (lf 134154714497220) (lf 8560280145480326545468) (lf 134154714497220) (lf 134154714497220)) (lf 8523833403) (lf 1008913530458210348)) (node (node (lf 1466515) (lf 1153030364848504840) (lf 1466515) (lf 1466515)) (lf 123710025162911) (lf 70926620958785) (lf 1026937272601968724))) (node (node (node (lf 1089541) (lf 1117002669220626460) (lf 1089541) (lf 1089541)) (node (lf 106115557073053) (lf 990895278289027086) (lf 106115557073053) (lf 106115557073053)) (lf 128108608659625) (lf 3375461)) (node (node (lf 52228882915343) (lf 1117015866312949856) (lf 52228882915343) (lf 52228882915343)) (node (lf 876623) (lf 129757942218856) (lf 876623) (lf 876623)) (lf 2007219) (lf 1008892087766876188)) (node (node (lf 90068884478223274941366282) (lf 1062970470351863900) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8120885273) (lf 8560280150977884684358) (lf 8120885273) (lf 8120885273)) (lf 114852675792889672121417788) (lf 1135014320159031342)) (node (node (lf 2023609) (lf 14898937868) (lf 2023609) (lf 2023609)) (lf 15101321437) (lf 1157564758855778496) (lf 1035951072684589152))) (node (node (node (lf 1188963496369373188) (lf 9150548923247225389096) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 12953575599) (lf 120956614574106) (lf 12953575599) (lf 12953575599)) (lf 16040960235) (lf 3449251)) (node (node (lf 15101075613) (lf 9372063005305799114848) (lf 15101075613) (lf 15101075613)) (node (lf 7449731143) (lf 990882084149346340) (lf 7449731143) (lf 7449731143)) (lf 8389566517) (lf 1116999920575774750)) (node (node (lf 7315365933) (lf 11006148616) (lf 7315365933) (lf 7315365933)) (lf 14698569883) (lf 9445872513900345131196) (lf 1008913531397734458)) (node (node (lf 4362543129) (lf 120952453414924) (lf 4362543129) (lf 4362543129)) (lf 59930430971973) (lf 3211535) (lf 1135043454868357240))) (node (node (node (lf 14161240211) (lf 9150593961442522431532) (lf 14161240211) (lf 14161240211)) (node (lf 565315) (lf 15972810794) (lf 565315) (lf 565315)) (lf 138554371817644) (lf 878296495538143256)) (node (node (lf 125905692598437) (lf 103366105989132) (lf 125905692598437) (lf 125905692598437)) (node (lf 14430150867) (lf 9445723847825856102436) (lf 14430150867) (lf 14430150867)) (lf 974951) (lf 1026913083346157608)) (node (node (lf 15973466287) (lf 108856349114376) (lf 15973466287) (lf 15973466287)) (lf 139103322218653) (lf 9445881521099733975230) (lf 1135014321366990912)) (node (node (lf 94905178124558541550665754) (lf 1044956066809085964) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 134706081079461) (lf 3522869) (lf 9150548914451132366872)))) (node (node (node (node (lf 1335429) (lf 7084387479601361141788) (lf 1335429) (lf 1335429)) (node (lf 68723839311917) (lf 882790193923571726) (lf 68723839311917) (lf 68723839311917)) (lf 9076870067985174806694) (lf 3342663)) (node (node (lf 8043618172539877081226) (lf 9150539929242110165056) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 118210990497927) (lf 129755660517446) (lf 118210990497927) (lf 118210990497927)) (lf 893033) (lf 878296495806578716)) (node (node (lf 2751782921) (lf 882808893070671932) (lf 2751782921) (lf 2751782921)) (node (lf 6376054855) (lf 8707755023276515573828) (lf 6376054855) (lf 6376054855)) (lf 16980598971) (lf 1116999921515298860)) (node (node (lf 11363716797751741530148) (lf 1044957166320730120) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 140202699579551) (lf 141304359002305) (lf 1117009268907638868))) (node (node (node (lf 2483134469) (lf 9150620974244193681436) (lf 2483134469) (lf 2483134469)) (node (lf 139100905971869) (lf 1071964470836232206) (lf 139100905971869) (lf 139100905971869)) (lf 136904835899593) (lf 3359079)) (node (node (lf 14966841503) (lf 1144039663100477540) (lf 14966841503) (lf 14966841503)) (node (lf 1695939) (lf 140753327095916) (lf 1695939) (lf 1695939)) (lf 2056403) (lf 1035935127148740636)) (node (node (lf 3020251173) (lf 2818670600) (lf 3020251173) (lf 3020251173)) (node (lf 8120967193) (lf 9445732873716808532038) (lf 8120967193) (lf 8120967193)) (lf 141304224768189) (lf 109964250480692)) (node (node (lf 1564839) (lf 17180917772) (lf 1564839) (lf 1564839)) (lf 1843423) (lf 3547567) (lf 1135030264486920288))) (node (node (node (lf 106507) (lf 900815594528817196) (lf 106507) (lf 106507)) (node (lf 12819325087) (lf 107763145932836) (lf 12819325087) (lf 12819325087)) (lf 16846282987) (lf 3391869)) (node (node (lf 1008911880251736216) (lf 1466376) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 7449731087) (lf 7305757420083579682852) (lf 7449731087) (lf 7449731087)) (lf 16980582645) (lf 783718703467708456)) (node (node (lf 59927477723149) (lf 13288128520) (lf 59927477723149) (lf 59927477723149)) (lf 68725987057749) (lf 70927023726687) (lf 1144021520219095098)) (node (node (lf 12953526453) (lf 140746078633996) (lf 12953526453) (lf 12953526453)) (lf 107598382910851810972958756) (lf 3162395) (lf 5829873772398985314328))) (node (node (node (lf 14429642899) (lf 954873083842953262) (lf 14429642899) (lf 14429642899)) (node (lf 1728707) (lf 120958896275516) (lf 1728707) (lf 1728707)) (lf 8523735147) (lf 878307490654584856)) (node (node (lf 125906229502117) (lf 16577429564) (lf 125906229502117) (lf 125906229502117)) (node (lf 14698569875) (lf 891820483057057834) (lf 14698569875) (lf 14698569875)) (lf 2023639) (lf 1116999921246863400)) (node (node (lf 4362461225) (lf 129749620178952) (lf 4362461225) (lf 4362461225)) (lf 1135030266232520860) (lf 8658083961) (lf 117661167542358)) (node (node (lf 1126003273486450842) (lf 1153043558988234764) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 9003074085041039229092) (lf 3506491) (lf 6420223628153316507676)))) (node (node (node (node (lf 1597575) (lf 9371783744745506291740) (lf 1597575) (lf 1597575)) (node (lf 106115557187765) (lf 1153006175592333326) (lf 106115557187765) (lf 106115557187765)) (lf 8121032807) (lf 3260747)) (node (node (lf 51131384569883) (lf 9298276011418640646208) (lf 51131384569883) (lf 51131384569883)) (node (lf 7896134315035445444742) (lf 127558113624156) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1007733) (lf 878304192388087836)) (node (node (lf 7046766601) (lf 1112511166905303108) (lf 7046766601) (lf 7046766601)) (node (lf 1108003719927611542) (lf 8560280149878373056580) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 16846250171) (lf 878307492130979886)) (node (node (lf 1098979476296319140) (lf 140746078404620) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 9371954918371161129118) (lf 141304224751841) (lf 1026938372113596502))) (node (node (node (lf 13154680965) (lf 1035937876733116456) (lf 13154680965) (lf 13154680965)) (node (lf 9298023808194401632412) (lf 1044956066809085966) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 1117020816129425608) (lf 3457393)) (node (node (lf 12953313433) (lf 1144052857240010876) (lf 12953313433) (lf 12953313433)) (node (lf 1794243) (lf 8560181047596826542106) (lf 1794243) (lf 1794243)) (lf 9224480056518695862450) (lf 1135014318951071772)) (node (node (lf 33538124898341) (lf 122052099014664) (lf 33538124898341) (lf 33538124898341)) (node (lf 6376087579) (lf 8707908158857985982556) (lf 6376087579) (lf 6376087579)) (lf 141304224719069) (lf 1026927929504596020)) (node (node (lf 2023591) (lf 882795691481792524) (lf 2023591) (lf 2023591)) (lf 17248821469) (lf 3326217) (lf 1117018065000661092))) (node (node (node (lf 1269899) (lf 8264979109117012951084) (lf 1269899) (lf 1269899)) (node (lf 17114325151) (lf 127554355527716) (lf 17114325151) (lf 17114325151)) (lf 7315693613) (lf 3359103)) (node (node (lf 1351717) (lf 107764152565768) (lf 1351717) (lf 1351717)) (node (lf 14966972615) (lf 8191237164420267802660) (lf 14966972615) (lf 14966972615)) (lf 16980549861) (lf 864783496760524840)) (node (node (lf 15839232173) (lf 15838576648) (lf 15839232173) (lf 15839232173)) (lf 12839492374438441861204) (lf 141304358985951) (lf 1008911878976176192)) (node (node (lf 12953526441) (lf 990899676335603724) (lf 12953526441) (lf 12953526441)) (lf 130307497681093) (lf 3162411) (lf 963880281621315608))) (node (node (node (lf 1677910025) (lf 7084387492795500675124) (lf 1677910025) (lf 1677910025)) (node (lf 1459221259480481796) (lf 130854501072956) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 69826438291503) (lf 963877532842246168)) (node (node (lf 8412526040113757855906) (lf 16577691740) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 6241820741) (lf 1062957271447273514) (lf 6241820741) (lf 6241820741)) (lf 1153058410315284712) (lf 878297596391964716)) (node (node (lf 368681) (lf 990899676335603720) (lf 368681) (lf 368681)) (lf 69825498701911) (lf 8658067577) (lf 126457260564582)) (node (node (lf 35738222026797) (lf 11006148622) (lf 35738222026797) (lf 35738222026797)) (lf 61029942616135) (lf 3440961) (lf 8264898035527627112476))))) (node (node (node (node (node (lf 286727) (lf 6641602571436743295004) (lf 286727) (lf 286727)) (node (lf 68723570860085) (lf 14764703758) (lf 68723570860085) (lf 68723570860085)) (lf 128108608413863) (lf 3227973)) (node (node (lf 85232590957988797898440714) (lf 8265006138411358617658) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 954873085387358340) (lf 127556503011396) (lf 954873085387358340) (lf 954873085387358340)) (lf 1144045712696787118) (lf 1035935126880305176)) (node (node (lf 6912548903) (lf 846775147242684452) (lf 6912548903) (lf 6912548903)) (node (lf 1098999269653364932) (lf 8560172059089269456956) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 2056315) (lf 878307491996762156)) (node (node (lf 1482931) (lf 990900775847247880) (lf 1482931) (lf 1482931)) (lf 105784551419033653416149022) (lf 70926889394241) (lf 963886881576763476))) (node (node (node (lf 1597587) (lf 9298023790048298139676) (lf 1597587) (lf 1597587)) (node (lf 106115557138605) (lf 130849266024462) (lf 106115557138605) (lf 106115557138605)) (lf 8121032745) (lf 3277151)) (node (node (lf 14832607389) (lf 1008923977697722454) (lf 14832607389) (lf 14832607389)) (node (lf 15638012103) (lf 129757271130206) (lf 15638012103) (lf 15638012103)) (lf 2056437) (lf 954848892238331932)) (node (node (lf 127555698237606) (lf 1112519962998456388) (lf 127555698237606) (lf 127555698237606)) (node (lf 5839167513) (lf 9445732872617296904260) (lf 5839167513) (lf 5839167513)) (lf 114852675792889672658419804) (lf 1026927929101942830)) (node (node (lf 1564857) (lf 13153894412) (lf 1564857) (lf 1564857)) (lf 8657838175) (lf 1157564759124410560) (lf 1144031966183538774))) (node (node (node (lf 13355901063) (lf 9150539916047970631720) (lf 13355901063) (lf 13355901063)) (node (lf 4228341791) (lf 103364428267546) (lf 4228341791) (lf 4228341791)) (lf 7449976939) (lf 3375481)) (node (node (lf 12953297049) (lf 9150593984532266614870) (lf 12953297049) (lf 12953297049)) (node (lf 1053962173398139018) (lf 846766893926006820) (lf 1053962173398139018) (lf 1053962173398139018)) (lf 8121131061) (lf 963877533244899358)) (node (node (lf 3020201997) (lf 122052099031048) (lf 3020201997) (lf 3020201997)) (lf 14967070931) (lf 139104664527069) (lf 864793392365174842)) (node (node (lf 3825639465) (lf 1153011673150554124) (lf 3825639465) (lf 3825639465)) (lf 8634112179769926238370) (lf 3293453) (lf 1117019164512288870))) (node (node (node (lf 9961593097067773902854) (lf 1144024268058640428) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 17248559293) (lf 14764703786) (lf 17248559293) (lf 17248559293)) (lf 139104127590573) (lf 3539327)) (node (node (lf 99517413499043) (lf 2023436) (lf 99517413499043) (lf 99517413499043)) (node (lf 15034073288) (lf 8707755005684329529380) (lf 15034073288) (lf 15034073288)) (lf 16443416757) (lf 963877533915988008)) (node (node (lf 61026049810447) (lf 990882084149297160) (lf 61026049810447) (lf 61026049810447)) (lf 139103053766869) (lf 140203773386943) (lf 1116998270033264704)) (node (node (lf 33539064422427) (lf 1044943972181000204) (lf 33539064422427) (lf 33539064422427)) (lf 130307766132901) (lf 3391797) (lf 8265096191712208519192)))) (node (node (node (node (lf 1106053) (lf 6862999529118679597084) (lf 1106053) (lf 1106053)) (node (lf 35738221977629) (lf 15972810766) (lf 35738221977629) (lf 35738221977629)) (lf 9076870068535266394278) (lf 3211591)) (node (node (lf 8043492070650799079562) (lf 1117002671636545600) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12027736546106338197510) (lf 120959567364166) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 909417) (lf 1135014318682636312)) (node (node (lf 15503515811) (lf 103366105989162) (lf 15503515811) (lf 15503515811)) (node (lf 1098999269653364932) (lf 8117459212916736180292) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 17114833147) (lf 1026915282369413164)) (node (node (lf 11363464596172608782372) (lf 1044956066809085960) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 140202833862815) (lf 8657838145) (lf 1026937276360065108))) (node (node (node (lf 872488965) (lf 1144024266984898588) (lf 872488965) (lf 872488965)) (node (lf 139101174472877) (lf 1044938474622779406) (lf 139101174472877) (lf 139101174472877)) (lf 136904835915977) (lf 3391845)) (node (node (lf 10551960982613777399830) (lf 1144037464077221984) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 647179) (lf 130857453863016) (lf 647179) (lf 647179)) (lf 2056439) (lf 1008913529384468508)) (node (node (lf 90068884532267570048622602) (lf 98312) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8120967253) (lf 8707854103567829532742) (lf 8120967253) (lf 8120967253)) (lf 114852675792886373586534460) (lf 1144021519413788718)) (node (node (lf 1564851) (lf 15570108428) (lf 1564851) (lf 1564851)) (lf 141302345490653) (lf 1157563659344150720) (lf 1117015862219309152))) (node (node (node (lf 1188972292462395396) (lf 8412724196293774934056) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 12953575583) (lf 127553684439066) (lf 12953575583) (lf 12953575583)) (lf 15906726115) (lf 3539321)) (node (node (lf 1581209) (lf 9372081032898448162936) (lf 1581209) (lf 1581209)) (node (lf 5302181903) (lf 999889283538305060) (lf 5302181903) (lf 5302181903)) (lf 7852564565) (lf 1144021518340046878)) (node (node (lf 7315234829) (lf 344072) (lf 7315234829) (lf 7315234829)) (lf 16846119067) (lf 9445872513900345000124) (lf 1026922978950807610)) (node (node (lf 8120705081) (lf 122052099260428) (lf 8120705081) (lf 8120705081)) (lf 57731139018789) (lf 3244303) (lf 1135043458626453624))) (node (node (node (lf 945853788618670227) (lf 9371954890327439704108) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 581699) (lf 17180917802) (lf 581699) (lf 581699)) (lf 1135037413930598572) (lf 783709907374686232)) (node (node (lf 125906229469349) (lf 107764152565772) (lf 125906229469349) (lf 125906229469349)) (node (lf 14698586323) (lf 882808885621522474) (lf 14698586323) (lf 14698586323)) (lf 2040055) (lf 1026927928699289640)) (node (node (lf 130854635823270) (lf 120952453414920) (lf 130854635823270) (lf 130854635823270)) (lf 139103053717661) (lf 9408965512754617893054) (lf 1144021520621748288)) (node (node (lf 855787295844221082) (lf 1153042459476590604) (lf 855787295844221082) (lf 855787295844221082)) (lf 130307497435301) (lf 3408183) (lf 9150593950447406153752)))) (node (node (node (node (lf 1597573) (lf 8264979100320919928860) (lf 1597573) (lf 1597573)) (node (lf 68723839311901) (lf 990876586591076366) (lf 68723839311901) (lf 68723839311901)) (lf 1908841) (lf 3162443)) (node (node (lf 1286173) (lf 9150593972437638709312) (lf 1286173) (lf 1286173)) (node (lf 127007083520135) (lf 130855172161606) (lf 127007083520135) (lf 127007083520135)) (lf 1056877) (lf 810733704162213916)) (node (node (lf 2751766537) (lf 990895284127760444) (lf 2751766537) (lf 2751766537)) (node (lf 122609976631495) (lf 8781541999571487998020) (lf 122609976631495) (lf 122609976631495)) (lf 17114816747) (lf 1135014320024813612)) (node (node (lf 846777897163571364) (lf 1062977062656868360) (lf 846777897163571364) (lf 846777897163571364)) (lf 9371954918371161194702) (lf 141304358969569) (lf 1135023663659057236))) (node (node (node (lf 4630618117) (lf 1144024267119116318) (lf 4630618117) (lf 4630618117)) (node (lf 139100905906333) (lf 990900775847247886) (lf 139100905906333) (lf 139100905906333)) (lf 136904835899561) (lf 3408231)) (node (node (lf 1302685) (lf 1117019164847833190) (lf 1302685) (lf 1302685)) (node (lf 1794255) (lf 140753461313646) (lf 1794255) (lf 1794255)) (lf 2056371) (lf 1116978478823964700)) (node (node (lf 4094009387) (lf 107756703023112) (lf 4094009387) (lf 4094009387)) (node (lf 1794139) (lf 8707908146763358076998) (lf 1794139) (lf 1794139)) (lf 139105067180253) (lf 954870335466537012)) (node (node (lf 1564823) (lf 891797393312530444) (lf 1564823) (lf 1564823)) (lf 17248821471) (lf 3178761) (lf 1144037463741677664))) (node (node (node (lf 122891) (lf 6862999537914772619308) (lf 122891) (lf 122891)) (node (lf 17114325179) (lf 108862657576996) (lf 17114325179) (lf 17114325179)) (lf 1126030764565946594) (lf 3416479)) (node (node (lf 2885984291) (lf 98416625664008) (lf 2885984291) (lf 2885984291)) (node (lf 1695943) (lf 8117414159328276348964) (lf 1695943) (lf 1695943)) (lf 16712114405) (lf 878297596123529256)) (node (node (lf 130304812884133) (lf 14764703752) (lf 130304812884133) (lf 130304812884133)) (lf 53332555767837) (lf 115457138711704186634747966) (lf 109964250579008)) (node (node (lf 12416622761) (lf 882808885621522444) (lf 12416622761) (lf 12416622761)) (lf 107598678076773038304034852) (lf 3195163) (lf 7822194189957278826520))) (node (node (node (lf 14429708439) (lf 1008916279371497518) (lf 14429708439) (lf 14429708439)) (node (lf 1859779) (lf 122058407919676) (lf 1859779) (lf 1859779)) (lf 8523735143) (lf 109964250251288)) (node (node (lf 125905692565637) (lf 13154803780) (lf 125905692565637) (lf 125905692565637)) (node (lf 8043744303020015894674) (lf 990899676335603754) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8658034793) (lf 1135014319756378152)) (node (node (lf 385065) (lf 140746078633992) (lf 385065) (lf 385065)) (lf 1135028616763703452) (lf 70927023808609) (lf 123158725681248)) (node (node (lf 1126004372998078618) (lf 1062977062656868364) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 9003056068993060733092) (lf 3350935) (lf 7084306414808068325404)))) (node (node (node (node (lf 1204363) (lf 900825489059872796) (lf 1204363) (lf 1204363)) (node (lf 106115557187757) (lf 999889283538255886) (lf 106115557187757) (lf 106115557187757)) (lf 7047274537) (lf 3342667)) (node (node (lf 51131384569869) (lf 9372062987713613070400) (lf 51131384569869) (lf 51131384569869)) (node (lf 8486430125394151096454) (lf 129757136912476) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 958563) (lf 864776899690758172)) (node (node (lf 128104447402149) (lf 1044942877702815812) (lf 128104447402149) (lf 128104447402149)) (node (lf 1108007568553853078) (lf 9445723865418042146884) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 16846119099) (lf 109964250431534)) (node (node (lf 1098981675319574692) (lf 10334978060) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 9371954918370892693662) (lf 141304224751809) (lf 1026938375871692886))) (node (node (node (lf 1105927) (lf 1117002670025932840) (lf 1105927) (lf 1105927)) (node (lf 9298010295745849426076) (lf 1062970465587003406) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 1117020816129425576) (lf 3482023)) (node (node (lf 15100797081) (lf 8265105231896812109908) (lf 15100797081) (lf 15100797081)) (node (lf 1925315) (lf 8707755000186771390490) (lf 1925315) (lf 1925315)) (lf 2007157) (lf 1144021518205829148)) (node (node (lf 24741897609229) (lf 127550328242184) (lf 24741897609229) (lf 24741897609229)) (node (lf 14967087323) (lf 9445795936206219739228) (lf 14967087323) (lf 14967087323)) (lf 141304224719037) (lf 1035935128759353396)) (node (node (lf 2023575) (lf 891802890870751244) (lf 2023575) (lf 2023575)) (lf 2105569) (lf 3178765) (lf 1135032459752079460))) (node (node (node (lf 1206980094170578948) (lf 954873083708735532) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1581121) (lf 130852890460196) (lf 1581121) (lf 1581121)) (lf 8389500973) (lf 3383707)) (node (node (lf 29140078370853) (lf 135802839924744) (lf 29140078370853) (lf 29140078370853)) (node (lf 16040714439) (lf 8707745998485074772004) (lf 16040714439) (lf 16040714439)) (lf 16980549845) (lf 878307491728326696)) (node (node (lf 1433647) (lf 15972810760) (lf 1433647) (lf 1433647)) (lf 12839366271999406669852) (lf 141304358887647) (lf 1008913531800387648)) (node (node (lf 16711688377) (lf 1044942872669356044) (lf 16711688377) (lf 16711688377)) (lf 130307497681061) (lf 3195179) (lf 1008916277895102488))) (node (node (node (lf 3825410057) (lf 8264979113515059462196) (lf 3825410057) (lf 3825410057)) (node (lf 11953940565910645915652) (lf 140750105870396) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 140203773452463) (lf 1008889888743620632)) (node (node (lf 8412490009117514285188) (lf 15570722920) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7852433477) (lf 1071964470836232234) (lf 7852433477) (lf 7852433477)) (lf 9445854497302812360888) (lf 810742500255236140)) (node (node (lf 532525) (lf 999906875724562440) (lf 532525) (lf 532525)) (lf 53332690001951) (lf 70926889590881) (lf 136352864755832)) (node (node (lf 35738222026781) (lf 344078) (lf 35738222026781) (lf 35738222026781)) (lf 108203214782563847118798886) (lf 3522881) (lf 8412471988117571960860))))))
set_option maxRecDepth 524288 in
private def p18613 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4be02d812e89f3016c5ac427f84da09fa13ec26d04f913a627484f8852313ac2ac408989d6155a02cc0590111021e02c8086851f09bc148418f84de0a3a035c05700d5060e0c1818e8323060c0c8419583060652033c05700cd0a36137828c80bf015402f406380aa018a032c05500c918c60c48bce8c570b845e644a38c9a128a2fbc64d0c61178e2fb85e28ba717dc2e946198ca61862310c62b0c41176631585d88c5f195c32a461d8cae18ba2f9c6570be5184632286108c2f194430b44a38c86128a159c61d0565186e30d82b28c33186415946178c2e0aca5a9c2cf00ae2d4a5d2c4f317492dee1798b7a82db13c40b644ff83c613fa5c0c42917012dfe2798b7e909701744254b7189e22dc25b9c4ef16e50c4627783108fd313bc3f4409180ba0242046c05d0119024e02e8092812b017404a42a184e60a8214dc273053507d60c481f48adf13c42b7456b89e215aa047c05d011d0bde13a82f68a0713bc28144fd89de13f2037c18d00dd066e0c3819a882313cc208441589e61052206c4f30819103e279840e882713cc209429d84e60a721e3c277078d0a161388284851709c4145428984e20a225a2c4f516890c6627a8318864313d4190431b89ea0c6a18fc4f5063d2fbe1388bee8c770be41b946278c76189a5f8c6050b712fbe01d830507e20a2a5f5c2df058d19061a18bea8bdf0b8419f83b1073116f6193804c834717dc2de410580862f1a07ec1a3094619042f74015820a005407e455189ba15425f6c2ef06a12fae1a084bc8b6300dc2d845d78ca6175a143c271050d2fa62dc85c18ca617025f3c0ed02492f9613a82c695e3053c09c8af097c709c401d828897c300bc2ed4b4b83122d2a311c6230c7618221b1c33106c52f7e28c856c97bb1b4c38381750df907ce0c481f28c73193431c4bdb85da12f22edc11d16b516ee31585da80a700dc1e685b080a319142dd8053000201425ecc2a905cd2ec627a8bb0863b0e5c27a8077063907c60c481f0978b0cfc5e24bd797aa0b1a5d7c4f5175d2f5622a8453097914fe1db853e835b06ac0d6831c97a7159c1ce4bcf8a2a07c2157c27709790ab615782ad179d17262fb85c897a313d418e4bcf83ce04ba5e6c33f0abe0ebc1ce4bcb805e01821d0c4f509e20e825e4c4f509e20e5a5e3c02f009d14fe2af839c8a6b14d429f84bc97731f8c19a88ba873f06340c5802a820f041c5a1439b873e0adc1cd4b8785720b041cc4b7b80ea0c6a3e6c4f104ae2dea2b6c4f10ad91dae0c381d903351d9e3b587670b0a1f322e5c5cb0ca216da2c3cbb9170e161c3d74bc587620dd25e1c0610b82194c2dc804c8c3f187c159450189de14025e0c1e701321a6a184c4ef06112efe32285ba977b05a4088848096af13bc5ab4b7d96fa064a0f6c185010607b232fc18503d9197632f865c977704040ad4bb9970e1d9a5dbcbab00c12ed62e686058ca618125d9c4d910990c2621d8308976301dc5d7c2ed06392eb6136806104f62eae2e485f70c15180630886450b9d17fe2ff86010cb517a632685e88be3197c2f84ba9821605a40d3812284b309640b44ba7813629225d2c10d08212e8e1268b9a97430f6425e4b9f9712064a5cec5890d6d13fe277843709fd18fe277863e9737042c0b44b99896a153a5bbc25b09091d765bb858b0b121d725cbc25104d12e4e270819c94f3027c53c45ed84ae2e4a2dac5b50bd9064e0c181928ad313c42878568972b162c34f476b8afa162c3b54b9380ba07de0c4851b03ed2e460808158971f020c526464b8c9a192a5c6c4dd0a9d067e0c3819e83df01740c481ee9717056423381009713179c3244b87970e1ecc2c0875c970f15fc2c6876a948f291c04d8a74970b13842a74b838b6a17fa0f7c24b03dd2e0627784d716fe06a427f4b7f878610425bec5fb0bcf195c2f34b7b8a3615b231ac65f0c6918fe26a84fe8c7b18fc31e4b7989ca06725bbc7670b1e1eba3edc18909e2146c25e46ff8dfe038406f873a8dff1c3c07186fe8333061c0cc419d830e06722c3c5870f9905b6287856a82d705ac0da816c8faf1f6c19787d6909b0bb4186484b868a023a0cbc187032d1fb60c4851503e91bce0c481ee8dd313bc3f646e38dd21bcc19786e29087129c25a830a8fdf0bf450347ed83c6136428141e183c2049a303c6450c0d14160da82688623077c282429f84e60a7a184c1e30a0904a618484ab0621049609281a902511fa60f185028fcf1f9c3f487ed06461fba3f5c7eb109a214419188468fd71fac425832510891fae194832f10851f9e3f287eb064a1f9a3f2c329065e1f925bac3b5073d2dce26b84fc96e301dc1ca825d063612d42b6412d80b604b22eec6510bb92dbe13683cd006609f22d8c0610b8616c4303827c96db17142f0c63b0c4516ce2d985e096d700a401082db089a0b1a5b4c34709792d9e226846a8bbf194c2ef4b65808a2d8e0b28068969b2d342ef4b6186960b1a030c05500c12d7e01c8b5d822e2d6e021804e96b3112c0b1812c96af1354280406980ae01a2320c6570c811836328860c96ab177432885be96a70114034438f84ba143c1c74b5180b601a4156812c969f19442e545d58ca217525a6c6530b990e3e278838f0b2615b25a5c2570a3607ca5a4c1e100e602025a3c4f108fe044420a4b4580e60c6a5a1c3c107fd) (ReplayFast.packedGroup 6 0x2e5a2b1c563016a0e721fec60107f93396086812299c7035c27c4c57806a315a670c33f05b20eb41ce485985a6216266fccd715f9327e2258c9e99bb058457e4cdb808a0ff266cc2cd031d2db61e1840c96b7010c5ad8c0507f9018e1b08b6d00c5335e0b0806899ab0fb41ef84bc99670b5c1554067859e019a624c13900c1310e0228b4f0c1a3124034465585460a12033c60d169e011432a8067062632ca604c0411811063e021818e95532aa46218a0f12be26cc2e18041059e2efc54b8bc7054e04745574aa995520b24669c3bb05cd334608b804e9887257c6218a6c9993053c030463b812e18ea554caa9152e0b3c507462384f6188c1ae4aa999922aa41698a0e999f01dc18d4c0d85460a1a312c361181a1892664ccc9151629b455082fd12be00cc13d860b0b92310e62189b2999b01b417b4ccb87660b9a664c2c9198f0a8c1da82e6998b137c1854c83867e0ebc6414cb19962018a661c1e710b533064108cc11045228e27b88a285bb0cfc16e839699830cbc4124cbf90da0ccc4344c1182c229aa5f5c27317d5300616f8c00979b01cc5e8401b801e006a5e1c041005e2f0a012c025020121f6167865480a301442e14859815a2f32405c15100c9202618d8558843300ec145420984260864104887c900f202442b880703f6202a42bc80903fe081442c483d982220fc20e883c9013202442b820f10b522b60c48187115932f601b80609977029c2a28378915b029c1338545047522a602080451271195e01b86568fc3102415047df89ce067229ec53d09c60de23eec7dd114e1f7c19487e0914f0cb419588ac8fbb229c3ee8335115131c62638c709973133410d81930a5e16d432d4c11884e107c45b4bad806e2eb2463c2c1056e230e27984f109012306020804e808f011c14f48bf806630423f3c2bd058606cc025839e8ab31f9c2ac88bf06560c9c46148bf91820cc446345598666156419688be996f10ac5bf483b9076108c21388b2907720fc210883a996b0b6c1734cb381560e62658cb6d06bd31d602d8c74995f32a45e5484b814a212a656c34b01620e62655c27b0c460d7a654c04116b205c45e34ca780860a32652c03700bd328e21d87e899430d2c04845118a22144c16342498492022264fc163025d16c613685b0993b143432f4c9b89960d6c29544b18a120222121c24304c5129625284b10619326611a876a992f13843b54c95889a11b2649c50f0ad9324619f82e1058d323e12e856e970f0ae45c3839704ba15aa646c2c108d5300e052834506e518661d7813185c2300a042c5df0b82015422481430c32018c0308085000604c2159c2b3191717841ae4c8989de10fa643c451089e0c14642c3030979320e2a0837097af09cc5eb4bf980662fe2640c44d090d31de2728c7683e714540f94c7f8346013a605cc0b04f931f61a4834718d131ee02282cf00cd31e6308861a98ef03d40cc4c75889218625ebc2df17ad31ce224812c96a3024c5a8808e96c70b545b14c71839613a2637c16716a5146e1ba837309be144425e42578a36095c2b54c6d8c5e14a2635c2ed061531a61ee83eb0979319e03b831e98cb0b4430b4c6384a607c2630c2f317a12ff6165831517f9317e19f837097e716e42e08bf298bb0c5c17b43fd859a0ff200dc01b020131661398c5896c3113402e8b6096a30954318465798a6017a0f5c2df0cad07a60b080d716a103f60f481eb01f91106201844098b7172c0274c59889a2faa62bc14700c130f626d8c3c98a331445a9406b85a602b40354c55877a0dd21e7c037028e0f3c0308c53975609f2628c5cd0b820182627c451089e12f2625c10b18953136272819e989703ec07f83ed033531260c7815f07f61212623c52306b9311618a828c8c3f015409c844b1796172430f4c4382722f2a61bc44d07ce30da620c271058d30fe1698b58984b0b4c6124c3d83b6140261dc3ef17c5309e61381049873063c3008b52986f0f6c6164c35828e30ce08b8bcb17d22f1a618c13300c13026017811b18122fc45e34c2f88c20b1a30ec34d09790f4e31b861d07a530b62348be58a8e14dc3208be5097930ae12986309853309c5f04b5f828e2d7c613cbe91795309605680669847150423446518b8e16fc2d98b4f0ca1001e003806896ab2d5427c4c2183ae139c0cd4c1f80760fbc1454c1d8a1e15ba60dc2570a3615ba5d0c3e3174130661e1840e982f05845a94c158b22153a609c2ed06352fee16a8bfa982304740278bf104f5303e273876a981b172402f4c0b8c1a180a604c3cf04f90e1e1c386270c25301e26f854e980b18342db4c038abe0e5a600c40305352d861708b6097ff05845ff85cd00d12ffe2ef80570892058430c800d02592ff62db860d0519178e09685e30c3d2fee0208b6287b7036c1ed4bf985fa09ea5fbc0d900550fc61f083f1097914fe1a5853e87eb0f0c1fa4bf58abe16aa1fec3fd031d2fce017805e97a700dc13d4bcf862a19525e6c04100cd2dd60a78bca87b70f6c20083c696b301040344b438a36095c0f847e582ca2d4a32bc403053d1956022828c8ca701042df8b4f00d1194603480070259014e13680528a7f0b8429f464d85c22f4a083c4ed020d1916273830c8c870b645ba4559866a1f92095c05b025504c602d81308aaf13b45a143ff89da0ffa13dc26d04f5)) (q (ReplayFast.packedGroup 6 0x30ae2e786110dd918162e086050be52fde0d480808f8700dc1b8837505f2025c3e1428d80860a325f4c3ad18bd014608b805118ad021e0f3808697a704e453547e7814a1f9a5e7c22f01a92d6e08e8b5a87f313741fc4bbd814e0de25d5c14715cd2e6e08e8aac9713051c09c8ad096f70ec419f864c96ef079c64f45e388fe10fa06bc1630896035c2f14b6f849a09a20fac51d03e90a8620582a096cb18145fc43ff81b60f1a1e9c3c107a60ffa522c31f0ab1215e0c3818b0201065e07581d70462065a3f3c3450121146e28d82c68fc3061c0c5810286c30cec04d83608fbf0b0423647c380ca2eac13d47bf813229123ddc2fd11f51ece23482c106e10b361668ca68f5306340c480928f1b0bf45d6477989c60c3230ec34f0c391d86160846e8e9f13840cd473b894e12cc1fb472585420aaa387c4f3191117fe2a580a717890a462c085fe8413082442b41cb83960a4237fc0970f65158e1db85628ddb0b3c5e746cb83621f9a358c1cb1a091a0e16c8cca8ccf0b7c3f0453f877a32ea20dc0b10a7d041e20d8106845708ac681466383b21f7a330c4e1193119760398bae87b7114c1ed464b89ea2dea27fc4d709fd00560cd80148c7709cc16345fd96ee12022fcc33f07620dca2f9cbd30c7632922f4c3b905cd0ff602282cf07fa2d922eac3e701fd14ae0ac8b66851b16f414645298c06182c5a781a319510d961b282c6855f09d41574483823a120c5b7450d89b213f21f4c2a907d22f8a266c02f17c22fa466444c3808607ba244c2a907ca0a220f4c0430b7e18340f7404f822e04d40208031009e16dc5a785b90bbe07a2241cc7f0c1510961768318858b0ce46324223844630aa15dc4890572120a148cd05171231c2124c27300922fda0f7c2cb18890746285852a833f1324285845b0a51060e261842503a213a2097c2c505762ef40b54089833e17543b081830f7602243df8581025e13343a7824102f21c940b5847303de198c25887c304b605a40c0810b0dd907be0f785d50ec2060c3dd80890f7e1604097815d02b613342f4850c825f02241628468811317543b081830f76073c097874f0bf209240ac82330e76162c26381790e4a042c5d48169082e096c27487c30c8e1974044424983de060c3dd85d50ec2073c06e85f901d61cec68285e70bf604bc3a782410b16098a0c1c5d50ec2060c1488b570352069c0f1816904921bb2148c7bf030617cc61e85d50ec20b140108011057611a42c2815b099a0404148830919e917ce61e82c5004200440ae81590202078c5ab84688bab060c1628d0d0f7633fc0ef850109b21754234815c8bab1e343df82c300ba087c116874f0d620ddc1ad8a4d0182020c36541ef830607e42f98761019207bc06980cf0d621d3c3d48683040a1cec61e85d48be707e42f9873b19d217e60c086ec8be707ec67e424982ea1c920c1c5710492060c3a7819f099b17b43e1812f0f7e14240ae815b03f2087c11080dd0ec21cec12281c5099a06442f285b50cba196c258848d0a51067e387819f0e1e05fc3b08ba30be5079612981688307060c3b0824903ca099c0ae41e583061d8438781e50be705cc39241e59746067e0be86ec8307067c38781fd03ca090439d81c50ae2098c2fe85e90326060c25f84c70dfe1eec3768ca30ef1177626c8ca283cb067c38781e502f61bb22eac3350f7507960f287a905ca1de20f2c7790baa177421d87ba833f09240ae8249033e192c2fc85fd0bd207942f9815a8c9707e410081fb0f7e1cec2c98591192e1ea468387ba8bf309040f28021002205740ad85f9052208c408081790e4a096c5cd45f98ae20574119873b038a098a2f9c0dd0a1a08cc2c8873b0f760714682450d81ba1efc14882310e76071426681908523097c11d818101d61bb20e6c4cd0325067e2b887c30112199c5c186610be6097c0e686b101961ea42d58237033d073612081ff039909262b882c500ba11a423585430fda1d3c2fc87bb19fe16442ce87610f861ea4120819f0d6207fc04486610cce17cc5c181cd993a098c04181cd0d9602ec34140898a1a090412480890e4a11cc0b5419f80ba1fb43a7850d0482031405b86830d9607341c082910cce2e0c131818103f6067c37680eb0e7517e602e82c508d2150c3f6874f08d615c468587610bf21ac406580c51a1117e612081cf03fe098c2fe85f90bd2192c2f88d0f0cbe12740c984e90e76109c67486ec9a1f020c36580c301763422685c2c508d216846854d0d81a6342e0678d098f52341e19a86828bff073c26082010a16098c2ff85289a0b131c0c84d0383aa3406270819899ff167c0ef8b56833f07ec39d84e103f6067c39d4cfd84221d3c09787be8fd3029c67c479d89aa13f2124c47b0af6143412445dd8baa1eec26d87e88bab0ca419a879d16921a0a158c253090d04be02e82230fd9021e2ee85d5025e04ac158800b010d33ee1d880d48d231a4421386b699f315141ba4bf3805e01045f9804e99ef075c27280ef033933d606582e699e70f2432b41eb854e07aa678c4db03b6140a677c1db09b60662621c2cf18852e565ca86b699db15b42404ce981d605623d9cce90f660d6c3c44ceb85860eec1b94ce999d20d5c1ac879699d31a9c1aa86ba8c37181c30d429584e609d45e6407980f20a545d74ce78b222d5a5cbc1df0b32) (ReplayFast.packedGroup 6 0x2be123865f015e16ec2fa4d69889a13f23f4c33f0fd1154e2a984869acf142c0f642b98692157415c839c9acb0b641a382c69ac70bc466a44838082120a655c0411182172c5b14c9b981a003c14e44f9827213e4624465b806e026c19d8caa8943073c12143cd84a22f7a0edc4cf032616d432d85eb0c42326c5cf8cb909420f34180401583b600526b0c349072d357e11a8b84844b097c2d388cf14fd07ce11281f29abb0dac1834d5b85ca1562450cd13119e2282329c65317952d6e0178b5a9ab30e5412e80770ada12d41904bb787222f7a3fcc82d084e1fe24e4c13b029e2722523c037176e09fa4ddc27504e20dd418745218a420aba45bc28707ed214e523814702722b32424c2510ad920160a488b68ffb20143fe835906aa1fea402c84910a60d5c40248b7827626ea3fec8b70ff9355e16182bd0055355652884f7149d3226551809b1369291e4e08135139911be15f846e83db091c0f646b38d521abc19786b881131acc044802a91631a8c352802a902f22c440b48b7908a0d6c42942a1916e1ada024c04905be0a8245bc6a7065e1ab2459c6a70d6e0c943554835857a0dca00ac4db002a33ba40eca47103a2692400c835084e107440048359006107c41a48b18832108445b481d948e267c04e89aa903332244da4817916610744584577902e20642bb881c9aa70d6c1ac878a9aa3092c0f84d4f8336129c0f84d0588f20f4a41fc4f7107d0d8e1d98bd886c30cec1b1836098a70b3c43e8d2b06260b0409845f3867e17ca61cc03318a62f2a296c045059e30e227ec4fd16e6135423440eb81d614b2636cc670c960c64178809486ef077c1bb498f898e31c4636864892cf263c6828966931f046408b898e9a9b09cc13882aa910b22140fd88989a9712e4259835090170b2c4054d4984e60b5c1634d4788622e926a2c1b5034e0482241c0330905350e63e84631881350622682e1188134fe24384810222104269ec5cf0c22130a69dc08101a934e603382c1188534de1d68d0185b20b9a60ec4df109914be02686050b7114b60eb8d0088270a4c20981bb175d1276296849d0a5d1dfe12d8c1c85730adc15c85208ee71dfc1968772973f131c5cf8c708dab34dc0be81730da934de36881770df52d760188b5c92cb259469ac1171a0b047452e496592f204644b24af182962bc2671c03b1a090a46120829098c304d467143c787be0f1a0c5c03b0315226e269889a96f702d45bd4b8980ee2e2203ac07518c103f60c280fc97ff04ec5ff4d338a2e0b1a698c4e3061534be5a1839a9a5b0dfc53b4d2b808a157c1708c39890e12040af83fb187133460188cd0878f036c20483c69a5304e43c64d278bfa05a2692c4810bfa2f7a5b2cbfb16ca1732657c60f0c2a17040d185d3195d348e1df8cb49a430ae42344d1f897212a41854d1d855232d268dc2a71969346614d804718252e261c68c1290cb069c0b44861829e2e2242fc85f10ca0c944304d1796a6180443e4d158136292a1c3c0ad070d2e9e5d38a8290d30bf41d4886897572eac4d348cf8b16233a689c5750af615cc44e48cf8b0a233a25dc1b309760c6a5c9c1a704ca094c5c94c558a823152003c14f02c2001a0e5c20703953446007804918320a22425c0b110952fd61db8bf49a1f150c64a4d0d876632d21e2c02f00c9043e08783c50821035e09a80d6870f0b4c18a838710f931ae26c8c6a919b077c26b85a30a01226e0e48194902b12ec2568306900f02644fd4209900e082440a880f03fa204240ac20d04062052227c44f1136225c2bd88cc913715e42c7889e889f162c2c4857511350f1e22783c697ef06ec5fb4bb1867e04c45d8862a9a1709c464842f38a82325202fc09b00bd050e04c814b00c901be179807500dd021626c8500800b17040a18005010913e600184f8921f0d2c0c4818d121d34262a58bbc847f055c11f41678272059a63cc0a518f1341e2268c909a0b06c40d281270317062c0c383ef0201243e0588094847f06240c3854b014e08fa486c3e508d123b60208cd68383070409c814b121d07060d881af034a06cc0e0813711d923ce09c88f291c3238408b890c9a070a945774827904e081c40a4c79868a1ea22aac5551385302e6058ca68287050c0304aef87ca0a12475c6130c4e0e12474c4c3139d202e137833918f2130a01ac0351015054638080e30e2101ce039831e827f04fc0a88141159104fe569813f15dd070647588e903812eae17e89aa8aab15544e34b99833a08e2526c4ab1731291e5238099013e2932565c095011e028c0f841539756054c0a18aca99fb138c18384b907ed2a7e17e8a9e8be731cc1d685bf0c0617ca679c2fd153901b60368092996715041de87b28fbf11c43ef8cf306e918ee659863b055531ce16c83ad18e533d626a854e91930c541d385551191059e225816699e7025c6794ccb84a2121a0b3c03702cd32ee0c3818b01f532a60558c7a86ef2d5c28084d906ed329615382e6993f18342df4c018806300402384810bfa0c6c25a856c972708f45c98238993b0eec1ba4a7994f22a7215dc4f1057532662dc85cd1951325e0c381890471322604f8aa288830a9c2204c7f85fa2a3a639c33f00cd3196149855898bf13bc27885ac82cf0b540b386518ca20182622c61d0129001e03085c70b7e16cc5a7800718e5))) (q (q (ReplayFast.packedGroup 6 0x89405487ed041209044eb4299808222fa109c3cd0532084c164802d0a860fbc538809f023a2fcc50143cd85320fbc4a942998792195c1e483ef038208cc109802d0a86004c04b809f103a23d41128b50842700b429885430382004c1f783c911fa23ec5418cd50426195a129c3e7135d00b61f3802d135e00b40e083e705322a741f380f111fe005c00884610136240c527822504a50a661f383ef005a0f2432b8a86805b1264016425385c60b1a016c9b5002e00441f78461005a359416c82c70a220d2c129892912563352129c1c107de0f24119865719aa3224482402d805a0fbc1e48a8d04fa180c5a789611556284453782d311d908962898d6c81e30a641df80f08427025c40e834d16a103c6164821301e20fbc1f38461079208cc1fa8253044a0f32129c3df07ce094c20643f589fa20f21e6c2db071b04445bf8480859307041f783e705922a72129c011001e11846a482d704a50b264d78a871a5229a214cc02d07de0f9c1e4829912b626bc17382c9150e282c13e852918710896008846117d6231c0088461044a2fac2898cd486030b84240429983820fbc1f3846109ba04a414c84ef0a0613f40d581a50a62335400b801100260b9c6b282b705ae0c7c17b429981e20f9c14c883c84a7085414e4221869233520e0c0f103820884129883d07ce0eec14cc2e705ae0b6c5b6425387760704173830104a608841dd81c107ce0a6416f8c1917ee1f72180c25304260f7c1f3846108222db416d811084a708841dd81c10a82152c10983ef07ce119c1e483cd05ce2a1c15b82c9135e18145588253071a0c0464c8a3886030adc01683010086229c29743cd8382003c16b829e84a7094c437857510d90e3649f814b12f10c061648c0a85d3218451a4279829629fa0e0c3c909ba119c23083e707de00440e0800f07be18ec15b82150c8213cc39242538af2162443842218a820f9c23084fc838315042a58189034a06bc1298221038209a446d88e311b2235c1308cc284a70d1431d421387de0f24109823384422352109c50f09e203e4078801700220f7c1f783e708c2119c26e83c919aa35941098233042a0d34177825317be0f3432087cd034e153c31f82390196098e062855884a7150c2a0859501522d2c1048a710483207432b89a484670b6c16342138a1e13c400982330ad2323c2b78c1b0a8615042ca8c45042602a440e820910022c1c4ed85410a86143c2788013191e306c622881d0cad08ce2c8863f034e05b2112c011001e0b7c14e82f118b1088647288f711e630e210ac4f50a26358a0e8c23703a1084e0da8561081d076e169833917fd06861e08639094606842ab41d78a1e13542c8854c83a30dbc60340ef8b0603ba0c8c7d706620cd443541838e5a1604395417b89c62132084c4d102123412077c355093902fe0bd80cb030622ec44881cf03a222f42608581017e220c11282211112090407784e90c9e2e0c13140ef882e109c210841d108222d445c81d701de339205fc8bb02f6060c41781d1117a22442c084c1039e02fc41b8b7d094102fe2c084c1039e02fc452835b032632e40ed85eb173e064422c88b50c42105c17484ab09720fcc13c8300817f2e24455832d017e1f8a0e8c183117622440e7858b03a2084c5cf8882842735d46b841d18842074426e88b483a3105c2138421083a210445a88b901da119c1fa419186660c943f188ab071a2d120c1c891032220bc0c188bd03fe22241118879041e220c6ba81751081065e23385508323032c0bd418383f2084410088831112060c67488408307060c0d481a702ea05a443c418399ae07e41298d4e82f722440c888830306084c433817b03f2074445e8217040220bc444876b032e129c420817518c621e20e8c6611aea20bc42081ff169905ee10988670322220c0c188bb115e05ec1198c0f0bf505ee109886711760644441817b0c9218bc44888af0b1a22f42d484c114fe08841188889105e0d640e84213830622ec0c8888302f6193c5c18891115e16340e78d77042a084c45e8661105d060e5dc88ae82f722bc6b98891115e16343318841030605ec433466386522d2445545fb865e22920c8c8bb112222bc19a87e30b1a35e419488ab18e2198c26381cf0322179c2fd8d7a8323064408c8b49108135ee44883350fc6198c2c681cf1aed35e645d8891115e0cd43f186630b1a073c3278b831aef090c05d88369ae306044204663841e084441788bd065e2294194836f09be35c20c1c32f0306229445a80f50cc535d611980ea9ae70cd43f14d7186160bb44554cd782ea21e25a6c1751112088c43c4aff867e0dd20e6c375108507260e481cc80e3020c03840af83be1402038c071015d127e0ea822704d104462408111090d043e087841104ee00aa1ebc44d090104b62e588c0800f14c42344003829e05840038449000600040968b4d19ad0f561ea849f07ad21860b0816515fd2016402886113a604d44e2480590c22012311c2fd0c4535be0a3878c9a8300dc6644cf9877a33e25facb730a1a0a2a30bc26717e9111e5a784470c2e00245b1451b8c82146a652c2d719492f56320830317aa3102426c281109931f663e8d409adb0d3466a4c31986211b26b5c5310a760aba667c5390a920aba32fc117006232aa2ddc1b5034e049a1c9c393199d091e084847d0aad) (ReplayFast.packedGroup 6 0xd40be87150b12034c3864151827e0334089832501c2077c0be81770dfa058c5b7413f81c233fc070822f0a0a033408984670aae116401a8277056a09cc21f813f082a32041268b6f093e070c0a881c50f8a15d43de41c581c613441ea86330b6a06520a8c7410aea1d1209fc0cd0226119c070827704e609445a3849f023e05dc13887270e36038c52a40e181c204fc0ab80cd02c607740a88035057e0ba4234415181c2155c01a82711242247c66781c5094104fe0ee8061019903860ee80cd022609c4070870702a204fc192c029002e17520a8c1dd01c21c1c2ab82710b1a2c1a070c15901c20c9415f80f508d1038619281dd019a155c22c803504ee09cc233876302ee12440a8871d01ba0f543168635020e1d945a380e0864b03340898029002e2e2c0668113006a0afc0ac811f09fa12820a8c035057e09dc01182b5030e33bc25084e708ce14bc2788c2c81c330f427340df82a2037c070873c85d31d5c21a84a083bb060406641c5857e09dc138846d08d2055c2a8416384e2058c66788df022e242a075c0eb04e223e20b6c3250f35058e46e81171211047e014801707ce0402075c2710bd629c2066c16d019a13bc08f827116ae30f40d281e3199e1b640b186db03f629c2066c11f02da03ac2c0855708b200d415f827704e607740668b4708d610fc1118d750b161ef43e387530e820f040e281fb09a216a2066c035019a139a0eec0cd006a139c0b6858101d609d4278825b0a1e2e840d88168823f033436f816d006a077408f84e683bb03340b686df01d600d412d8c9303ba047c3b441dd84e209d42c4875f07161d6c19287590307137c6ae416d819a160401a838f019a00d436f85850ded03ae06680eb0dbe05e436b416389de0afc13b8023056a14545f28cf481d703342c0803501d6058c38e816d05d2060a0b6c0350af61cbc27882bf056a333c0d7816d090a162c218872a82c703ac0668035057e09c415a81dd0a52139c2778ccf090e24440b189248a5309c42788ccf12220584478420b84ba05b20eec58104e20774105438f89420ba615f843708d1082e174886102c6288a084caf702c228ca075c0eb006a16040668108823f078c5ab410984e2056409f820b0e0e162c38a40eb819a16042ab8459006a0afc13b827104e603741f3811f071e2d0c23580f108d203ac20a85bd02110e3e2c080cd0aae00d429483e701ba116415f82b508d603ac1c787330ec604241ea8431086618cc3b482e70b6a032c11286b0871f0afc15e82b5004e0e3c04a85fb090a10c421982e719a6032c40e858b0d7117ee13885bc871f0afc08f8271056a0e3c24285bd84c2124458441098e661c743b181090ec90e3e13b82b504e610542198c81071e0b9a294c3e7057e11a20eec2bf056a12142168468819b16042de80cd006a0afc23484370a9903362de81dd0b0200d40668269045e082c15f827108d60f9c29485eb91ee333a294c27109e2242c48981350a51082e15f843708d5033615f827700460ad40dc81af04a2093c1258be5199e33fc01382bd012a0334064881d04161aca066c035019a207435f85750d7116f62de86f90bd600d42ba8cff0de916f62de85eb04e2005c278825104d2333c11789111976242409a86d28b7b00d40ef86f50b1216f22f5c0350dee160c2dec0d30dd516a61e886330b6a064a2c6c13715f516062ab8271150d14160d485048adf0e2c18c454d81a615322abc49900690d56278850f055d05161aa86ae827f04fc4eb81451379060e0c1871c8aa3135c1fb44ff89fe03ea297c035170a33bc297454d8a9a1ec42be87b48a9b160c2c487ce8a5f143c27345298e3215d438a44e789ce15ec2c587d089cf1dbc2ba8768894312743b6857d0ed112762c585850f9d11be2c587b088c304e401b816118a1107e167800287eb04dc4ea43cd8d5e0b9435242e3883a107c37a4233821a1052112c7490d4203cc10280eb0e65080e22d876282ab04644b4406580ca1c1c101873280cb07f40fd870080c305f43834051823a32aa01ac271151a019401a80511a9a1ddc19183310eea0a5433b4051936a019415a82e7006a08944b082bf02aa01440898439184e04cc0a7846b15690146032822500660144530806107ce0f2461c814f156901860218029002e10fc1fd80ff026601842df85c30c1a2efc2de828e844b09cc54c405180a2045c198833310a1055603282b505ce00d44b08029002e30f4184843502022984028811706621baa01ac27104e600d43b882ab00ca00a400b82c9061230f421a86e50e6e04043c780e3138e05f45d6406587760ed4032803505ca08943b8406584ea09cc18c827116322c9c18a82e50ee900d617c827104ea26d4119820b012e029c1b7830d09c6139c5468a7f0052005c01b827b0c16172401a8065026605540a0810308de2b42164c78b0f2a090613a8273066a0ca433d8bcd0f0d08ce1388128844b0bf4551421585fa196a105c2bd04e209d4094830d09be3272079c6a10e92082c3b640e781ce03cc0154213904e07ec108881a81f306cc0d28080816735840598bae81e3113416d8486805b084c473802d01f2167c1e4846107de03c41198011002e0b8c163821505ca14c466a82ef0383033c2ac40f98792119c23083ef038203c410982330022005c17182c705ca00b42a180f918be)) (q (ReplayFast.packedGroup 6 0x8cc21b803487e709dc138843507e511e60c4851508390c96192870087f303741fc822b010510de67f821c81270af401387a90126023c28a80c10462107627784d5055d0196032874909a61cc21fcc27704e20fe220cc23702b9083e107869903fe1cc2107c20f03f61a721c0c30d06e50db627882bd004e08dc06580a9016e03242538095052a06246b5803486c70af415a855d072d097e268876c800f0f9c003406183020182126c69303021a82123c1770df909160b28243806e3142119c479086e1f42118c2950b5a00d2114c2170f6e09343674217842e1b241be86c6842f0e041c1879a841b0af415a8077072d07f61b186ee83c7034c12741d384ee09d426c41cf857a138c4dd4197846205720c9c4dd06a9028605082b505cd028628280a10f02085c0c981cf03a61d5c0678676832714843c087850aea00d40f1827704ea097c2d384c50c8e192431a85e7032607e40fe874b031214540cb873509c212f40dc8630832f07f43a5851503f21e1415f8029002e007415a8027041e0834458870906da088c0cb84870e3e1dec11982470ef907f60fd81fd0e6a35d4384419382fe1c246ba8735098e064a10bc50501421e040f185290ae2164c2cd87830eae13040e784e90c9e2e0c0148017003a009c06580c311621b1410b824283c709dc1398417083a2e943be40a181421e142cb807109fe1e0a050c50503c602843c1859d16ad028628280a10efa11dc29180710ae608a42d1877b0eae116c20c82450962199424dc63d093514a601a858b0a411416282852181a61d5a282c1810dc1131627484c503061dc227fc4d509cf0d5426dc1a519cd0c8613b8273064113660c384e10979134e10687028943128416444a78a1e135460a44318eb60c8c3ac432588ba1cf214ac3250ebe16243b4421d843a10c20b6c1f705920a540b644a18f620c8c3d1416d865e05b224ec75b06fa1dba16fc2df0df111ee40e86a888f315e42ba87b0830709c413a818288bf137c138827506de0c3a21bc5750b121eda125c47b04950b7e16f83810d810e4e3d683290f410b7e1bd837d05be1b9a1c7c45b0f31022604486bc87170afc2348c7708d90b8e17186f1084e1f1a1bfc36301c6116c3a1436388b61bda044c029002e0074013845b01110d6e27784f10b4d0d6620c841d0f7908a621b8228846709dc1398232864304342198410862306ac0dd812683ef0b240fb833306621ec20fbc68103ee1a2a132c3110cfa099433d431186220994195878a86231e6c198878685d30ba413e879b066a1e8a174c6810d160ca433e4077857a09d415a827306322f4403b839c85bf09d41398077064109f6196832b0f61099619383230d01093e17480710ed9041e03881070fa508a615f827704e208a426b80ed08da0fca0a8c24f02a21c5a127c45f08ba1f02126c37f0f4d092e23c87ca848311dc394422984ee09c42a8421f85822e1a10ec3a3049907de1978240800f114400341ed826e2dda0e4c0a719f1071e13a8d64838b0ebc3f441c38af6233a09fc2d906c503ce01b827c81cb0bc41c940718a4601c206fc2cf1a55035e16f8c00818f016c06b40bd875e2ec2050c27704e6351a041c0df0dde1b6407286d280e30ba403880350106160c3af408380e20ba404181c3020e1dbc0e2875b01a21d64193867480e3034c0418107057a09d415a827300e206dc0d78251049e092c0e382650f6e1d54367839d09b60c843a287a7040e34b2038c08300e200d405e82bf08da028440240bd8b061c32038c08303be09a4116821f006a041c05e81f90182033c28084a710920dec2c1874d0a1601c205ec5830f6d028661e838e810700d405e857f020e0ba409f876f0ebe020c3e6838b0eb60cb40688674810700d405e857f05d204fc3af80c305d204fc01a80bd0afe1d7c06582e90d861d2428582710d4203cc0f680830bea1764050835306b604a43ac40bd820e0ba43b487d104a202f40ea826904521ae401382bd043a024c3a980d301821ec41ba86cd06b22e3a05ec74105d21da405e821b018d02f617487690e82034c18880bd03921a2a063c0c90d7102f63d882e90ed2041c3e882bd004e02f406386cd011e1ae41ba835903ee2e3c3a941f784a207da188c2e90ed2041c3e88251057a009c2f285f106221a2c05e80c70d9a023c35c8d6703ee1d4a188c2e90ed2034c3d882bd04e203241ba8331094106560d58268820f00d40838194838f0afc15e81b9049614820cac5750ae61f3a083c035093a13640e18195187a071c3a184d3062223340838782838f15cc01a4107861210bc08341958ae61e62083c0350ae61f043a186f70f92071c0718477020e18dc2f3819489b315cc2bc87b4893b0ba401a85730ed90ba601a849d05d21e0c18484d183021bda0e1c27104ea070a250c1290f290f5620f8a62849b0f54126446f94e2292404c89a688630f543af441584e209d4186430789be09c413a830687ab163c2bd87b6871f00a400b84ff02050c962c7846e85d3161401a424d8af21dba0eec43b0201071613a82730add04ee1388adf02762b220e1c4d90619058e1268cca82a3116c38840af815e00d41388497151103864e48a88819b2e9c4d340af815e1602038c6c90d5e1d340388680815f038415f80cd08d20f8c05780cd01c204fe2a68034819b04fc0a880e1019a) (q (ReplayFast.packedGroup 6 0x541388273011e1254589408f81420c841728029002e10ac0478bba83af00541388273091a2c5a0cbc133032e09c400a8952832f0284172807100862f2c01785bf0b8618345df828f04fa01320c9c0a105ca04cc00a80af057a09c41398b151306010c4f08193031e336414782cb16560c4c0988b228327327c5e5414d830e0054057820f0b5d023e13882750c8a05b2044c271046501c6044807101420054057827111ee23e46b582e5002a02bc06485ae811300541388089151101c60448015015e0afc13888f711f22a246b58071011d024e15f84df09c611a2038c015015e028417280710a6214ec07c80cf18be0aba038c0a105ca0afc23481cf00e1023e0a6846881130224050827104e6023c21c82aa811f02240478093002a02bc138827504e6064c2ca81b3123212345e889250abe246c18a825e8127028417280930461056e03086d2811f02240508015015e0b942d78267002a02bc05082e50b5e033c047414d81420b940e781f6811f02841728015057a09c401380c10192023c23781cf032d02260a6815b02a211640508015015e0af4138802705ca16bc0eb80c1011e11bc044420f89c20d54118415b891a0fec1ac814d02b6028410e82e5030a05b20adc0a1002a02bc15f8271002e09d415a8273030e06240d981a50362247c4928915087e0b94240812117a216543f0815b041e08920a6c0a1002a02bc13b827104ea05342a2848d043a14d41728233902a05b210ec015057e09c415a88c3124d080e13385ae829b0054057826703fd052600a827102920534569413b802a052409d41fd84e2005454441d3802a02bc13b827104ea2424569890b0a6903ae00a80ea837f03141ba419f849609043974185802a02bc138827509be0c3c29982ae80b706fc3474035962a0c545914015823e016c00a8035049e02842d780ab8876078a02dc035023e09cc13a8185179a080c02d81810155061601a8015049e047c2d580ab03fa078c10e84fb057e09ac234835b002e09d4139818510ae23820c2c2af0aba0c6410182648157047c00a86f704d61bbc26480ab0d8200d436f81e3049e087427d857104ee09c413a80a10b5610bc3ed81d30de21b6c37384ed078206142858201033e196425182eb052902ae0f18015006a093c10e84fb04e209d40558233052b0c3437242338156078c00a8035049e087427d827104ea0c3411941a18aba2f440d982ae815702ac14a8015006a093c10e859704ea09cc0d083b30631068617f82fb05fa07f410e81e3082e09ac00a8035049e15c43d2879f0f4e13ac28480a10a4e10bc32c87a108ee068214ac0ab05f207f40f18015006a093c10e84fb057e09ac234835b057a09d413985ab06e20bf449682af0aba0c6412fc75b03021b9a055c2fd05f202ac08f831303fa005415f826b08d20af415a827306e20e6459783151675080e0f18015006a093c10e84fb082907f612f81fd04d600d410141fd830209ac00a81fc84bf005401a825e84d7078c21b821c846706043ac421d802a00d40ffc24f01420b942d741e39a9a028201ac015023e00d415e827101920dd409441d7845a05720e9c27504e60e5418c41bf88b61a1201ac03500e30284172816c806b005401a859900e21e640f180cf037d05160a287990d7a0d5c3da41459aa6051435441bf8d1e0cc43da4035823e00d20cbc6b90cd60ccc3544107886a11a201ac015057a0dc408382bd004e033c13380c90182023c40e847b0cd60cc41e64015802a0284172803509be05b613a827302da0b240fb87b106462f343d14035802a0284172827504e600d4118835503662f4407c82e882b7117c0b684a0806b005405082e5006a1654049c077019e0ba201ac01501420b9415e8275056a09cc01a82950466143c4248093037e0d52049c093002a02841728035052a137c06488348127005405082e5006a0a5418380cf03ed005667f84d509ce005401a811f0439005600a84d509de024c15f8277002e09d415a859d0a6a0b9c0d281af03620fcc651850310ae10bc240816f02b620145ee401586da167415a82e70126075c26a82bd00ee0e5c0e98ca3002a065c53b81ff093a060416f41ff8ebe0604375419788f2135415a82e719460c1c03b824d00b607fc0c086da80b710c43af401589aa0db42ce82b505ce328c0e982bd0126075c03b839707e611e402d81970029016e049852304d600a400b8273020210640418065158e29ec56a8a7715ae016c22482cb05fa0ce41d282b283a71354049836d0b3a0ad417383f308f213bc00b8533083a074c0d285030876215c1c0841901060194483438189aa0db42ce82bd04e209d41c04437886a02821b6c09303ae00d408f84368127024c08fc2e50141024e049850f023e136c20e411f823e00d4049850f09e20afc15e827700460ad4013829510920db45f28ccf01920304047881d079a162435c436d857a09d415a8273037f06cc0608bd10731047e049850f09e2074c13b82750b2a150429d8d6b0fb60c1c08f80650f760db41078758823f150404984f10b22150c6b58307122e0bf41644093894e14c429d8093083a069428184a70a62024c27781d3056a0b9c2a182bf087610d408f815908d5024e15a84a70a86150415e8275046201dc1838397012635ac0df80cf1011024e18380c901261eec23d44a7806a) (ReplayFast.packedGroup 6 0x30920fbc237179d078e08c893283b3143c2c9854e82df18542e9816e83af349c24241d58ffe10844014127834a06c40938cba83a706d45bf85fc839f0fbc5b341bf92a2027c4ab41a182ae2d9a0cfc09b129506662e085df09f1065e0a5813915e5064e49784c31359061660b89ce815b267c05689ac83072fbc01d828b07fe32120b7cc17134505b61818c1e82b70ff44cd402580260092095c451025505161788318814b17fc052814481e70f2407940c78672031c49a4151980a0b320a6c26702b105261b5890c80d70ebc035414590960ec40588ca100ea34ba09ecbfd16b904ee0b08a6c826b047408c894c82630cdc047411f85c2047a095c349011d047e1a48455011d043e2268c22820f177c0f6409580ea0252073c5df01cd03be17088c316d2023a073cc6112dd005600a80e681d7005461740e3802a146a05ec01506c902be00a8b608157005468340a1802a0e7a04ec0150a21024e00a8c90811f0054163402b802a00aa044c341068633543b0400b82c2002a035c0bd06e5016619e83868017079c19e80ad00d617342eb85df00b2002c095408389e60aea03bc2510b2a324a038c33f0c3101962af830080c311fc3bf405b968616b201ac05d069e2f5a014c4e317b5009e00a82571a0e1f32011c01517be34cc2b6401d90762dfc41e401785ae0a8c14e8d11053500560138017097e028400e801508b20fcc1388275061a005c01187c1099e1e62011c017099600d200ac015015e007401485970046009c00b84bf09de028415f827100b6246c59182af08d2156c21a8b25091e2c8202dc017097e0192014c0a105ca00a201ac4c90f1d00a60118027002e12fc00e80a1002a02bc15f82710b5608340ef8b23020e140a011c02700460afc234827104e6005458a837b002e09d418c831500521e92011c0a1003a0afc15e8271004610d431d402989921e7a00bc0a105ca00d4013801d0142005405782bf04e2078c21a84fb08d201dc03280170052016c5918089004e01841388275064619141c7807080b70afc00e80a103c6009c21a8469002a0af4138827301060c5458a806106560e9402d81bf161d020e00a80af003a078c27d84ef014210d403b8065002e0abc283842f082e009c2b887a50f361e7c3d083a508b60f0429383d10bee196200bc035002a09c400b8273030e246442b891b12120c54041406580ee00742778015015e0af4138813106c60abc032892480ef00742778015015e09d41398319034201da01ac01d01560282014c027003a13bc0508015015e0afc1388029002e09cc21a84fb08d204041578363006a2b7c56c8add062a02263d2845b0f3d00d600a80af003a13bc27d82af06c6028421a827104ea020c186803481071ce43cf80e30dcd00d615f802708d20054138827300e20dfc01a40718f560c8c3c74065804e00740508015057e09c40d284ad0a0610d4234848d1245009e00e80a1002a02bc15f8271056a16440f1842f0902009c0d781b1124a05bc0cf4027803a028426a8ca3002a02bc2ce859100ee083423c859f09de0af413b827104ea009c20e8535030a14cc13280bb0452025458d8ab914ee0274062824c80c31ed422d87aa803b018400e81fe80c30074030807101d601943b28083030e062439f81fb0ea1020e0388065023e1eb40308015015e14ec15e8271056a35ac1aa84f517921f2c3d0837d123901960308015015e150405084f31ad60b94044401d80c20054057801d0b42150403284f30105019600a80af003a165403887cb00c215042d08065010702246b54065802a0af413882b509ea2f2448e80c1042d007603082bf00ca11b42348083011e03bc00e8be705c5007603282bf00c2005405784690106023c2cd84f1057a09dc1388017004600740138273081a043c2ad81b1055e024c1b880c9028a2a0a077c065057e018400a80af08d2020c047859b09e20af413b827104e6247c077840d0ab60abc0498371163a03240a240ef80c2020c03887c90e7e03bc10d80c90d6903be03887c7002a02bc2b8806100ca020c39f8c710c9218bc3e4859b0f5a0afc234808f08da116413880ef160e1e4411681ce811f018422c807101420054057857104ee09d420b83e308561f6c3e387c90e7e1d442858207131d020e0ea82bf08da089c1c540658142005404180ae80c301c4050808f03c6018421c83210e261ee422e81fc80c3023c030807103c6028421586f1014210ac0be871280c3078c04780a1002a02bc0148017087e03fc030815100ca020e17285a480cb09c400a8adf04ee09cc5a38afd026a091c3694061811e005c01480ff03c61c3c00a80af04ee09c413a806112462b7c29a83f914f62bf409e815a80c3023c0f1870f002e00a407f8015015e09dc13a8061030e13841158535033205340ec8183027619b438583330e29018604781e30e1e005c01480ff002a09c4041832503a6242403082af0a2a019409d8703040a032434a4061811e005c01480ff0106074c0fc832503c6105c26f8015015e15c40a487150da61c2c63880610c92033c2f3889b0cd9023e038808f0f8e028417287ad04ea09cc1c98335179a1a1a047c08f01420b94279816d01420b9400a80af04e223bc0ae81850405023e038819301420b9400a80af057e09d415a8273032e075c04787c70902157c18c8392811f))))) (q (q (q (ReplayFast.packedGroup 6 0x5c0ad8029067e14cc2ae8107039902ce05982b8846311cc1b1838b153906f624683d1132d040e5338a8f072a2a7207fc0ff1842040a063c00907d20e1c1a98473018e06f402389a8837b11cc4d4815b87d20ef2063c15b135d0256058834b012900261218057001209ac11880c7037a0004122826d05fa2d9414c814718ae123452385bf0b8a0f242f0837d06720e94162835d088a148c2348974853309145b283f8848b00040b282d51592051c329896a837b06f40a382990cbe09144c38491194a0efc4c941bd95d20e3c5718ca5077e124457640c785aa0e1c1c981bd04da2d94063893c872726f45b289328703213c67e884484d7002412183b5079a09ac1c0816707262d946b789628727059c56681470cbe091465289868703059416a8a55028e315c32985bf169e32943f2897a85330e4c56d426b870e09ac17e8b65126600e465288a904f62ed45b1426b837a26f2118c231078209ac0b3865f079e25ca135c14702ca0b542478653130108c61c3839b01cf26f417e80e6837b197c49b40e7937a297414c89328013090c16a805707fe08c41c0816507f6051c20380e706720e9462b86530b7e17145a781bd0bc22d8c00482c5088a257412b82f9188e2432073c2a907e6122412b800f04d6197c4c387e501ce1732203c14702ca0b54000865312e10fee0008a5287030ffc1fd82318462103c1c0426b85ae0a7c14e8121880e304c13581ab0241103e1c3840f074a105432f8491128110560b282a908e60efc0b58876881f197c49e440d877e2f621c0c39b04630e1c16a89c306720e944998bfb0b9e17443088627098626fc16b82a3081a0e0424482e7001e0efc14e8555046110362478a5c87ff0ed416c8bd907990fce32f83f287f70f0432f8001091e25ca1e0c3c107f300044b143f585460b9a1cdc65f07350fce2468990812b32b404a839c809b14940ff804c87a30ff44c54243814a0f341e882430cbe29540b38a52848725344a983bb02ca051c1218ca512a90f461e683d10cbe0aa45fd83bb17b2173c69b82d70c22296c2618a5687a30aa423983bb091a25741f2825717b2348469b830305ae15042b48959063225544648960879b123c52e865f12b50f060178d3519550ef601d80170546303418b8d3117c50ebe16b829f1a32003c606404785ae0a8c5f1803b002e30341f082ed063606ec2078046873f1c84391832b0cdd0e6e247893e84af0aa4577409584ae02521caccdb0c0231ba1c9c65f12f90e1e05289aa841727745d5827e814b02941c3419384160e62052c99b077624bc0528ca50325041e05b8ce0814b0b641dd83930bfe0b9c15380a517f617344d289a3020e267a1c9c48d13610e3e61587e4832726a40c9860117f50e2e1fe8a06870f123c4d7433d9a3e0cf2105c20b072d0e0624689c486ff15041de837081cb039406a437d928e059c4b841738b9623b2096c17302fa04b45ac4373814e17e21b6c0b10fcd0a960d3823c84d70a9468183e518d6110a0f8c1f10a3a09aa1b5c5d319510d8e1b18b2e84930124325824886cb05fc4494363891a2cc2156c5230c2d06660b082ac8003059416a844b0272066432885cd000105360a685ae847b08ec11e815703390d86017895286b7000c57a405b9aa2016a025c1b30362012c050400180022d8a1acc041048d0d5e4768a6a86ab16bc03085ac839322b413383bd18be0722101c3bd0a8a080a0f4c1e916e90d0e1698002867b210c01441c98a8a2fbc01d8267039214fc1de8343068219042d783f101b633c4374810085d30fac234419183220ba2051cbf703c101b6051806c86030b04180426b84d61bcc02e808e85630cf454741f583ea0ac215bc2b71a49007620b801c83430f9c0d0402989ea00a21a3c34718b9009e2f68026837b015c22341b990920a52041c1bd037205a4041433d9a2a26a2199c4a90966153a196c81d04e90c9605482008647355c17b42f585ea12f2190c0a901a90c3e0d481d6860f27540b0899c86030d0c1a08cd508d10bae528809913690a560b1829485d332fc3ec4221868e088215ac58305690b8e0198037125d0b7e08e8a86859b055c64a420d859a163c10642cd9062162c41142c999122942163c6b70d4e0ccc33442bf804a023215ec81914fd0aee53c89ae856b16242c7889c85670acc0bc81770fed0ace3fa818110190ac65a182b10de5084e10988cb0b162262157c1d51561084e2c285830afa225a100c213101e204c100881085371e243d783330cfd09e653f827907e9084610888851115084614d8211040e221a14dc87f0402220214ac11102d2121a147c55f076e16b213ec81f0b1620b20eac1d5084e108c41942778faa1fc419987f284eb1adc355832d0cd1070e68988a1038615f444f4273963e195c4f7427182c204de02082d31182172c034400b826e002a135c51f03e1099650f8161159d097e5a182b103e109760d4840903ad093e05a8567073509360dd831b0091092e12e8c92848f2fe45f88cd08483170c5df88c084670a4c2fe8cec84630c4c1c2422d82c22742115c4d70a0508a60ac8470844f056464a42258e76074c2b6838c843b201c500421b8a86185a10bc2f106a1083e20081d6841b162441242058c2a068c66841f9808a07e20ffc09b06c107f65ab81a7192507ee05a864c81df047c07741f99856) (ReplayFast.packedGroup 6 0x1fa056c50d16e6195203fc9ef092627b203ec2db1276234c46883bb006a24c403481f9127101a616d82a319a501664d48059133d00d602e8c030616114c01a403380662a24019806900fa01fc05683d5150102b61da8d1a80ff01a401980ad00fe03ac54340ad815a00cc034807d01c227245ba85c50bc2170c5df802f0082106c5e180eb157607fc02685230c2e2c1a070c495130102b603e83b5006601a405680e11a36064a070c069006601f41da8d1b01c203fc5e585bf18e62a0207fc97b083e25aa035c62b016e01aa056c03300d2038405685c3177e254c02082df178d01c63158071016e05b2056cbcb12a501fe4c08493130901f6034803300fa01fc0568b2281fb11142a9407f81fa01fc376860f0b82107c5ba896a81fb2c5416980450dda18542e98cde815b0594588407f85a60d6a03ec069006601f403f81eb007e2a244a980ad150a076c53140ad9636053c16981090ca501fe03f898116522c8458e804103b62bea03fc0ad130601fc59140ad81d6254a03ec06900660eec68d807d13062c8c594807f823a00bc66e813680fb0eec68d8069006601f40758afb06862c8203ec97f068625aa034c9a70067086403480ad00fa00cc13d85f3152900ce10c8069015a01f4019814f19922eb45e185c70b7e0be419385b30c1a21f40ad83b518060dcc52580ff14ca0664539407d80fa09ec1da8033067e346c30285b91736230203ec0330906053c6648bad18722f0c2e182f905f60bfc1e483cb00fe01f41988bbf1182044c08a844119e60ed45bd85f917d2300c1b981f31202293c534815d01fa2172056c21900d202b40b78a95154e34f4081416f806633240a78bad17860c9c2df860d10fa2d3c17c815b0776300c5488859149502b610c8069015a05bc13dca9f17a62eb20b7c0ad006601041dd8d1b155a040c08e8c5a82072a9c1698356815b00cc241814f19922eb461c85bf0b860be41e48b4f177e2304089844119e60eec6018aa510b2293a034c21900d202b408183b505b626a469c860317f226aa081c03313520b3c63985b70c0609ec0b7828c815b086403480ad13d227cc26186150ba60c32056c069043202b44d5810317f102b61dd821900d200cc4d482cf020609ec17c8c03067a16dc14686150ba602b463d433d969e183460b88e8801727944ec89cb001626da081c60302062d3c30682d3098623b44e5406980d226c2186c2d311da274a034c219061a0a9c034831d876a3402034c041054e0b6c669803313562fe4301860b169e068c460817700d20b4c4d6430d8432120c4d7421992ba24bc186814f063a0cf43c68218867b17cc4aa431d829e014c1da8d1b12b50c36186831c843308644b7431d837a11844a7430d829e014c18682db054e07ac669803f04050c364b983431329090640e82b281d700bc5ba811d0481037e16d80de800b017400280ea84e30474138407b80f60be4198829a861701741a2808e85bb120414982dc825f04bc078417d8dba05f43824237889a2d9c11b8468859b0b6c2268299059a0892182c1a9196e075a177c2ef04d50ba60b480f085ab356c22142c589ba0f0c1fb42b987120e442ac42b7840229fa157c3e317020c3c280422b841a0aba0efc2db089a120423485ab0b4a10ac0ef822a84130f9c2338c4d0411052616d844d04ae05245ec4299871a074c64940d7854e035a05ec2db089a023c05e809506ce319465a4287821e15041dc8286830f061c0c480d304750a1e1ba83790a7a0bbc186426b998a0ba41854245904206043fd417590f605d44224243907205dc439423194da2aa44d980031565086649d841f130d01ae19f806a8407255c4ac81db129d07364a7841f12a906f654882d301fd064e587841f15ed059e0b38b32830b0a8c69b416d8bf230745e2416b875a0cfc18e8ce082cf27c420f8b0482cb107c57c415b829e1e34547841f14cd04b63768a9a820f125c4da41038c06182c5a785c91a8206144f240ff94ca2a5400189a881c700044af40df8abe0ecc06f8c53058218541b5839c806300c44d040db800226ca063c2a3181a0cf4144400998fe2c3a002c34d069e33546464001801200040b3894f006e059416a80c6800300240b2800505aa00044b5802f018f04b43294029896a00a2059c2a3075d025616082b680db0d34036405185b60f5a023c34d199900d61828bd4805312bc01a401785b630da004c005070e269c5b2892e800b002406383e908e600140238017154a0e3c549401787fa25540178050800b0fa4239800506a6056c014802f002d00a6000897307fa25b200bccab00020474534400587d2005c0028c3b0546040c1f48ce3183e30ec1f782d9076a11cc5f7833f02da2f2462784690a6e064c2098182800b0fa423983b505b20b9c151809505aa06f40178bfb1956173408e8a69155a0014527401785b20ed41f4801707de30ec60f8ce30546040c19f8c231792321a00bc3e90076005c0d284ad024e140c0ae820311f5005e16c83b507d200ec239802917c60a1c1f0801708e62db40b58231067e07141818bc915e205741f8886310aa157423e8866805311cc0b582d9076a0fa41518231067e07142b18af102ba07c4014821917d20f8429984571882059437d4029867e2f240e28bef00760a0418180ff0042036c62080e3097a145c1b780b2802f)) (q (ReplayFast.packedGroup 6 0x20c526812905b61134155824d0052075c149806b149a026c40e81d506220784172880881370b6c02e809d170a097c172855903c202ec15f4029889a0b6c1e48b8d07da12dc04e80290a1e02a440e8295172a09ca041c003002e001c01a82db089a055c5b3802d1186049c00283c900fe1264139407f89320b22035c2e504c500d606e844d05b6230c64a846902ae0f9c1f683df01ee03d407480ed16e6019c0478035196a034c06580c300fe18740c6806a80ff07d440e82010ff22c32035c61d0312023201ac0350555019e02e80a903ea207435d869b0d6e1a5c348857d039500d60478033069e147c28c80a9103a0a540e182b6800f04a416d844d077e348c01a83db000e0f9c0d084690a7601d4033806b011d019e461805f0152019a03ac591085e0142033c8c300be20741a882f10ab22fdc06781d706aa10cc15940359a460efc09482ab078e00d429d85310a860efc16d844d00d2019c62c806b80ba02a440e82a080cf230c02f80a900cd01a629d82db089a164428180f102222192033c8c300be20741a882f1009215640eb80cf03c20d54159405f8c3a0d340d980f9101100d61e382db089a325423481df02ae0fb407b80f501d22d0c2ad803300ba02a440e86bb0d361a5c1038a748067230c047824903ae0a5c01580a105e9005e00182db089a334c019803b002e00d4113853702b22d9c215805f00a100d6226803b05b6334c15580350a8e016616d844d02b22d9c16283f703ae12e41264035889a00ec11340178006113416d8cd3077600d40628059054e0f9c234853706de0da400b8b6b0022015c2ac831f036e06ec2b682e880b3000c16d8035018a334c1dd844d055635a402c853706de08cc2ac405f8bfa15b202cc0031ad20b6c66982ab006a03241dd8c9502660164161858700d20dc202ccc95089a11a407b82db1186023c1808095052e028201ac00305b6113466983bb006a14dc0dc805907ce2d9c09980170022008467582f900ae1d740334017889a0b6c461808f002e02541a08367036603e4217880880b3000c16d844d007600d429b81b919a60eec1558d69078e017c13c805919d601a617c8067936a2eb45464059889a0b6c461805917c9017e6b482ab009a1d7402cc0f9017900d61dd8c9d08d200d41bc4057987a0772026c44d05b6230c6b4804d0eba0c04047404d889a0b6c46182ab1ad20f1c3ae8be480770eec684854b014e3274234803586821de2019c00305b6334c22683bb11860a1c087854105e6029c06480c503be05642d7855b0ac20f9c1f680ed0a060aac0d281a9060233540b4837f18b20bb41cf817902ee1b72005c04f14c5000e0198003076a002c68e80350076013402c802f00ce015c59b8ac1167a0b3c06f809b0676017c5a085bf0b8601a42e2405780ce013402c802f008200cc00183b51a3a00d401d800b023a2f1c2dc85c100d6037c24c805680d72afc02f8b2e80d318345df85e107520a341af406780b201340198003076a347401a803b155a010408e8bc70b6e31cc54a40598066000c1da8d1d006a26c202bcb3f00be2b12026c03300060ed468e895d006b00cc001800b006a00ec02c8057009a019c0348b750b862efc2df860d029e2f0c24b802f16722b0c1678ca7051a026c19d832b196101a6596841f1605019e02c80eb00ad0136017804101be053c5ba80eb1786170c2e28b2d157a2efc2f0804d03fe0ab45854057800600ec02c849700ae037c4aa4059892e01640018033007622a401a800b13d627bc4dc82cf06762ffc4ea4059800600ec06f849513cd00ee0198003076a0b841fa403580060ed4170833f006a00ec0e68b7501d616fc0338a9280af263420f89768077000c01a806b020d00d601981850005002e1da82e100ba02c4487834b195a047c1d081fb159600d400980c700e9000e0018aa700660b6c0058041000600ec01882a907d232d466983a300b20b4c020805700d20c5426186130c2a189c0d185d3187e057c03f8339070a03f4405407f99a22baa034cae702a630ca02cc9e9027a271201dc2d30016000c01d805900d22cdc65784c280d301a403ec4c30c2a068c5f04069805e09c45804059800626c201dc0330016000c1518d2300762ab4017811d182204da01dc9f7093227e2005c95d000700cc005803b000601a402c804107d22dd42df85c3169e2efc03e8b5319a2099203eccd115c901a601d800b00d22dd42df860d098606f2034c003007600cc4aa804505520b6c6698202800700ec005800300d203ac0b34069801600ec00180599312107c4b8400380161254169800314d100d616d83bb006900ee0198031001600ec4ac80eb154900ee00582d30076000c02c80eb14d1016624b8976807700cc1518d22801700cc16d800b081a00ec24b89f4807700cc005803105b610341f488a9092e27ac4a089c7040a1bb2018c4030165002e005849513e1002e01888a900160ce41698bff092a2742018c00b00660a8c4978497067201041698bff1a462752005c03305b6002c154840d19a6125c4f7400b935a00cc169807d00d2002c4f184c30c2a174c47689cc801700cc16d83bb0016239c01d8031074e016201dcc79006900c64f581f91371002e1dd82db001600c469a8137092a08b2005c083006600ec0e4815d024e00d400581f9133d01a615180691a46) (ReplayFast.packedGroup 6 0x5c2348b6705b603c40888d3f0666055c5d482ab003a14b4549401785b6113411282cd071a074c14c80dd0046325407a80ed00cd001600180091ad2001c1a98129089a005c0028469192606dc0d38081004a08dc526801a804b000c22682db002e00240028469192617f420481b7034e02042dd81af00ee092c287852316ce1f346b4800706a6230c06a83a305ca20ec02d895b057601040ab854914ba12f403682470199001600b8003001235a400383530252113416d88c3004a3254291850f1926092c03b84dd036e06bc0d385fd0b76096c0408409058a12f401680050072357c01a403987920d4c06a83a305ca00fc06686d505c60bf413f808f0c120cdc6454025802e000c0048d69000e0d4c09482db089a2f9c02f802500c202a402e808f00460d3401c40618006001c1a98009002e2f9c6b4805f004a04a416d844d02ae1cec2b681b7034e17f4040840907ee12ac00d405f88ce0b6c226884902c61cec011849f01ba055c03340259ad200940ac8467089a0b6c46180dd078e0fb407a8067011e008c0d7825b0c3a0902012c4670f9a055c11d873b09ca06740d3856c8037032c404401780120094003835300be2934001801716ce113416d811101e235a4094815902d206dc0d385bb063602043a7801b0ab20b9414e405f804a000c078801716ce088c291844d05b612042048111001235a400383531186055c11b85490a72049412c8169036e06bc0d384bd010201b40fb83a305ca20ec52e805b019a0d644ad405b86a604a4163813100b5005e01285230006113416d8481022203c40048d69000e0d4c4618467058a00b4093800500be02a414a801680bf00940018009000e0b6c226853900c206e402f40618006113416d88c3004a12041628467005a049c29c8cd5022203c40048d69000e0d4c094823502d206dc0d385bb010200d607d8b6b05e200d202fc44d05b6230c24082c508ce00b409380050a4604440788d69002d016e1a980590c4a00bc01b895280b304a45d58828802f0d4c094825902d206dc0d385bb010203541d182e5007e0b2406682fd002e228c6aa821504a500fe1a98129058e1fe40478253066e091431282fd06c10096001844d05b6120420480091ad2001c1a98c95004a00fc0ac404783860af415b4045819632d201fc003089a11a416d84810812001c1a980091ad200941fb84e509560444078812903ca0a540b4823b007306dc0d3831b010200d60658558804b11342348c9505b6044407888c301ba0fb407a80ed02ae019c0f2829502d2023c0e181af0c3a0af41928a7e802f22542bd88c48013000c2268d23002e002421a807508d10026001844d006a2d9c234854302b2000c22682db000e0d4c1df8017194a002401a846900ee150c2ad805b004a319c0398c6d0641009600b80031a460b6c226800706a604a41df8ca5006600d40eb843307b611a429d85430012156c461855901f21dac25e802500be0bda01ac00706a604a400183bf002e3294019844d05b6348c21581d6806706ec5fb8a44802f000c226801708d201a4001844d002e11a429d85431a460aac003835300b204a469182ab00521134234853b0a62150c1df82db11860f1c019848503ae06a406c810b009209340cd810105e2004462c403380ee0aac094840b052601842ac80c501f2078425e8047048100a669183bf00a216b414981c0802f000c69182ab077e001c1a981290792005c2ad803519e2164426b8ca30b32140c64a81ab034a06a4099803300520fdc25c831b0cce2d0c01f8039012e01143c689531a6a2fca022c0e7008a24fc12389de808b0d4c5d58119135a0e941c0403986a604a43fe8965008a0802019c44d05b6230c1e380e901ee335401981d7003e00641498322806b000c1df8d23002e0aac0038353025200d464a8d0f0a7600e402c4045813e0aec08c80e68073343c64a844d05b6230c0168127000a02a440e8039090a075c0d480d9189500e603b840b052601842ac81e1056500d62ad83bf05b6113423385af04ce030406780c90ab2192c5a1808d103a0b1c10b808e802f113416d81df00d2002614a85ac800f000c16d844d002e04a400380390106035c022800916ce0f245478c430a5a180c6498035036e069c2fe8a59028e0c7c2158b5710bd002602280170072000c226808301ae001c09482db0266119c004852d192606dc0d38d45063e2d5c04082d4808b005c01c8003089a020c06b800705b632542348133079200240228c430b7e16dc301803514b232f46688952810700e40038017153a12644f78b1f15da30244c9402b81520174047808b005501ae09489c1175624ec08d88468073001c00b812900060efc691803900d6150c03a80830a55017e03b84330802018402f80a90481020e001844d05b6119c215885303ae2fdc0c8406b877e348c2268c9508d210d40a64039800e000c69182ab0072150c29d80588073000c0038c950052056201ac9c113ba00e41054029889a11a469182ab077e0b6c13385af09ae0fdc12e8502800f005c001844d000e00a406b83e716ce04cc0048a67182e173c308812c80132c3c0048bad13c500a60018017000e00d422682db118635a454e8083005232d4065806b1076205c2dd810d19260ba2035c467171a12dc04e8005103a1a8a014c0170006001c01a8d69153a))) (q (q (ReplayFast.packedGroup 6 0x11a011c38d03a6008a01cc0691ad100d60be800b02fe1b42014c29b00521e4c19a8678805301ec1978688804b01dc14a401f8d6e0ca4355401d8f9a10943b986890ce619c4148868c8037088c3e680f0802f03942ac400b830205f2003c6ff003d001600182db089a00141da8d01000e002c217843500ca11a41878b56801734046b4855f00d2077a003c003000a0ed468080af05b6113400080070016005c04b80c50192006c09480a9034208dc1e4842b0872014415c808f0eba1b8c00e8657130a045c570401d938e275402789408037032405b80c5082e0ed4680837b089a11641a98093007617bc3ae8279003611a41b7829b0756126c314401b87ce05ec0ac8190802f000c002800700160ed46528d0105b6113400b81630182033c00d81290ab200742028cb716ce11a41178269149a06b200ec003076a15641898ca5015e0b6c2268051090a0ae40af808f058e345c158401b82da17ba00bc003000a001c00583b5194a02bc16d844d003611a400e8129002e207416481a10a92113c3ae803d004a012c5fb820f01dd005e0018005000e002c00e812900360ed468082db089a083400b802517ee00a421981d68053178c159401780060014003800b076a329416d844d002d00761da80af089a024c01d816d0eba17bc53f80bb05d609d200dc3b51a020b6c226842b00a212142fe801b025200945fb816880370ed4680842b00a21134049803b004e2bfc3ae820914fd002e22682db0013157c14a828e800f000c00280af0016006c0168003089a006c2348b67001604a400283b51a020aac00480af000e033c11782b9103a0b1c62c40078006006c0058129000a11341da8d01055600242b38007015e00740128bf7014608ac16480cd07520bf40b481750485009606a8b710ab10076001800b000a0ed468082ab000e02bc54e807f041a2a8a00dc00b02520014001844d076a340415580090aca001c16d88c30036031406482b90ab2316418b82930eba12140eb8ab10362042c66a86e31a6a055200dc00b02520014001844d076a340415580090aca001c05782db1186006c06782b90ab2316418b8293058e0a6c24281d705922e8c0d883a90dc633544b3401b801604a40028003089a0ed468082ab0012159400380af003a119c26e8b8d003600a401282c9019a0ea443482fd06c900961068025156100a664b844d024a33dc1e382390bda03ba012c2b308fe200200dc00b000a000c22683b51a020aac0048565000e00745c68467192e0f240948567015e0b6c461801b05921d7404782b9176e08845fb81e112ce1faa00ec3c9001604a40018005076a34041558007015e32545f3801d0ffa007c16483a90425007e0c08cc0803b04cc0058003000a0ed468082ab000e02bc54e801b103a0b24066815709ee16c4035401b841a09ca005c005000611341da8d01055600242b282db1186024c01d801f00162d9c23481590a8e0f1c00d80b706de17bc1a38293097a06c40eb401b8006113401d8093076a34040048567000e02bc0b685ef0092030405d81690eba09d41cf8a7f060e05843df400b8006113401d800501260ed468082ab000e002c06280b7019217bc3ae817b04f22fa4233819080170f24001844d000a024c008801900760ed468082ab0012159c00380af15fe05b42a384670bde199c02483f7024e030405d8169009a09d41cf827908de16c41834009876a0b6c24082dd052604a42ac80bb0c85001e038855f025200a2002c003089a002400280070016006c0fe84688037113406b82db055d002e16d844d01e20144088842908d221945ab400780060014004844d01ae001c1a982db0016007465a80d30746032c061801b16ce11a4221843d0266148c649811308fe35140ab8025006a027c0df8c2714e500d60948bab10ea05e4446402586a61a8c047833700c6016200dccb50f9a113406b82db118611641f383e307b200f400d802508ce324c0ec81a7173100963e6802517be1b2c0d3861d047a2072012c08f01221d9c164401b803611fc21682b2803b002400587cd0006001422680d7000e0d4c094801d004a0b6c2268033018a075c2ac8cb718da00b611b80a8804b000c0038009000a002c065801d889a035c1a9812905b6007403b884902c612d4011831900ba22cc16480cd05fa1e5c2be8792803b113406b812905b60b9401981d7196e11a4649824b036e069c69d401b8f9a02542fe808f19261aec34d86b705221a7a005c003089a0b6c14a800b003a011200bc52d1531002e0048003089a001406b800b08d2001c1a980f105b6044400d8a4d06322d9c094801d196a03440618016803b000c002844d0012035c00182db089a0b94296844f1531005e00b82bd017e15ec2ba888e802f000c16d844d002e09da00dc44d08d22d9c0d0825902d206dc0d38d450102110c17281f68017001400180510012113406b800706a60b6c1f3842b196a030c06580d10016056464a8a4d171a0c64289809d0a2a0244196400b80060014028842b196a032c06983e307ce113416d811101e2002c5c98168802f20bc296882b04fa0e0c59a400b88ce07941528168800b0024003835300060b6c2268d69000a005c5b384690266006c64981b5034e17f4208833302ae048c155801d135e29743c6800b12b5006e001844d000e0d4c0048d69000a) (ReplayFast.packedGroup 6 0x17c02882610132002c008803303f6008409786ad0d3e2e5c5ce40118002020a005c001003e02ac2488032800317fc00a836d05b202240138001015604ac01c8063032e01742b581e704a2002a000c0890bfe00541b683b10022007453f80630272008467582f9175a00a468e8bf5000200aa010c3b1196a008400885ff01921d740408c3d061210d45c88034803b17fc00a836d0282015c03b801d1782079c04c80c9078a1d1c2df8179010d015e1d885ff002a0db4044806f02820044130805719d62f0417c8bad00c234745fa805b0003000427b86b680af0ec465a8021002217fc064875d0e0a020421a805702b101be01c805d04c22f040f380c90e8d009e04485ff002a0db467080b5004e04bc031803900ba09845e081e701721d1a013c0890bfe00541b683b1067e02ac01c8063032e01740f38099001603241bb8576802b0b6401381f104aa3382005c3b1001621742c7885a80170db416c812b07620cfc005808f0bfe056423184651a021ecc5e28079016e3384037856b002a069c1088085056902460a88104811b1f7c0998cbd0f86170c160860701e611a2045cc29027200ca009c2cb00250226248806c8107124400f40818a1a1e745f440018002087203fc0010fdd01ee000899a80ef000450e4075800228fa039c001142d01b60008a1080d700045044069800227ea033c001140101960008a3a80c7000451840618002285202fc001142501760008a1a80b7000450c4059800228b2028c0011441013e0008a22809b0004512404b80022812024c001146d011e0008944808b00044fe4041800228f201fc001140500f60008a0a8077000450740398002290a019c001144d00b60008a40805700045174029800228aa012c00113fd008e0008942803f0004514401d8002252200dc0011465005e0008a0c80270c5447581ee801b0004503400b811e087c1cb83490a2e023a004c44d00123472003c2a90639001602a826d0c362fe2001c139005e0b4419c861f189200345aa4001800a001c00180010016010400b83e90025005e00b8005001600bc001800115522a5c5578a6d02e6176a00bc00b000e005c001800105460b5c61d801b024a02b45578ab7023a20fa007c489001e0fa4154825705ae329414f829d19a60ed4090401b877e0b9a003c00700160014017801b17f2182c0d188c10c062d3c3c6800300022aa40b88b588037002c002801b0082000c0008012803700140058017000600045508aa9003229f40a5813b0ca500661dd854b02ae08fc0538bbd193a129404440178002000c1184013986a297a005c00301c5001e00080031515001606d80038006001c16d800500162f6401c844d05b62f6465a82a308d20fac1828502801711341df84fd0013122448680110039001e002800305b611340038023196a2f6415180090036004c00b801100162d9c14581d100220b6c65a8bd900160a2c5b380af089a0a8c00d8019180e08bc3ae826b05920bb400f400b87de119c140812500521b8c067800a80330b0c0fd80af196a0a8c16d8bd9089a230c2ff85f906060a040b58b6702b2338c0c1847f003219746ac8bd1032a33ea00cc2c30732007c06080bb0eba0e7c53f8a5101320c1a00bc0af089a32d46858019005a113468582db18820bbc65a801916ce113468581c705b6310405782a317b2307c09280170666207469f81d507220ae43f580cf041a34d44cc4017824a02bc117801717ee2f3412787eb02d2259c69a82b312b6067c0f140198546113416d88c30506012c63e40138006113416d8007000a008c5ec8cb50546006c0048299002600645b380c503a200a200dc4b30a1e34fa00cc0030046004c0628005196a0a8c16d844d1882006401e40138006002416d8005004632d4151800717b2113414c801300220174012828b0eba109400f82c900ba152c1758a7e8027000c003800905b600140118cb505462f64226829916ce006c6208095028a0064177828b0ab200cc00980bb082202346a5401980060b6c002802317b232d41518009089a3104003829916ce152c1b38c1f02b1002600182db089a002400380030a82150c0028023196a0a8c16d844d0076031401e8b6b18820064008802a807b051417785588077001c00185410a8600140118cb505460b6c226803b00ba00f4212881d003f007c356403d805201cc01e403b800e000c2a0800505b6113462082ef0006001401182db196a0a8c2268c41028a2f6460f81250fd634d409a895a8047001c0028003003a004424482e518760a240698467024a00d200ec3bf076a0eec16d844d1882027417280d30196007401182ef0509008e16d844d07ca008a00ec095089a0b6c4618409003a0bbc32a401d87d6119c5c68c970c3a31a45f682f11935001e0028003089a0b6c4618c9508d224341f7801d196a0a8c141828117ce0e340e9803b058600a43718371018a033c00389668077310402585191a8615b40a281c10b5d00760028003089a11a41ee83eb07de243464a82db08b20eec1da83bf007600440ac82e5116e034c06580d1030e00fc00e838c807f004400c82db018e0a7201ec05d0042004400c802b103a22ca01dc003089a0b6c461800507760ed41df8c4108d2243401180d301960a8c23483ef05de3034007829d09760bc418d8c690356146428f8b790476)) (q (ReplayFast.packedGroup 4 0x152c0338025029631245d68c39184e171c2df82f9099e04542d9860d1806063c03481ed07a5001e03d8023079e011400c806702962eb461c82f907921264659806c800b12640364003803600ec001848f0079000e00b800700f6008c02a803b000600140218339074a202c23a8012800b003c0254003804600ec03d8017000e0b4419c802f074a000c5fc80050c46182c22285230b9230c2001c007004600ec03d8003009d001e0358001800e00fc000807b00170bf45d681390049001e03d8023001600440038b5b0115001e003803c8023001c01e800b0022123c032401185b2331a005c00b076a32d41518023000e00f40258043185230d409981cf0089002e00583b51a3a00f424a80168017006c00b400180f6008c0088017002a0004005813f0079002e005801b891a00ea005c00b00e2000200ac011001600040e28af1002e1334029803f0002012c1518d0d091600ea008c00b00020cfc62a85410bfe320c1db82d90d062f2406480b70b5e0e642ee817b1766308c114818b190d002e03d800b02720132005c07b0016006c03f8bac8017000409f80410016125403a400b808e00bc000813f00821a0c151848f009200b45f0821b015e16e402c80730b82050a000c00d00f6000424b806c8003005c1d8833f0bfe00541b68001003e) (q (ReplayFast.packedGroup 3 0x1c0064003800e003401f8003001e008c004803d00f6009409c8c2900960a8c6918004801f008c03580170672003c025826f0596130c3078c750049003e00b8031092a00f2003c00f000e004415482db0bd205240368497002d0046011801100f60004035807d00790046025800705460eec65a800f8776001c007804b05460b5c173400f8076003c0528b5b0045003e000806b0076029400383150046024401e811707d20112003c03f000e005c00d800700f6005c007801100a600f2008c3bb000201ac68d802303d2012a007c07b029e2f4a003c3bb000201ac03d803708b2008c003803d194a012c1658b5f011a) (ReplayFast.packedGroup 0 0x403d80030016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18613 : (runProg 6 (evenMask 217) (s18613,get4 s18613 0) p18613).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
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
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h10 h24 h36 h38 h44 h56 h72 h74 h80 h85 h102 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u104 (R u80 (R u72 Z388 72) 80) 104)
  have u70 := (R u104 (R u80 (R u72 Z394 72) 80) 104)
  have u68 := (R u104 (R u80 (R u72 Z397 72) 80) 104)
  have u88 := (R u104 (R u80 (R u72 Z399 72) 80) 104)
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s18613 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5083,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1504,(R (R (R Z7042 u10 10) u71 71) u74 74),Z1504,Z1504⟩,Z2621,Z3620⟩,⟨⟨(R (R (R Z615 u68 68) u74 74) u108 108),Z5601,(R (R (R Z615 u68 68) u74 74) u108 108),(R (R (R Z615 u68 68) u74 74) u108 108)⟩,⟨Z1752,(R (R Z7248 u10 10) u74 74),Z1752,Z1752⟩,(R Z2853 u120 120),Z4096⟩,⟨⟨Z933,(R (R Z6219 u10 10) u74 74),Z933,Z933⟩,⟨(R Z2142 u10 10),(R Z7602 u85 85),(R Z2142 u10 10),(R Z2142 u10 10)⟩,(R Z3101 u108 108),Z4320⟩,⟨⟨(R u56 (R u24 Z1219 24) 56),(R Z6844 u68 68),(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,Z2392,Z3277,(R Z4580 u36 36)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5139,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1531,(R (R Z7096 u71 71) u85 85),Z1531,Z1531⟩,(R u56 Z2658 56),Z3713⟩,⟨⟨(R (R Z694 u10 10) u16 16),Z5752,(R (R Z694 u10 10) u16 16),(R (R Z694 u10 10) u16 16)⟩,⟨Z1817,(R (R Z7281 u10 10) u74 74),Z1817,Z1817⟩,(R u57 Z2924 57),Z4148⟩,⟨⟨(R (R Z1036 u68 68) u88 88),Z6556,(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨Z2222,Z7759,Z2222,Z2222⟩,Z3155,Z4390⟩,⟨⟨(R u27 Z1368 27),(R (R (R Z6903 u10 10) u70 70) u74 74),(R u27 Z1368 27),(R u27 Z1368 27)⟩,Z2434,Z3306,Z4632⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5381 u36 36),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u27 Z1554 27),(R Z7161 u71 71),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R Z2696 u120 120),Z3835⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z5793,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u101 Z1901 101),Z7392,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u57 Z2947 57),Z4192⟩,⟨⟨Z1103,(R (R Z6730 u68 68) u70 70),Z1103,Z1103⟩,⟨(R u101 Z2307 101),Z7850,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3198,Z4460⟩,⟨⟨(R u91 Z1393 91),(R Z6953 u70 70),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u57 Z2490 57),Z3373,Z4688⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R Z5465 u36 36),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u24 Z1621 24),(R (R Z7214 u10 10) u74 74),(R u24 Z1621 24),(R u24 Z1621 24)⟩,Z2784,Z3882⟩,⟨⟨Z896,(R Z6018 u68 68),Z896,Z896⟩,⟨(R u101 Z1998 101),Z7530,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2979 121),(R Z4276 u36 36)⟩,⟨⟨(R u24 Z1151 24),(R (R (R Z6763 u10 10) u68 68) u74 74),(R u24 Z1151 24),(R u24 Z1151 24)⟩,(R Z2353 u38 38),Z3246,Z4530⟩,⟨⟨(R u91 Z1428 91),(R Z6998 u70 70),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2577,Z3524,(R Z5018 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z5090,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1508,(R (R (R Z7048 u10 10) u71 71) u74 74),Z1508,Z1508⟩,Z2632,Z3637⟩,⟨⟨Z644,(R Z5671 u36 36),Z644,Z644⟩,⟨(R Z1761 u102 102),(R (R Z7254 u10 10) u74 74),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R Z2857 u120 120),Z4110⟩,⟨⟨(R u27 Z954 27),Z6362,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z2165 u74 74) u108 108),Z7695,(R (R Z2165 u74 74) u108 108),(R (R Z2165 u74 74) u108 108)⟩,(R u57 Z3106 57),(R Z4332 u36 36)⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),(R Z6851 u68 68),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2411,(R u56 Z3281 56),Z4594⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5148 u36 36),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1538,(R (R Z7106 u71 71) u85 85),Z1538,Z1538⟩,Z2675,Z3761⟩,⟨⟨(R (R Z722 u70 70) u74 74),(R Z5765 u36 36),(R (R Z722 u70 70) u74 74),(R (R Z722 u70 70) u74 74)⟩,⟨(R u104 Z1856 104),(R (R Z7285 u10 10) u74 74),(R u104 Z1856 104),(R u104 Z1856 104)⟩,(R u121 Z2932 121),Z4156⟩,⟨⟨(R (R Z1041 u68 68) u88 88),Z6566,(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,⟨(R u44 Z2229 44),Z7763,(R u44 Z2229 44),(R u44 Z2229 44)⟩,Z3180,Z4404⟩,⟨⟨(R u91 Z1380 91),(R (R (R Z6908 u10 10) u70 70) u74 74),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u44 Z2447 44),Z3313,Z4650⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5388,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u27 Z1571 27),(R (R Z7178 u10 10) u74 74),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u37 Z2710 37),Z3859⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z5822,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1958,(R Z7491 u85 85),Z1958,Z1958⟩,(R u57 Z2951 57),Z4228⟩,⟨⟨(R u24 Z1108 24),(R (R Z6747 u68 68) u71 71),(R u24 Z1108 24),(R u24 Z1108 24)⟩,(R u101 Z2316 101),Z3202,Z4472⟩,⟨⟨(R u27 Z1397 27),(R (R Z6961 u70 70) u85 85),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2541,Z3380,Z4704⟩⟩,⟨⟨⟨(R Z323 u8 8),Z5474,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1654 u88 88),(R (R (R Z7223 u10 10) u74 74) u85 85),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R (R Z2800 u102 102) u120 120),Z4050⟩,⟨⟨Z916,(R (R Z6050 u70 70) u85 85),Z916,Z916⟩,⟨Z2064,Z7552,Z2064,Z2064⟩,(R u57 (R u27 Z3003 27) 57),Z4286⟩,⟨⟨(R (R (R Z1195 u71 71) u85 85) u88 88),(R Z6805 u68 68),(R (R (R Z1195 u71 71) u85 85) u88 88),(R (R (R Z1195 u71 71) u85 85) u88 88)⟩,Z2365,Z3258,Z4544⟩,⟨⟨Z1461,(R Z7006 u70 70),Z1461,Z1461⟩,Z2583,Z3566,Z5026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5116,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1513,(R (R (R Z7052 u10 10) u71 71) u74 74),Z1513,Z1513⟩,Z2644,Z3645⟩,⟨⟨Z668,(R Z5716 u36 36),Z668,Z668⟩,⟨(R Z1789 u36 36),(R (R Z7260 u10 10) u74 74),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u56 (R u24 Z2868 24) 56),Z4126⟩,⟨⟨(R u91 Z980 91),(R Z6410 u85 85),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R Z2169 u74 74) u108 108),Z7736,(R (R Z2169 u74 74) u108 108),(R (R Z2169 u74 74) u108 108)⟩,(R u121 Z3136 121),Z4348⟩,⟨⟨Z1329,(R Z6871 u68 68),Z1329,Z1329⟩,Z2420,Z3291,Z4604⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5175,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1543,(R Z7126 u71 71),Z1543,Z1543⟩,Z2682,Z3778⟩,⟨⟨(R u80 Z754 80),(R Z5774 u36 36),(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u37 Z1885 37),(R (R Z7289 u10 10) u74 74),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2937 121),Z4166⟩,⟨⟨Z1067,(R (R Z6715 u68 68) u70 70),Z1067,Z1067⟩,⟨(R u44 Z2236 44),Z7785,(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z3186,Z4424⟩,⟨⟨(R u91 Z1384 91),(R (R (R Z6914 u10 10) u70 70) u74 74),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u80 Z2465 80),Z3322,Z4664⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z5400,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u91 Z1586 91),(R (R Z7187 u10 10) u74 74),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u101 Z2734 101),Z3866⟩,⟨⟨(R u80 (R u72 Z821 72) 80),(R (R Z5954 u68 68) u70 70),(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨(R u37 Z1972 37),(R Z7498 u85 85),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 Z2955 57),Z4254⟩,⟨⟨Z1112,(R (R (R Z6753 u10 10) u68 68) u74 74),Z1112,Z1112⟩,Z2325,Z3209,Z4496⟩,⟨⟨(R u27 Z1403 27),(R (R Z6967 u70 70) u85 85),(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2562,Z3386,Z4728⟩⟩,⟨⟨⟨(R u27 Z518 27),Z5507,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z7238 u10 10) u74 74),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R (R Z2805 u102 102) u120 120),Z4074⟩,⟨⟨Z925,(R Z6130 u71 71),Z925,Z925⟩,⟨(R u121 Z2102 121),(R Z7585 u85 85),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 (R u91 Z3038 91) 121),Z4296⟩,⟨⟨(R u24 Z1202 24),(R (R Z6813 u68 68) u85 85),(R u24 Z1202 24),(R u24 Z1202 24)⟩,(R Z2376 u102 102),Z3264,(R Z4556 u36 36)⟩,⟨⟨(R Z1495 u85 85),(R Z7027 u70 70),(R Z1495 u85 85),(R Z1495 u85 85)⟩,Z2587,Z3589,Z5064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5135,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1517,(R Z7064 u71 71),Z1517,Z1517⟩,(R u56 Z2648 56),Z3663⟩,⟨⟨Z679,Z5736,Z679,Z679⟩,⟨Z1808,(R (R Z7264 u10 10) u74 74),Z1808,Z1808⟩,(R u56 (R u24 Z2877 24) 56),Z4140⟩,⟨⟨(R u24 Z1002 24),Z6534,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R Z2217 u108 108),Z7740,(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u121 Z3143 121),Z4368⟩,⟨⟨Z1355,(R Z6880 u68 68),Z1355,Z1355⟩,Z2430,Z3297,Z4616⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5364,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1547,(R Z7141 u71 71),Z1547,Z1547⟩,Z2689,Z3787⟩,⟨⟨(R u80 Z806 80),(R Z5782 u36 36),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u101 Z1896 101),Z7357,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2942 121),Z4180⟩,⟨⟨(R u24 Z1098 24),(R (R Z6722 u68 68) u70 70),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u37 Z2278 37),Z7793,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3193,Z4440⟩,⟨⟨(R u91 Z1389 91),(R Z6931 u70 70),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u104 Z2475 104),Z3352,Z4676⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z5432,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z1596 91),(R (R Z7209 u10 10) u74 74),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2753,Z3876⟩,⟨⟨(R u65 Z859 65),(R (R Z5978 u68 68) u85 85),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u104 (R u101 Z1986 101) 104),Z7522,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,(R u121 Z2975 121),Z4264⟩,⟨⟨(R (R (R Z1142 u70 70) u85 85) u88 88),(R (R (R Z6759 u10 10) u68 68) u74 74),(R (R (R Z1142 u70 70) u85 85) u88 88),(R (R (R Z1142 u70 70) u85 85) u88 88)⟩,Z2345,Z3234,Z4520⟩,⟨⟨(R u91 Z1423 91),(R Z6983 u70 70),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2568,Z3456,Z4959⟩⟩,⟨⟨⟨(R u91 Z558 91),(R Z5550 u36 36),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1712,(R (R Z7244 u10 10) u74 74),Z1712,Z1712⟩,(R u56 Z2813 56),Z4086⟩,⟨⟨Z929,(R (R Z6196 u10 10) u74 74),Z929,Z929⟩,⟨Z2117,(R Z7592 u85 85),Z2117,Z2117⟩,Z3074,Z4312⟩,⟨⟨(R u56 (R u24 Z1210 24) 56),(R Z6835 u68 68),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,(R Z2381 u102 102),(R u56 Z3272 56),(R Z4566 u36 36)⟩,⟨⟨Z1500,(R Z7035 u70 70),Z1500,Z1500⟩,Z2592,Z3614,(R Z5078 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5085,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1505,(R (R (R Z7043 u10 10) u71 71) u74 74),Z1505,Z1505⟩,Z2626,Z3632⟩,⟨⟨Z621,(R Z5616 u36 36),Z621,Z621⟩,⟨Z1754,(R (R Z7251 u10 10) u74 74),Z1754,Z1754⟩,(R Z2854 u120 120),Z4098⟩,⟨⟨Z934,(R (R Z6220 u10 10) u74 74),Z934,Z934⟩,⟨Z2148,(R Z7619 u85 85),Z2148,Z2148⟩,(R Z3102 u108 108),Z4324⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),(R Z6845 u68 68),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2401,(R u56 Z3278 56),(R Z4584 u36 36)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5141,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1535,(R (R Z7097 u71 71) u85 85),Z1535,Z1535⟩,(R u56 Z2660 56),Z3746⟩,⟨⟨(R u80 Z700 80),(R Z5758 u36 36),(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R u104 Z1845 104),(R (R Z7282 u10 10) u74 74),(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R u57 Z2929 57),(R Z4150 u36 36)⟩,⟨⟨(R Z1037 u88 88),Z6558,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u44 Z2224 44),Z7760,(R u44 Z2224 44),(R u44 Z2224 44)⟩,Z3158,Z4394⟩,⟨⟨(R u27 Z1377 27),(R (R (R (R Z6904 u10 10) u70 70) u74 74) u85 85),(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2435,Z3309,Z4640⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5382,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u27 Z1559 27),(R Z7172 u71 71),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R Z2699 u120 120),Z3837⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z5799,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u101 Z1902 101),Z7394,(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u57 Z2948 57),Z4212⟩,⟨⟨Z1105,(R (R (R (R Z6731 u10 10) u68 68) u71 71) u74 74),Z1105,Z1105⟩,(R u101 Z2310 101),Z3199,Z4464⟩,⟨⟨Z1394,(R Z6954 u70 70),Z1394,Z1394⟩,(R u121 Z2516 121),Z3375,Z4690⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),(R Z5468 u36 36),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R Z1629 u16 16),(R (R (R Z7217 u10 10) u74 74) u85 85),(R Z1629 u16 16),(R Z1629 u16 16)⟩,Z2786,Z3883⟩,⟨⟨Z898,(R Z6026 u68 68),Z898,Z898⟩,⟨(R u104 (R u72 Z2044 72) 104),Z7533,(R u104 (R u72 Z2044 72) 104),(R u104 (R u72 Z2044 72) 104)⟩,(R u121 Z2980 121),Z4278⟩,⟨⟨(R u24 Z1152 24),(R (R Z6793 u68 68) u85 85),(R u24 Z1152 24),(R u24 Z1152 24)⟩,(R Z2354 u38 38),Z3247,Z4532⟩,⟨⟨(R u91 Z1429 91),(R Z7003 u70 70),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2578,Z3525,(R Z5020 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5091,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1510,(R (R (R Z7049 u10 10) u71 71) u74 74),Z1510,Z1510⟩,Z2639,Z3641⟩,⟨⟨Z651,Z5691,Z651,Z651⟩,⟨(R Z1763 u102 102),(R (R Z7255 u10 10) u74 74),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u56 Z2860 56),Z4112⟩,⟨⟨(R u91 Z967 91),Z6364,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R Z2166 u74 74) u108 108),Z7701,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,(R u57 Z3112 57),Z4336⟩,⟨⟨(R u121 (R u91 Z1295 91) 121),(R Z6853 u68 68),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2414,(R u56 Z3282 56),Z4596⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5149 u36 36),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1539,(R Z7118 u71 71),Z1539,Z1539⟩,Z2676,Z3763⟩,⟨⟨Z724,(R Z5767 u36 36),Z724,Z724⟩,⟨(R (R Z1868 u68 68) u108 108),(R (R Z7286 u10 10) u74 74),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,(R u121 Z2933 121),Z4158⟩,⟨⟨Z1063,Z6568,Z1063,Z1063⟩,⟨(R u44 Z2230 44),Z7766,(R u44 Z2230 44),(R u44 Z2230 44)⟩,Z3181,Z4412⟩,⟨⟨(R u91 Z1381 91),(R (R (R Z6911 u10 10) u70 70) u74 74),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R (R Z2459 u16 16) u40 40),(R Z3314 u120 120),Z4652⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z5390,(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,⟨(R u91 Z1580 91),(R (R Z7179 u10 10) u74 74),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u37 Z2716 37),Z3860⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z5850,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u37 Z1969 37),(R Z7492 u85 85),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u57 Z2952 57),Z4230⟩,⟨⟨(R u24 Z1109 24),(R (R (R Z6748 u10 10) u68 68) u74 74),(R u24 Z1109 24),(R u24 Z1109 24)⟩,(R u101 Z2317 101),Z3204,(R Z4476 u36 36)⟩,⟨⟨(R u27 Z1398 27),(R (R Z6962 u70 70) u85 85),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2547,Z3382,Z4708⟩⟩,⟨⟨⟨(R Z324 u8 8),Z5478,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1659,(R (R (R Z7224 u10 10) u74 74) u85 85),Z1659,Z1659⟩,(R (R Z2802 u102 102) u120 120),Z4052⟩,⟨⟨Z920,(R (R Z6052 u70 70) u85 85),Z920,Z920⟩,⟨(R u57 Z2067 57),Z7554,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 (R u27 Z3012 27) 57),Z4288⟩,⟨⟨(R (R (R Z1197 u71 71) u85 85) u88 88),(R (R Z6808 u68 68) u85 85),(R (R (R Z1197 u71 71) u85 85) u88 88),(R (R (R Z1197 u71 71) u85 85) u88 88)⟩,Z2367,Z3259,Z4546⟩,⟨⟨Z1467,(R Z7008 u70 70),Z1467,Z1467⟩,Z2584,Z3569,Z5029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5125,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1514,(R (R Z7055 u71 71) u85 85),Z1514,Z1514⟩,Z2645,Z3647⟩,⟨⟨Z669,Z5718,Z669,Z669⟩,⟨Z1799,(R (R Z7261 u10 10) u74 74),Z1799,Z1799⟩,(R u56 Z2870 56),Z4128⟩,⟨⟨Z989,(R Z6412 u85 85),Z989,Z989⟩,⟨Z2170,Z7737,Z2170,Z2170⟩,(R u121 Z3137 121),Z4352⟩,⟨⟨(R Z1330 u10 10),(R Z6873 u68 68),(R Z1330 u10 10),(R Z1330 u10 10)⟩,Z2421,Z3293,Z4610⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5180,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1544,(R Z7131 u71 71),Z1544,Z1544⟩,Z2683,Z3783⟩,⟨⟨(R u80 Z757 80),(R Z5776 u36 36),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z7290 u10 10) u74 74),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u121 Z2939 121),Z4168⟩,⟨⟨Z1095,(R (R Z6717 u68 68) u70 70),Z1095,Z1095⟩,⟨(R u44 Z2239 44),Z7787,(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3187,Z4428⟩,⟨⟨(R u91 Z1385 91),(R (R (R Z6915 u10 10) u70 70) u74 74),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u104 Z2469 104),Z3326,Z4666⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z5401,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u91 Z1590 91),(R (R (R Z7202 u10 10) u74 74) u85 85),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u101 Z2738 101),Z3868⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R Z5956 u68 68) u70 70),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u37 Z1973 37),Z7512,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u57 Z2956 57),Z4256⟩,⟨⟨Z1114,(R (R (R Z6754 u10 10) u68 68) u74 74),Z1114,Z1114⟩,Z2329,Z3211,Z4504⟩,⟨⟨(R u27 Z1404 27),(R (R Z6968 u70 70) u85 85),(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2563,Z3390,Z4732⟩⟩,⟨⟨⟨(R u91 Z548 91),Z5533,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z7239 u10 10) u74 74),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2806,Z4078⟩,⟨⟨Z926,(R (R (R Z6182 u10 10) u74 74) u85 85),Z926,Z926⟩,⟨(R u121 Z2106 121),(R Z7586 u85 85),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 (R u91 Z3040 91) 121),Z4302⟩,⟨⟨(R u56 (R u24 Z1205 24) 56),(R (R Z6814 u68 68) u85 85),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,(R Z2377 u102 102),(R u56 Z3266 56),(R Z4558 u36 36)⟩,⟨⟨Z1496,(R Z7028 u70 70),Z1496,Z1496⟩,Z2588,Z3591,Z5070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5136,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1519,(R Z7066 u71 71),Z1519,Z1519⟩,Z2651,Z3665⟩,⟨⟨Z680,Z5737,Z680,Z680⟩,⟨Z1812,(R (R Z7278 u10 10) u74 74),Z1812,Z1812⟩,(R u56 (R Z2880 u40 40) 56),Z4142⟩,⟨⟨Z1005,Z6550,Z1005,Z1005⟩,⟨(R Z2219 u108 108),Z7754,(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 Z3144 121),Z4372⟩,⟨⟨(R Z1356 u74 74),(R (R (R (R Z6884 u10 10) u70 70) u71 71) u74 74),(R Z1356 u74 74),(R Z1356 u74 74)⟩,Z2431,Z3300,Z4624⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5376 u36 36),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1549,(R Z7143 u71 71),Z1549,Z1549⟩,Z2693,Z3823⟩,⟨⟨(R u80 (R u72 Z808 72) 80),(R Z5787 u36 36),(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R u101 Z1897 101),Z7358,(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u121 Z2944 121),Z4182⟩,⟨⟨(R u24 Z1099 24),(R (R Z6725 u68 68) u70 70),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u37 Z2285 37),Z7834,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3195,Z4446⟩,⟨⟨(R u91 Z1390 91),(R (R Z6946 u70 70) u85 85),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u104 (R u80 Z2476 80) 104),Z3353,Z4682⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z5443,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨(R u91 Z1597 91),(R (R Z7210 u10 10) u74 74),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u56 Z2764 56),Z3879⟩,⟨⟨(R u65 Z866 65),(R Z5986 u68 68),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u104 (R u101 Z1987 101) 104),Z7525,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,(R u121 Z2976 121),Z4268⟩,⟨⟨(R (R (R Z1144 u70 70) u85 85) u88 88),(R (R (R Z6760 u10 10) u68 68) u74 74),(R (R (R Z1144 u70 70) u85 85) u88 88),(R (R (R Z1144 u70 70) u85 85) u88 88)⟩,Z2348,Z3239,Z4524⟩,⟨⟨(R u91 Z1424 91),(R Z6988 u70 70),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2571,Z3465,Z4963⟩⟩,⟨⟨⟨Z565,Z5552,Z565,Z565⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z7245 u10 10) u74 74),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R u56 Z2815 56),Z4088⟩,⟨⟨Z930,(R (R Z6210 u10 10) u74 74),Z930,Z930⟩,⟨(R u44 Z2119 44),(R Z7593 u85 85),(R u44 Z2119 44),(R u44 Z2119 44)⟩,Z3089,Z4314⟩,⟨⟨(R u24 Z1212 24),(R Z6839 u68 68),(R u24 Z1212 24),(R u24 Z1212 24)⟩,Z2382,(R u56 Z3273 56),(R Z4568 u36 36)⟩,⟨⟨Z1501,(R (R (R Z7037 u10 10) u71 71) u74 74),Z1501,Z1501⟩,Z2594,Z3615,Z5079⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5086,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1506,(R (R (R Z7044 u10 10) u71 71) u74 74),Z1506,Z1506⟩,Z2627,Z3633⟩,⟨⟨Z628,Z5636,Z628,Z628⟩,⟨(R Z1759 u102 102),(R (R Z7252 u10 10) u74 74),(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R Z2855 u120 120),Z4100⟩,⟨⟨Z935,Z6292,Z935,Z935⟩,⟨Z2160,(R Z7623 u85 85),Z2160,Z2160⟩,(R Z3103 u108 108),Z4326⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),(R Z6847 u68 68),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2403,(R u56 Z3279 56),(R Z4588 u36 36)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5145,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1536,(R (R Z7101 u71 71) u85 85),Z1536,Z1536⟩,Z2662,Z3749⟩,⟨⟨(R u80 Z701 80),(R Z5760 u36 36),(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1847,(R (R Z7283 u10 10) u74 74),Z1847,Z1847⟩,(R u121 Z2930 121),(R Z4152 u36 36)⟩,⟨⟨(R (R Z1038 u68 68) u88 88),Z6562,(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨(R u44 Z2226 44),Z7761,(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z3178,Z4398⟩,⟨⟨(R u91 Z1378 91),(R (R (R Z6906 u10 10) u70 70) u74 74),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u44 Z2436 44),(R Z3311 u120 120),Z4644⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5383,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u27 Z1560 27),(R (R (R Z7175 u10 10) u74 74) u85 85),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2700,Z3854⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z5815,(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨(R u101 Z1903 101),Z7396,(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u57 Z2949 57),(R Z4216 u36 36)⟩,⟨⟨(R u24 Z1106 24),(R (R Z6742 u68 68) u71 71),(R u24 Z1106 24),(R u24 Z1106 24)⟩,(R u101 Z2311 101),Z3200,Z4468⟩,⟨⟨(R u27 Z1395 27),(R Z6956 u70 70),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u121 Z2529 121),Z3376,Z4692⟩⟩,⟨⟨⟨(R Z272 u38 38),(R Z5470 u36 36),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u80 Z1635 80),(R (R (R Z7218 u10 10) u74 74) u85 85),(R u80 Z1635 80),(R u80 Z1635 80)⟩,Z2788,Z3884⟩,⟨⟨Z901,(R (R (R Z6034 u10 10) u70 70) u74 74),Z901,Z901⟩,⟨(R u104 (R u72 Z2055 72) 104),Z7534,(R u104 (R u72 Z2055 72) 104),(R u104 (R u72 Z2055 72) 104)⟩,(R u121 Z2981 121),Z4280⟩,⟨⟨(R u24 Z1158 24),(R Z6795 u68 68),(R u24 Z1158 24),(R u24 Z1158 24)⟩,Z2358,Z3251,Z4536⟩,⟨⟨Z1447,(R Z7004 u70 70),Z1447,Z1447⟩,Z2579,Z3563,Z5021⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5104,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1511,(R (R (R Z7050 u10 10) u71 71) u74 74),Z1511,Z1511⟩,Z2641,Z3642⟩,⟨⟨Z665,(R Z5708 u36 36),Z665,Z665⟩,⟨(R Z1787 u36 36),(R (R Z7256 u10 10) u74 74),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u56 (R u24 Z2863 24) 56),Z4114⟩,⟨⟨(R u91 Z971 91),Z6390,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R Z2167 u74 74) u108 108),Z7719,(R (R Z2167 u74 74) u108 108),(R (R Z2167 u74 74) u108 108)⟩,(R u57 Z3118 57),Z4344⟩,⟨⟨(R u121 (R u91 Z1296 91) 121),(R Z6855 u68 68),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2415,Z3283,Z4598⟩⟩,⟨⟨⟨Z35,(R Z5154 u36 36),Z35,Z35⟩,⟨Z1540,(R Z7122 u71 71),Z1540,Z1540⟩,Z2677,Z3775⟩,⟨⟨Z739,(R Z5771 u36 36),Z739,Z739⟩,⟨(R u37 Z1880 37),(R (R Z7287 u10 10) u74 74),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 Z2934 121),Z4162⟩,⟨⟨Z1065,Z6662,Z1065,Z1065⟩,⟨(R u44 Z2233 44),Z7783,(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3182,Z4416⟩,⟨⟨(R u91 Z1382 91),(R (R (R Z6912 u10 10) u70 70) u74 74),(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R u104 Z2463 104),(R Z3315 u120 120),Z4656⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z5394,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u91 Z1584 91),(R (R Z7182 u10 10) u74 74),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u101 Z2729 101),Z3861⟩,⟨⟨(R u80 Z819 80),Z5851,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u37 Z1970 37),(R Z7495 u85 85),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u57 Z2953 57),Z4244⟩,⟨⟨(R u24 Z1110 24),(R (R (R Z6750 u10 10) u68 68) u74 74),(R u24 Z1110 24),(R u24 Z1110 24)⟩,(R u101 Z2320 101),Z3206,Z4488⟩,⟨⟨(R u27 Z1400 27),(R (R Z6965 u70 70) u85 85),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2553,Z3384,Z4722⟩⟩,⟨⟨⟨(R u65 Z450 65),Z5491,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R (R Z7225 u10 10) u74 74) u85 85),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R (R Z2803 u102 102) u120 120),Z4064⟩,⟨⟨Z922,(R Z6058 u70 70),Z922,Z922⟩,⟨(R u121 Z2093 121),Z7556,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 (R u27 Z3014 27) 57),Z4290⟩,⟨⟨(R (R (R Z1198 u71 71) u85 85) u88 88),(R (R Z6809 u68 68) u85 85),(R (R (R Z1198 u71 71) u85 85) u88 88),(R (R (R Z1198 u71 71) u85 85) u88 88)⟩,Z2371,Z3260,Z4548⟩,⟨⟨Z1470,(R Z7023 u70 70),Z1470,Z1470⟩,Z2585,Z3570,Z5033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5127,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1515,(R Z7058 u71 71),Z1515,Z1515⟩,Z2646,Z3651⟩,⟨⟨Z670,Z5722,Z670,Z670⟩,⟨Z1800,(R (R Z7262 u10 10) u74 74),Z1800,Z1800⟩,(R u56 (R u24 Z2872 24) 56),Z4132⟩,⟨⟨(R u24 Z995 24),Z6494,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u44 Z2175 44),Z7738,(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u121 Z3138 121),Z4360⟩,⟨⟨(R Z1331 u10 10),(R Z6874 u68 68),(R Z1331 u10 10),(R Z1331 u10 10)⟩,Z2427,Z3294,Z4612⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5184,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1545,(R Z7135 u71 71),Z1545,Z1545⟩,Z2687,Z3784⟩,⟨⟨(R u80 Z760 80),(R Z5778 u36 36),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u101 Z1894 101),(R (R Z7291 u10 10) u74 74),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u121 Z2940 121),Z4172⟩,⟨⟨(R u24 Z1096 24),(R (R (R Z6718 u68 68) u70 70) u85 85),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u44 Z2242 44),Z7790,(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3188,(R Z4432 u36 36)⟩,⟨⟨(R u91 Z1387 91),(R (R (R Z6916 u10 10) u70 70) u74 74),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u104 (R u80 Z2470 80) 104),Z3339,Z4668⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z5421 u36 36),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z1591 91),(R (R Z7205 u10 10) u74 74),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u101 Z2740 101),Z3874⟩,⟨⟨(R u80 Z826 80),(R (R (R Z5962 u10 10) u68 68) u74 74),(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R u37 Z1974 37),Z7513,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2973 121),Z4258⟩,⟨⟨Z1115,(R (R (R Z6755 u10 10) u68 68) u74 74),Z1115,Z1115⟩,Z2341,Z3219,Z4512⟩,⟨⟨(R u91 Z1421 91),(R (R Z6970 u70 70) u85 85),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2564,Z3441,Z4904⟩⟩,⟨⟨⟨(R u91 Z554 91),(R Z5542 u36 36),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z7242 u10 10) u74 74),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u56 Z2808 56),Z4080⟩,⟨⟨Z927,(R (R Z6192 u10 10) u74 74),Z927,Z927⟩,⟨(R u121 Z2109 121),(R Z7588 u85 85),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 (R u91 Z3041 91) 121),Z4304⟩,⟨⟨(R u24 Z1206 24),(R (R Z6815 u68 68) u85 85),(R u24 Z1206 24),(R u24 Z1206 24)⟩,(R Z2379 u102 102),(R u56 Z3269 56),(R Z4560 u36 36)⟩,⟨⟨(R Z1498 u85 85),(R Z7030 u70 70),(R Z1498 u85 85),(R Z1498 u85 85)⟩,Z2589,Z3595,Z5074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5137,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1527,(R Z7067 u71 71),Z1527,Z1527⟩,(R u56 Z2652 56),Z3666⟩,⟨⟨Z681,Z5750,Z681,Z681⟩,⟨Z1813,(R (R Z7279 u10 10) u74 74),Z1813,Z1813⟩,(R u57 Z2915 57),Z4144⟩,⟨⟨(R u24 Z1008 24),Z6552,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R Z2220 u108 108),Z7755,(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u121 Z3149 121),Z4380⟩,⟨⟨(R Z1357 u74 74),(R (R Z6900 u70 70) u71 71),(R Z1357 u74 74),(R Z1357 u74 74)⟩,Z2432,Z3302,Z4626⟩⟩,⟨⟨⟨(R (R (R Z87 u68 68) u70 70) u74 74),(R Z5377 u36 36),(R (R (R Z87 u68 68) u70 70) u74 74),(R (R (R Z87 u68 68) u70 70) u74 74)⟩,⟨Z1550,(R Z7159 u71 71),Z1550,Z1550⟩,(R Z2694 u120 120),Z3829⟩,⟨⟨(R u80 Z809 80),(R Z5788 u36 36),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u101 Z1898 101),Z7366,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z2945 121),Z4184⟩,⟨⟨Z1100,(R (R Z6726 u68 68) u70 70),Z1100,Z1100⟩,⟨(R u37 Z2291 37),Z7837,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3196,Z4448⟩,⟨⟨(R u91 Z1391 91),(R Z6949 u70 70),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u80 Z2477 80),Z3359,Z4684⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z5447,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1598 91),(R (R Z7211 u10 10) u74 74),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u56 Z2766 56),Z3880⟩,⟨⟨Z883,(R Z5990 u68 68),Z883,Z883⟩,⟨(R u101 Z1995 101),Z7526,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 Z2977 121),Z4270⟩,⟨⟨(R (R (R Z1145 u70 70) u85 85) u88 88),(R (R (R Z6761 u10 10) u68 68) u74 74),(R (R (R Z1145 u70 70) u85 85) u88 88),(R (R (R Z1145 u70 70) u85 85) u88 88)⟩,(R Z2350 u38 38),Z3240,Z4526⟩,⟨⟨(R u91 Z1425 91),(R Z6995 u70 70),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2573,Z3517,(R Z5013 u36 36)⟩⟩,⟨⟨⟨(R u44 Z574 44),Z5587,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z7246 u10 10) u74 74),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,Z2824,Z4092⟩,⟨⟨Z931,(R (R Z6212 u10 10) u74 74),Z931,Z931⟩,⟨(R u44 Z2128 44),(R Z7594 u85 85),(R u44 Z2128 44),(R u44 Z2128 44)⟩,(R Z3099 u108 108),Z4316⟩,⟨⟨(R u56 (R u24 Z1214 24) 56),(R Z6842 u68 68),(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,Z2388,(R u56 Z3275 56),(R Z4572 u36 36)⟩,⟨⟨Z1502,(R (R (R Z7039 u10 10) u71 71) u74 74),Z1502,Z1502⟩,Z2600,Z3616,Z5081⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z5089,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1507,(R (R (R Z7047 u10 10) u71 71) u74 74),Z1507,Z1507⟩,Z2630,Z3635⟩,⟨⟨Z643,Z5656,Z643,Z643⟩,⟨(R Z1760 u102 102),(R (R Z7253 u10 10) u74 74),(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R Z2856 u120 120),Z4104⟩,⟨⟨(R u27 Z945 27),Z6358,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z2164 u108 108),Z7693,(R Z2164 u108 108),(R Z2164 u108 108)⟩,Z3105,Z4328⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),(R Z6850 u68 68),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2404,Z3280,Z4592⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5146,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1537,(R (R Z7105 u71 71) u85 85),Z1537,Z1537⟩,(R u56 Z2665 56),Z3754⟩,⟨⟨(R u80 Z713 80),(R Z5761 u36 36),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u104 Z1850 104),(R (R Z7284 u10 10) u74 74),(R u104 Z1850 104),(R u104 Z1850 104)⟩,(R u121 Z2931 121),Z4154⟩,⟨⟨(R (R Z1040 u68 68) u88 88),Z6564,(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨(R u44 Z2227 44),Z7762,(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3179,Z4400⟩,⟨⟨(R u91 Z1379 91),(R (R (R Z6907 u10 10) u70 70) u74 74),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u44 Z2441 44),(R Z3312 u120 120),Z4648⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5387,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u27 Z1565 27),(R (R Z7177 u10 10) u74 74),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u37 Z2703 37),Z3858⟩,⟨⟨(R u80 Z815 80),Z5820,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R (R u101 Z1904 101) u102 102),(R Z7490 u85 85),(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,(R u57 Z2950 57),Z4224⟩,⟨⟨(R u24 Z1107 24),(R (R Z6743 u68 68) u71 71),(R u24 Z1107 24),(R u24 Z1107 24)⟩,(R u101 Z2313 101),Z3201,Z4470⟩,⟨⟨(R u27 Z1396 27),(R Z6958 u70 70),(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2537,Z3378,Z4700⟩⟩,⟨⟨⟨(R Z322 u8 8),(R Z5472 u36 36),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u80 Z1648 80),(R (R (R Z7221 u10 10) u74 74) u85 85),(R u80 Z1648 80),(R u80 Z1648 80)⟩,Z2797,Z3886⟩,⟨⟨Z914,(R (R (R Z6036 u10 10) u70 70) u74 74),Z914,Z914⟩,⟨(R (R u104 (R Z2058 u102 102) 104) u120 120),Z7536,(R (R u104 (R Z2058 u102 102) 104) u120 120),(R (R u104 (R Z2058 u102 102) 104) u120 120)⟩,(R u121 Z2982 121),Z4284⟩,⟨⟨Z1164,(R Z6800 u68 68),Z1164,Z1164⟩,Z2361,Z3257,Z4542⟩,⟨⟨Z1455,(R Z7005 u70 70),Z1455,Z1455⟩,Z2580,Z3564,Z5022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5115,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1512,(R (R (R Z7051 u10 10) u71 71) u74 74),Z1512,Z1512⟩,Z2642,Z3644⟩,⟨⟨Z666,(R Z5714 u36 36),Z666,Z666⟩,⟨(R Z1788 u36 36),(R (R Z7259 u10 10) u74 74),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u56 (R u24 Z2866 24) 56),Z4116⟩,⟨⟨(R u91 Z977 91),(R Z6406 u85 85),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z2168 u74 74),Z7735,(R Z2168 u74 74),(R Z2168 u74 74)⟩,(R u121 Z3132 121),Z4346⟩,⟨⟨(R Z1328 u10 10),(R Z6870 u68 68),(R Z1328 u10 10),(R Z1328 u10 10)⟩,Z2418,(R u56 Z3284 56),Z4600⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5156 u36 36),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1541,(R Z7124 u71 71),Z1541,Z1541⟩,Z2681,Z3776⟩,⟨⟨(R Z747 u16 16),(R Z5773 u36 36),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u37 Z1881 37),(R (R Z7288 u10 10) u74 74),(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R u121 Z2935 121),Z4164⟩,⟨⟨Z1066,(R (R (R (R Z6714 u10 10) u68 68) u70 70) u74 74),Z1066,Z1066⟩,⟨(R u44 Z2235 44),Z7784,(R u44 Z2235 44),(R u44 Z2235 44)⟩,Z3184,Z4420⟩,⟨⟨(R u91 Z1383 91),(R (R (R Z6913 u10 10) u70 70) u74 74),(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2464,(R Z3316 u120 120),Z4662⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z5397,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u91 Z1585 91),(R (R Z7184 u10 10) u74 74),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u101 Z2732 101),Z3864⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z5872,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨(R u37 Z1971 37),(R Z7496 u85 85),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u57 Z2954 57),Z4252⟩,⟨⟨(R u24 Z1111 24),(R (R (R (R Z6751 u10 10) u68 68) u74 74) u85 85),(R u24 Z1111 24),(R u24 Z1111 24)⟩,(R u101 Z2322 101),Z3207,Z4490⟩,⟨⟨(R u27 Z1401 27),(R (R Z6966 u70 70) u85 85),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2557,Z3385,Z4724⟩⟩,⟨⟨⟨(R Z455 u74 74),Z5493,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R (R Z7226 u10 10) u74 74) u85 85),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R Z2804 u102 102),Z4066⟩,⟨⟨Z924,(R Z6062 u70 70),Z924,Z924⟩,⟨(R u121 Z2096 121),(R Z7578 u85 85),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 (R u91 Z3029 91) 121),Z4292⟩,⟨⟨(R (R Z1199 u71 71) u88 88),(R (R Z6812 u68 68) u85 85),(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,Z2374,Z3263,Z4552⟩,⟨⟨(R Z1494 u85 85),(R Z7026 u70 70),(R Z1494 u85 85),(R Z1494 u85 85)⟩,Z2586,Z3574,Z5039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5131,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1516,(R Z7062 u71 71),Z1516,Z1516⟩,Z2647,Z3661⟩,⟨⟨Z671,Z5735,Z671,Z671⟩,⟨Z1801,(R (R Z7263 u10 10) u74 74),Z1801,Z1801⟩,(R u56 (R u24 Z2874 24) 56),Z4138⟩,⟨⟨(R u24 Z1001 24),Z6510,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z2207,Z7739,Z2207,Z2207⟩,(R u121 Z3142 121),Z4364⟩,⟨⟨(R Z1354 u74 74),(R Z6878 u68 68),(R Z1354 u74 74),(R Z1354 u74 74)⟩,Z2429,Z3296,Z4614⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5276 u36 36),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1546,(R Z7139 u71 71),Z1546,Z1546⟩,Z2688,Z3786⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R Z5780 u36 36),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u101 Z1895 101),(R (R Z7292 u10 10) u74 74),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2941 121),Z4178⟩,⟨⟨(R u24 Z1097 24),(R (R Z6721 u68 68) u70 70),(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨Z2276,Z7791,Z2276,Z2276⟩,Z3192,Z4436⟩,⟨⟨(R u91 Z1388 91),(R Z6923 u70 70),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u80 Z2471 80),Z3351,Z4672⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z5431,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z1592 91),(R (R Z7206 u10 10) u74 74),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R Z2748 u85 85),Z3875⟩,⟨⟨(R u1 Z836 1),(R Z5966 u68 68),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u104 (R u101 Z1985 101) 104),Z7516,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,(R u121 Z2974 121),Z4260⟩,⟨⟨Z1139,(R (R (R Z6758 u10 10) u68 68) u74 74),Z1139,Z1139⟩,Z2342,Z3233,(R Z4516 u36 36)⟩,⟨⟨(R u91 Z1422 91),(R Z6982 u70 70),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2567,Z3443,Z4957⟩⟩,⟨⟨⟨(R u91 Z557 91),(R Z5544 u36 36),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z7243 u10 10) u74 74),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u56 Z2811 56),(R Z4084 u36 36)⟩,⟨⟨Z928,(R (R Z6194 u10 10) u74 74),Z928,Z928⟩,⟨Z2112,(R Z7591 u85 85),Z2112,Z2112⟩,(R u44 Z3069 44),Z4308⟩,⟨⟨(R u56 (R u24 Z1208 24) 56),(R (R Z6817 u68 68) u85 85),(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,(R Z2380 u102 102),Z3270,(R Z4564 u36 36)⟩,⟨⟨(R Z1499 u85 85),(R Z7031 u70 70),(R Z1499 u85 85),(R Z1499 u85 85)⟩,Z2591,Z3613,Z5077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5138 u36 36),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1528,(R Z7090 u71 71),Z1528,Z1528⟩,(R u56 Z2654 56),Z3670⟩,⟨⟨Z691,Z5751,Z691,Z691⟩,⟨Z1814,(R (R Z7280 u10 10) u74 74),Z1814,Z1814⟩,(R u57 Z2916 57),Z4146⟩,⟨⟨Z1019,Z6554,Z1019,Z1019⟩,⟨(R Z2221 u108 108),Z7758,(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u121 Z3150 121),(R Z4384 u36 36)⟩,⟨⟨(R Z1358 u74 74),(R (R (R Z6901 u10 10) u70 70) u74 74),(R Z1358 u74 74),(R Z1358 u74 74)⟩,Z2433,Z3303,Z4628⟩⟩,⟨⟨⟨Z88,(R Z5379 u36 36),Z88,Z88⟩,⟨Z1551,(R Z7160 u71 71),Z1551,Z1551⟩,(R Z2695 u120 120),Z3830⟩,⟨⟨(R u80 Z810 80),Z5789,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u101 Z1899 101),Z7367,(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2946,Z4188⟩,⟨⟨Z1101,(R (R Z6727 u68 68) u70 70),Z1101,Z1101⟩,⟨(R u101 Z2304 101),Z7841,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3197,Z4452⟩,⟨⟨(R u91 Z1392 91),(R Z6950 u70 70),(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u104 (R u80 Z2481 80) 104),Z3372,Z4686⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R Z5464 u36 36),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1606,(R (R Z7213 u10 10) u74 74),Z1606,Z1606⟩,(R u56 Z2768 56),Z3881⟩,⟨⟨Z894,(R Z5992 u68 68),Z894,Z894⟩,⟨(R u101 Z1996 101),Z7528,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z2978 121),Z4272⟩,⟨⟨Z1148,(R (R (R Z6762 u10 10) u68 68) u74 74),Z1148,Z1148⟩,(R Z2351 u38 38),Z3245,Z4528⟩,⟨⟨(R u91 Z1427 91),(R Z6997 u70 70),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2574,Z3519,(R Z5014 u36 36)⟩⟩,⟨⟨⟨(R u44 Z585 44),Z5591,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R Z1737 u38 38),(R (R Z7247 u10 10) u74 74),(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2850,Z4094⟩,⟨⟨Z932,(R (R Z6218 u10 10) u74 74),Z932,Z932⟩,⟨(R u44 Z2131 44),(R Z7595 u85 85),(R u44 Z2131 44),(R u44 Z2131 44)⟩,Z3100,Z4318⟩,⟨⟨(R u56 (R u24 Z1216 24) 56),(R Z6843 u68 68),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,Z2389,Z3276,(R Z4578 u36 36)⟩,⟨⟨Z1503,(R (R (R (R Z7040 u10 10) u71 71) u74 74) u85 85),Z1503,Z1503⟩,Z2616,Z3619,Z5082⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18613 ok18613)
