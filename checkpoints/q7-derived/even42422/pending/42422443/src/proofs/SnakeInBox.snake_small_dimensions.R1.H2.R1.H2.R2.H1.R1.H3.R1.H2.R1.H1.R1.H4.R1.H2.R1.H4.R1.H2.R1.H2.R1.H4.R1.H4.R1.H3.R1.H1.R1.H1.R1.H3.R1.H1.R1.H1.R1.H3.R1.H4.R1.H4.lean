import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s34656 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178845) (lf 57349) (lf 57349)) (node (lf 122606352326811) (lf 9371810779537410097204) (lf 122606352326811) (lf 122606352326811)) (node (lf 17114325151) (lf 792708306576998408) (lf 17114325151) (lf 17114325151)) (node (lf 1925227) (lf 140752253354076) (lf 1925227) (lf 1925227))) (node (node (lf 7379382255801213173892) (lf 131956428505099) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3154452519) (lf 9127223304) (lf 3154452519) (lf 3154452519)) (node (lf 1794255) (lf 8191147079233580695564) (lf 1794255) (lf 1794255)) (lf 16980549861)) (node (node (lf 46732801155093) (lf 6198808653873847435288) (lf 46732801155093) (lf 46732801155093)) (node (lf 1450033) (lf 98416626106394) (lf 1450033) (lf 1450033)) (node (lf 6376087579) (lf 9445723835731228196878) (lf 6376087579) (lf 6376087579)) (lf 9445881521099733975230)) (node (node (lf 120407194837147) (lf 1080969474288910366) (lf 120407194837147) (lf 120407194837147)) (node (lf 3825639449) (lf 16577691740) (lf 3825639449) (lf 3825639449)) (node (lf 53332690051153) (lf 8707863086577828479002) (lf 53332690051153) (lf 53332690051153)) (lf 3195163))) (node (node (node (lf 1335431) (lf 3391845) (lf 1335431) (lf 1335431)) (node (lf 8191210140627843072142) (lf 1080989267377553466) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 141300197630113) (lf 122054918258696) (lf 141300197630113) (lf 141300197630113)) (lf 13429788191944845590572)) (node (node (lf 774704907479523460) (lf 1008892088102420508) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11879653543) (lf 806241099718197260) (lf 11879653543) (lf 11879653543)) (node (lf 6375989263) (lf 140746884644876) (lf 6375989263) (lf 6375989263)) (lf 1693423836756623416)) (node (node (lf 7822230220957683957892) (lf 1144046256949018648) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106114751733905) (lf 12013797408) (lf 106114751733905) (lf 106114751733905)) (node (lf 68725718605853) (lf 9445453623052120358932) (lf 68725718605853) (lf 68725718605853)) (lf 141304358904001)) (node (node (lf 1946378253) (lf 8265006128515753967656) (lf 1946378253) (lf 1946378253)) (node (lf 9150449853405299277976) (lf 1062971569863491678) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 140752589668572) (lf 120957017227296) (lf 140752589668572) (lf 140752589668572)) (lf 3424553))) (node (node (node (lf 13221568645) (lf 3359091) (lf 13221568645) (lf 13221568645)) (node (lf 123705863954589) (lf 1135039062526099552) (lf 123705863954589) (lf 123705863954589)) (node (lf 117111478853765) (lf 8190993956846249820172) (lf 117111478853765) (lf 117111478853765)) (lf 1648386739964526670)) (node (node (lf 927837191354318991) (lf 1134999474738790440) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 128655344124076) (lf 78070694699022) (lf 128655344124076) (lf 128655344124076)) (node (lf 14698569875) (lf 7231817309306648477710) (lf 14698569875) (lf 14698569875)) (lf 9372081034554964132026)) (node (node (lf 1253401) (lf 6862999529118679597084) (lf 1253401) (lf 1253401)) (node (lf 1466531) (lf 999895882286219312) (lf 1466531) (lf 1466531)) (node (lf 139103053717661) (lf 122055723565076) (lf 139103053717661) (lf 139103053717661)) (lf 3252619)) (node (node (lf 86322065875085) (lf 1080962878158569516) (lf 86322065875085) (lf 86322065875085)) (node (lf 8389091357) (lf 6493893499862860808200) (lf 8389091357) (lf 8389091357)) (node (lf 7315693637) (lf 990888681219424304) (lf 7315693637) (lf 7315693637)) (lf 3195197))) (node (node (node (lf 11208351879) (lf 3178881) (lf 11208351879) (lf 11208351879)) (node (lf 1335331) (lf 666607515064238088) (lf 1335331) (lf 1335331)) (node (lf 180324806459400) (lf 693631313797922828) (lf 180324806459400) (lf 180324806459400)) (lf 2007219)) (node (node (lf 792721505079361672) (lf 864793392700719162) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 15906218125) (lf 81369229582356) (lf 15906218125) (lf 15906218125)) (node (lf 990909030104334484) (lf 8707655914397899292686) (lf 990909030104334484) (lf 990909030104334484)) (lf 139104664527069)) (node (node (lf 88520954912905) (lf 1080980469271134236) (lf 88520954912905) (lf 88520954912905)) (node (lf 93696104730989123072213014) (lf 1153029265336860723) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 105785658228184424664186958) (lf 8707655920994969059354) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3211535)) (node (node (lf 18144022421519) (lf 1080989266438029356) (lf 18144022421519) (lf 18144022421519)) (node (lf 4362592303) (lf 8707529810309797806088) (lf 4362592303) (lf 4362592303)) (node (lf 15504023721) (lf 129755526299716) (lf 15504023721) (lf 15504023721)) (lf 3490121)))) (node (node (node (node (lf 155655) (lf 3342685) (lf 155655) (lf 155655)) (node (lf 122606352326799) (lf 1080981570393391156) (lf 122606352326799) (lf 122606352326799)) (node (lf 4362543153) (lf 8707655911099364409352) (lf 4362543153) (lf 4362543153)) (node (lf 876643) (lf 8707863122861712195676) (lf 876643) (lf 876643))) (node (node (lf 7379454317793767399556) (lf 774702708455473176) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 15503532199) (lf 990866690986631176) (lf 15503532199) (lf 15503532199)) (node (lf 14832738501) (lf 8117450174931155845132) (lf 14832738501) (lf 14832738501)) (lf 16443547829)) (node (node (lf 83418980840616371454885892) (lf 1080949682676662296) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 35737416605737) (lf 990876586591281178) (lf 35737416605737) (lf 35737416605737)) (node (lf 14832853203) (lf 7231817312605183361044) (lf 14832853203) (lf 14832853203)) (lf 70927023841401)) (node (node (lf 981871590655615122) (lf 7084324435803647606824) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 8120705081) (lf 16577708126) (lf 8120705081) (lf 8120705081)) (node (lf 53332689952801) (lf 8117360113933724549152) (lf 53332689952801) (lf 53332689952801)) (lf 3440927))) (node (node (node (lf 872488965) (lf 3178861) (lf 872488965) (lf 872488965)) (node (lf 35736342749209) (lf 9150593972437638709312) (lf 35736342749209) (lf 35736342749209)) (node (lf 1153027620231053472) (lf 8707854069482969071624) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 139104396091565)) (node (node (lf 918828892453707908) (lf 810734804009386014) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11879653513) (lf 98415686582284) (lf 11879653513) (lf 11879653513)) (node (lf 14966972559) (lf 8707863078881247084556) (lf 14966972559) (lf 14966972559)) (lf 8523849851)) (node (node (lf 1677910023) (lf 7084306414808068325404) (lf 1677910023) (lf 1677910023)) (node (lf 8855301943827497320616) (lf 1062937480976498720) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 68725718556701) (lf 8191147083631627206676) (lf 68725718556701) (lf 68725718556701)) (lf 141304224686273)) (node (node (lf 2214830101) (lf 1080987067146305576) (lf 2214830101) (lf 2214830101)) (node (lf 12819325083) (lf 5682227753418909384712) (lf 12819325083) (lf 12819325083)) (node (lf 140752589652128) (lf 8191345248612301635616) (lf 140752589652128) (lf 140752589652128)) (lf 3244337))) (node (node (node (lf 1105927) (lf 3252619) (lf 1105927) (lf 1105927)) (node (lf 106113677910161) (lf 9372081019704308629600) (lf 106113677910161) (lf 106113677910161)) (node (lf 1026932878649892996) (lf 5903624713299868942348) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 13503584173789402480686)) (node (node (lf 97316511015053) (lf 864785696119324716) (lf 97316511015053) (lf 97316511015053)) (node (lf 401453) (lf 9529876494) (lf 401453) (lf 401453)) (node (lf 46734814781461) (lf 6493974567954688507918) (lf 46734814781461) (lf 46734814781461)) (lf 8389615709)) (node (node (lf 31338296188949) (lf 1080962877084827676) (lf 31338296188949) (lf 31338296188949)) (node (lf 3825639445) (lf 107757508788275) (lf 3825639445) (lf 3825639445)) (node (lf 9298167940976811278492) (lf 8707854076080038838292) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 3424519)) (node (node (lf 121506840682645) (lf 1080966176693501996) (lf 121506840682645) (lf 121506840682645)) (node (lf 4362444829) (lf 8117206978352254140424) (lf 4362444829) (lf 4362444829)) (node (lf 130307497681093) (lf 122057602613296) (lf 130307497681093) (lf 130307497681093)) (lf 3350935))) (node (node (node (lf 1122313) (lf 94567664214060) (lf 1122313) (lf 1122313)) (node (lf 1859747) (lf 806229004821676040) (lf 1859747) (lf 1859747)) (node (lf 1646729) (lf 8707556834106585333772) (lf 1646729) (lf 1646729)) (lf 2056419)) (node (node (lf 1812127763) (lf 131954281414720) (lf 1812127763) (lf 1812127763)) (node (lf 3288719399) (lf 9933086740) (lf 3288719399) (lf 3288719399)) (node (lf 1761367) (lf 8191237152325639897102) (lf 1761367) (lf 1761367)) (lf 1153060609606910172)) (node (node (lf 6789122479188201341064) (lf 9371954881531346681884) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1515671) (lf 974928) (lf 1515671) (lf 1515671)) (node (lf 105785658223678075989245982) (lf 8191237158922709663770) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3326223)) (node (node (lf 17044242358287) (lf 9372062976718496792620) (lf 17044242358287) (lf 17044242358287)) (node (lf 8523341883) (lf 7231817306008113594376) (lf 8523341883) (lf 8523341883)) (node (lf 16711999657) (lf 9445732872617296904260) (lf 16711999657) (lf 16711999657)) (lf 3260747)))) (node (node (node (node (lf 286739) (lf 3342687) (lf 286739) (lf 286739)) (node (lf 122606218076303) (lf 9298185932829023305780) (lf 122606218076303) (lf 122606218076303)) (node (lf 70922862469153) (lf 8191237149027105013768) (lf 70922862469153) (lf 70922862469153)) (lf 1941739)) (node (node (lf 1155085) (lf 131951597060120) (lf 1155085) (lf 1155085)) (node (lf 1384489) (lf 1062947927477813256) (lf 1384489) (lf 1384489)) (node (lf 14832738445) (lf 9395896332) (lf 14832738445) (lf 14832738445)) (lf 974951)) (node (node (lf 86321931657349) (lf 6641602569237720039448) (lf 86321931657349) (lf 86321931657349)) (node (lf 1369129474381430824) (lf 1153006175592538138) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 16846151899) (lf 8191048004439824875540) (lf 16846151899) (lf 16846151899)) (lf 70927023808577)) (node (node (lf 1286173) (lf 8264925063722461151272) (lf 1286173) (lf 1286173)) (node (lf 12416622761) (lf 16577822828) (lf 12416622761) (lf 12416622761)) (node (lf 70925010313249) (lf 8117450185926272122912) (lf 70925010313249) (lf 70925010313249)) (lf 3326241))) (node (node (node (lf 1409392645) (lf 3309933) (lf 1409392645) (lf 1409392645)) (node (lf 53330676293657) (lf 1135039060378615872) (lf 53330676293657) (lf 53330676293657)) (node (lf 680003) (lf 9445795890026731372552) (lf 680003) (lf 680003)) (lf 9298240007368016167116)) (node (node (lf 9961593105864873598986) (lf 1134993977180651550) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12550791341) (lf 16577036300) (lf 12550791341) (lf 12550791341)) (node (lf 184724396580942) (lf 7231790287708884205582) (lf 184724396580942) (lf 184724396580942)) (lf 17114833147)) (node (node (lf 10671562903) (lf 7084324429206577840156) (lf 10671562903) (lf 10671562903)) (node (lf 8855301943827363070096) (lf 98418102501424) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 12839492372788973043740) (lf 8191237155624174780436) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 9482770506747171700928)) (node (node (lf 6241394717) (lf 1144046258022760488) (lf 6241394717) (lf 6241394717)) (node (lf 4362559533) (lf 76974940848136) (lf 4362559533) (lf 4362559533)) (node (lf 15504023779) (lf 9445732852826087604256) (lf 15504023779) (lf 15504023779)) (lf 3359031))) (node (node (node (lf 1543626759) (lf 3187075) (lf 1543626759) (lf 1543626759)) (node (lf 123705863938201) (lf 1144052859924365436) (lf 123705863938201) (lf 123705863938201)) (node (lf 117661570236550) (lf 81373255860236) (lf 117661570236550) (lf 117661570236550)) (lf 17248952497)) (node (node (lf 88520417976457) (lf 864786795630952494) (lf 88520417976457) (lf 88520417976457)) (node (lf 7315267629) (lf 693635709898276884) (lf 7315267629) (lf 7315267629)) (node (lf 121510330785989) (lf 8117288046444081840142) (lf 121510330785989) (lf 121510330785989)) (lf 8389501021)) (node (node (lf 10330320810210796666888) (lf 7379535384781250838556) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1098979476296319124) (lf 13153894451) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 69825498701915) (lf 7231844337501482516506) (lf 69825498701915) (lf 69825498701915)) (lf 3326217)) (node (node (lf 8117288054694580748428) (lf 9298023798844391161900) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8389042221) (lf 5682263782215928414216) (lf 8389042221) (lf 8389042221)) (node (lf 134706081079493) (lf 8707854091473201627184) (lf 134706081079493) (lf 134706081079493)) (lf 3195205))) (node (node (node (lf 9740205143286557491204) (lf 702645109250031640) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 6778363945) (lf 882780298319126536) (lf 6778363945) (lf 6778363945)) (node (lf 647179) (lf 8117288045344570212364) (lf 647179) (lf 647179)) (lf 1859763)) (node (node (lf 14161191059) (lf 131955623592020) (lf 14161191059) (lf 14161191059)) (node (lf 4228243471) (lf 1062947928283119636) (lf 4228243471) (lf 4228243471)) (node (lf 122609976631447) (lf 999877188910710798) (lf 122609976631447) (lf 122609976631447)) (lf 8658083935)) (node (node (lf 828750302635262088) (lf 9298275991627431346204) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1564839) (lf 122052099571763) (lf 1564839) (lf 1564839)) (node (lf 140202699612375) (lf 999883785980477466) (lf 140202699612375) (lf 140202699612375)) (lf 3227925)) (node (node (lf 52228882882575) (lf 1080987067548958766) (lf 52228882882575) (lf 52228882882575)) (node (lf 12953575599) (lf 8191047997842755108872) (lf 12953575599) (lf 12953575599)) (node (lf 16712081577) (lf 17180917840) (lf 16712081577) (lf 16712081577)) (lf 3211601)))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 1106053) (lf 1106053)) (node (lf 7010483411371519295630) (lf 1080969476167958586) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 141300197744801) (lf 999873890375827464) (lf 141300197744801) (lf 141300197744801)) (lf 68726792478821)) (node (node (lf 9887652997285959254020) (lf 810733704497758236) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 3288670217) (lf 806222408020246540) (lf 3288670217) (lf 3288670217)) (node (lf 6376005711) (lf 1152998479011381260) (lf 6376005711) (lf 6376005711)) (lf 2023655)) (node (node (lf 6641530511650192507012) (lf 1080969473886257176) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 132503030849681) (lf 882803943993278496) (lf 132503030849681) (lf 132503030849681)) (node (lf 9224371956933029675162) (lf 720657309608706068) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 70926620958785)) (node (node (lf 51129505521691) (lf 9297969753449839362088) (lf 51129505521691) (lf 51129505521691)) (node (lf 12953526425) (lf 999920071542030428) (lf 12953526425) (lf 12953526425)) (node (lf 141302345490653) (lf 10738073632) (lf 141302345490653) (lf 141302345490653)) (lf 3260709))) (node (node (node (lf 4630683653) (lf 3285391) (lf 4630683653) (lf 4630683653)) (node (lf 10625756967207516225560) (lf 1080987070099095636) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 11953868501719538221060) (lf 7231763265011608305676) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 9298226494919463764140)) (node (node (lf 113810124972175) (lf 864783497096069160) (lf 113810124972175) (lf 113810124972175)) (node (lf 12550791331) (lf 999897532962947084) (lf 12550791331) (lf 12550791331)) (node (lf 5704933395) (lf 8191020979543525720078) (lf 5704933395) (lf 5704933395)) (lf 17114816747)) (node (node (lf 14429642899) (lf 1080958479038251036) (lf 14429642899) (lf 14429642899)) (node (lf 417827) (lf 11812134960) (lf 417827) (lf 417827)) (node (lf 139103053766813) (lf 999880487445594132) (lf 139103053766813) (lf 139103053766813)) (lf 9482761497348356702400)) (node (node (lf 6241361933) (lf 7084360466799689891884) (lf 6241361933) (lf 6241361933)) (node (lf 3959857181) (lf 9445363544462503018504) (lf 3959857181) (lf 3959857181)) (node (lf 1053968771944571042) (lf 8117450194722365145136) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 3506487))) (node (node (node (lf 10134560903) (lf 3359103) (lf 10134560903) (lf 10134560903)) (node (lf 123708011454609) (lf 135804450734131) (lf 123708011454609) (lf 123708011454609)) (node (lf 1646665) (lf 9445399575458545303564) (lf 1646665) (lf 1646665)) (lf 111830139851395718072385586)) (node (node (lf 720655664502898824) (lf 900818891184865332) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 7315234829) (lf 792714901700608020) (lf 7315234829) (lf 7315234829)) (node (lf 121510330671253) (lf 792711605111881742) (lf 121510330671253) (lf 121510330671253)) (lf 139105067180253)) (node (node (lf 10330428900450345582600) (lf 1080969474154692636) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 466967) (lf 990899682174271556) (lf 466967) (lf 466967)) (node (lf 69825498701855) (lf 7231916395095520575514) (lf 69825498701855) (lf 69825498701855)) (lf 3260685)) (node (node (lf 990879889489035404) (lf 9298113870836938735660) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 11658900736126495391788) (lf 666607517010395144) (lf 11658900736126495391788) (lf 11658900736126495391788)) (node (lf 1892579) (lf 999906875724660804) (lf 1892579) (lf 1892579)) (lf 3342661))) (node (node (node (lf 84122371432581) (lf 131952938606636) (lf 84122371432581) (lf 84122371432581)) (node (lf 10773348923201055637508) (lf 74772159815688) (lf 10773348923201055637508) (lf 10773348923201055637508)) (node (lf 12175328519692063621130) (lf 7231916387398939181068) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 7852564565)) (node (node (lf 7748434236364146507923) (lf 136355549151352) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015240155279) (lf 792718200235491354) (lf 105015240155279) (lf 105015240155279)) (node (lf 1794139) (lf 129751902421006) (lf 1794139) (lf 1794139)) (lf 141304358985919)) (node (node (lf 85232590831888008332066826) (lf 9297915704756752678942) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 2023575) (lf 140749501890640) (lf 2023575) (lf 2023575)) (node (lf 8265145767599913156766) (lf 129752707727386) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3473689)) (node (node (lf 86441664369572064459407374) (lf 8264979113515059462196) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12819325087) (lf 8117288043145546956808) (lf 12819325087) (lf 12819325087)) (node (lf 1080990369708572840) (lf 1062971565098647632) (lf 1080990369708572840) (lf 1080990369708572840)) (lf 3342673))))) (node (node (node (node (node (lf 155653) (lf 3195229) (lf 155653) (lf 155653)) (node (lf 88521357582479) (lf 9298059832039456702516) (lf 88521357582479) (lf 88521357582479)) (node (lf 1581121) (lf 96766150443016) (lf 1581121) (lf 1581121)) (node (lf 893035) (lf 129757271130206) (lf 893035) (lf 893035))) (node (node (lf 7379454313395251101828) (lf 131956428505155) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 6912548903) (lf 12013600776) (lf 6912548903) (lf 6912548903)) (node (lf 1925327) (lf 8707655913298387664908) (lf 1925327) (lf 1925327)) (lf 16980549845)) (node (node (lf 83417800140907063963435012) (lf 6346382606463792283672) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 26941189365801) (lf 10335182874) (lf 26941189365801) (lf 26941189365801)) (node (lf 8255135771) (lf 8707863079980758712334) (lf 8255135771) (lf 8255135771)) (lf 1153061708849987774)) (node (node (lf 102815008776339) (lf 1080987066475216926) (lf 102815008776339) (lf 102815008776339)) (node (lf 8120639541) (lf 14898937907) (lf 8120639541) (lf 8120639541)) (node (lf 70925010329693) (lf 7231916398394055458848) (lf 70925010329693) (lf 70925010329693)) (lf 3277083))) (node (node (node (lf 1335443) (lf 3457383) (lf 1335443) (lf 1335443)) (node (lf 8191210140077751713934) (lf 1135039059975962682) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 869299194036617376) (lf 129751499767816) (lf 869299194036617376) (lf 869299194036617376)) (lf 1639378441399468076)) (node (node (lf 918820095555379332) (lf 131951865495580) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11342766217) (lf 882782497342382092) (lf 11342766217) (lf 11342766217)) (node (lf 647183) (lf 8191345237617185357836) (lf 647183) (lf 647183)) (lf 17249018101)) (node (node (lf 7822230220957885309060) (lf 1080950782456741916) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 132503030800529) (lf 990879885126164512) (lf 132503030800529) (lf 132503030800529)) (node (lf 68725987057749) (lf 7231916391796985692180) (lf 68725987057749) (lf 68725987057749)) (lf 141304358772929)) (node (node (lf 51129237069837) (lf 9298023796645367906344) (lf 51129237069837) (lf 51129237069837)) (node (lf 1531963) (lf 1112518865231642718) (lf 1531963) (lf 1531963)) (node (lf 123709958095008) (lf 122056528871456) (lf 123709958095008) (lf 123709958095008)) (lf 3457321))) (node (node (node (lf 10000375941) (lf 3391859) (lf 10000375941) (lf 10000375941)) (node (lf 88521357598865) (lf 1144046261780856928) (lf 88521357598865) (lf 88521357598865)) (node (lf 125908377247941) (lf 8707502790911056789516) (lf 125908377247941) (lf 125908377247941)) (lf 1648375744579616814)) (node (node (lf 927837191354310790) (lf 1144006673993547816) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 128655344107682) (lf 98415820800014) (lf 128655344107682) (lf 128655344107682)) (node (lf 981902380739747986) (lf 693632413309550606) (lf 981902380739747986) (lf 981902380739747986)) (lf 2072701)) (node (node (lf 18143619768341) (lf 7084360458003596869660) (lf 18143619768341) (lf 18143619768341)) (node (lf 1466515) (lf 1062946276330856496) (lf 1466515) (lf 1466515)) (node (lf 9298167940976811344076) (lf 129752305074196) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 3514795)) (node (node (lf 121506572230805) (lf 9297969755648862617644) (lf 121506572230805) (lf 121506572230805)) (node (lf 4362510381) (lf 7231763262812585050120) (lf 4362510381) (lf 4362510381)) (node (lf 13134604257418382426180) (lf 999895880608383024) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3277117))) (node (node (node (lf 1171591) (lf 3211649) (lf 1171591) (lf 1171591)) (node (lf 319523) (lf 806225706286743560) (lf 319523) (lf 319523)) (node (lf 180325276262408) (lf 84671790792716) (lf 180325276262408) (lf 180325276262408)) (lf 2056439)) (node (node (lf 1204243) (lf 131953878761530) (lf 1204243) (lf 1204243)) (node (lf 130304007577741) (lf 98416223453204) (lf 130304007577741) (lf 130304007577741)) (node (lf 1098999269653364884) (lf 882783597659455502) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 9445872513900345131228)) (node (node (lf 101715631349909) (lf 1080987066340999196) (lf 101715631349909) (lf 101715631349909)) (node (lf 1515699) (lf 1153029268759904324) (lf 1515699) (lf 1515699)) (node (lf 105784551419033653416149022) (lf 882790194729222170) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3244303)) (node (node (lf 52229017165847) (lf 1117024660526923820) (lf 52229017165847) (lf 52229017165847)) (node (lf 4362592287) (lf 9445399573259522048008) (lf 4362592287) (lf 4362592287)) (node (lf 16712081639) (lf 140750642741316) (lf 16712081639) (lf 16712081639)) (lf 3162443)))) (node (node (node (node (lf 286727) (lf 3162463) (lf 286727) (lf 286727)) (node (lf 122608365609119) (lf 1080987067951611956) (lf 122608365609119) (lf 122608365609119)) (node (lf 4362477601) (lf 882780299124572168) (lf 4362477601) (lf 4362477601)) (node (lf 1007723) (lf 9445732885811436437596) (lf 1007723) (lf 1007723))) (node (node (lf 106507) (lf 810731505474502680) (lf 106507) (lf 106507)) (node (lf 11745419427) (lf 990890333439754248) (lf 11745419427) (lf 11745419427)) (node (lf 15906480325) (lf 8191237151226128269324) (lf 15906480325) (lf 15906480325)) (lf 16443416757)) (node (node (lf 83418980840616371656237060) (lf 6346391613663047041048) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11215908654132681343016) (lf 990890334647713818) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 16846135515) (lf 693635711844433940) (lf 16846135515) (lf 16846135515)) (lf 70927023841377)) (node (node (lf 981886983952629915) (lf 7379472340983537303592) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 3825541145) (lf 15838576691) (lf 3825541145) (lf 3825541145)) (node (lf 70925010329633) (lf 8191147090228696973344) (lf 70925010329633) (lf 70925010329633)) (lf 3178785))) (node (node (node (lf 1409359877) (lf 3195245) (lf 1409359877) (lf 1409359877)) (node (lf 53328528793625) (lf 9298167925027583557696) (lf 53328528793625) (lf 53328528793625)) (node (lf 9445602264933327044768) (lf 9445723832432693313544) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 139104127590605)) (node (node (lf 1171471) (lf 837756401773658142) (lf 1171471) (lf 1171471)) (node (lf 12416524425) (lf 9395658764) (lf 12416524425) (lf 12416524425)) (node (lf 1513262256791076936) (lf 9445732841830971326476) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 8389615675)) (node (node (lf 2080563219) (lf 9297915703657241051164) (lf 2080563219) (lf 2080563219)) (node (lf 8855234388183685070992) (lf 1153009474127421472) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 12839492374438441861204) (lf 8707655917696434176020) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 141303956250817)) (node (node (lf 51129505521685) (lf 9150593959243499175976) (lf 51129505521685) (lf 51129505521685)) (node (lf 16845856923) (lf 5903588682303826657288) (lf 16845856923) (lf 16845856923)) (node (lf 6913040483) (lf 8707854082677108604960) (lf 6913040483) (lf 6913040483)) (lf 3260721))) (node (node (node (lf 1006706695) (lf 3375481) (lf 1006706695) (lf 1006706695)) (node (lf 123705863954577) (lf 1135039062794535012) (lf 123705863954577) (lf 123705863954577)) (node (lf 1026937276696404100) (lf 6493920523659648335884) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 17248952557)) (node (node (lf 88520417992841) (lf 131952939237420) (lf 88520417992841) (lf 88520417992841)) (node (lf 3288702989) (lf 12013649934) (lf 3288702989) (lf 3288702989)) (node (lf 64327672045637) (lf 7231844330904412749838) (lf 64327672045637) (lf 64327672045637)) (lf 70926889492573)) (node (node (lf 31337759285257) (lf 9297969746852769595420) (lf 31337759285257) (lf 31337759285257)) (node (lf 434197) (lf 107764152664132) (lf 434197) (lf 434197)) (node (lf 9298154428528259072156) (lf 9445723839029763080212) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3178761)) (node (node (lf 121506840682637) (lf 9297996777246626889772) (lf 121506840682637) (lf 121506840682637)) (node (lf 8389140525) (lf 8190993954647226564616) (lf 8389140525) (lf 8389140525)) (node (lf 16443613413) (lf 129754184122416) (lf 16443613413) (lf 16443613413)) (lf 3375425))) (node (node (node (lf 22541666164743) (lf 123154966773827) (lf 22541666164743) (lf 22541666164743)) (node (lf 3557105699) (lf 720650710592782344) (lf 3557105699) (lf 3557105699)) (node (lf 13490495625) (lf 6493974566855176880140) (lf 13490495625) (lf 13490495625)) (lf 2056403)) (node (node (lf 5570256915) (lf 1135012668878323776) (lf 5570256915) (lf 5570256915)) (node (lf 4228259887) (lf 990873288056397844) (lf 4228259887) (lf 4228259887)) (node (lf 1540295949585891350) (lf 9445615749340171108366) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 1139548161054703836)) (node (node (lf 720660063086346376) (lf 1117024659453181980) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1564851) (lf 2023504) (lf 1564851) (lf 1564851)) (node (lf 123710025195735) (lf 9445615755937240875034) (lf 123710025195735) (lf 123710025195735)) (lf 3391763)) (node (node (lf 52228882915351) (lf 1080962878292787246) (lf 52228882915351) (lf 52228882915351)) (node (lf 4228243487) (lf 693629114774667272) (lf 4228243487) (lf 4228243487)) (node (lf 15503794345) (lf 14764703824) (lf 15503794345) (lf 15503794345)) (lf 3293515)))) (node (node (node (node (lf 548883) (lf 3375457) (lf 548883) (lf 548883)) (node (lf 122608365592731) (lf 1135039059573309492) (lf 122608365592731) (lf 122608365592731)) (node (lf 96718788228421268019740704) (lf 9445615746041636225032) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 1925347)) (node (node (lf 1206980094170578948) (lf 711654512695427100) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 3288670247) (lf 1112518859460280328) (lf 3288670247) (lf 3288670247)) (node (lf 15906480269) (lf 990868890010124300) (lf 15906480269) (lf 15906480269)) (lf 974935)) (node (node (lf 99516339658901) (lf 8412490000317058220056) (lf 99516339658901) (lf 99516339658901)) (node (lf 1369129474381414440) (lf 1153006175593095194) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 14967070875) (lf 8707556838504631844884) (lf 14967070875) (lf 14967070875)) (lf 70927023611969)) (node (node (lf 18143888236565) (lf 6862999535715749363752) (lf 18143888236565) (lf 18143888236565)) (node (lf 12416622745) (lf 17181335680) (lf 12416622745) (lf 12416622745)) (node (lf 70925010214945) (lf 8191237162221244547104) (lf 70925010214945) (lf 70925010214945)) (lf 3178789))) (node (node (node (lf 106501) (lf 3342701) (lf 106501) (lf 106501)) (node (lf 10625612834976808796184) (lf 1144046259633373248) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 811075) (lf 5460875833932270125068) (lf 811075) (lf 811075)) (lf 9298240007368016167084)) (node (node (lf 81605370723245044522893318) (lf 774711504548495400) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 15772016813) (lf 990868890009886732) (lf 15772016813) (lf 15772016813)) (node (lf 184724396580936) (lf 666610815545278478) (lf 184724396580936) (lf 184724396580936)) (lf 16980599019)) (node (node (lf 10268893319) (lf 7822194192156302082076) (lf 10268893319) (lf 10268893319)) (node (lf 1466419) (lf 135801497845808) (lf 1466419) (lf 1466419)) (node (lf 12839492374438441811996) (lf 9445615752638705991700) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 9482770506747171569856)) (node (node (lf 1946329101) (lf 9298275998224501112872) (lf 1946329101) (lf 1946329101)) (node (lf 4362559517) (lf 8117197971152999383048) (lf 4362559517) (lf 4362559517)) (node (lf 15772459235) (lf 9445795903220870905888) (lf 15772459235) (lf 15772459235)) (lf 3408183))) (node (node (node (lf 2617368583) (lf 3219847) (lf 2617368583) (lf 2617368583)) (node (lf 106113677893777) (lf 135798813253640) (lf 106113677893777) (lf 106113677893777)) (node (lf 126457663258758) (lf 8117234002149041668108) (lf 126457663258758) (lf 126457663258758)) (lf 140753663525040)) (node (node (lf 97316510998665) (lf 131953073455150) (lf 97316510998665) (lf 97316510998665)) (node (lf 59926672416781) (lf 806229005626982420) (lf 59926672416781) (lf 59926672416781)) (node (lf 121510330785941) (lf 8191075022739054264334) (lf 121510330785941) (lf 121510330785941)) (lf 114852675792889672658419804)) (node (node (lf 10330428900450345598996) (lf 1080966175619760156) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1098979476296319124) (lf 13154803780) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 53332690034719) (lf 87971265249306) (lf 53332690034719) (lf 53332690034719)) (lf 3178765)) (node (node (lf 990879889489084564) (lf 1080973873275011116) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8389042205) (lf 5903624711100845686792) (lf 8389042205) (lf 8389042205)) (node (lf 1099008066820260036) (lf 8707863098672456384560) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3227973))) (node (node (node (lf 9740205152082650513412) (lf 756690503801831452) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 6778429481) (lf 882803942382665736) (lf 6778429481) (lf 6778429481)) (node (lf 745539) (lf 8191075021639542636556) (lf 745539) (lf 745539)) (lf 1728691)) (node (node (lf 10403111059) (lf 131955757809750) (lf 10403111059) (lf 10403111059)) (node (lf 11879702695) (lf 1112518860265586708) (lf 11879702695) (lf 11879702695)) (node (lf 14430134423) (lf 1152999578523009038) (lf 14430134423) (lf 14430134423)) (lf 8658083903)) (node (node (lf 1269787) (lf 9372062967922403770396) (lf 1269787) (lf 1269787)) (node (lf 1564823) (lf 122057803939920) (lf 1564823) (lf 1564823)) (node (lf 122610245099679) (lf 1153006175592775706) (lf 122610245099679) (lf 122610245099679)) (lf 3277077)) (node (node (lf 52231030431759) (lf 1144046258425413678) (lf 52231030431759) (lf 52231030431759)) (node (lf 12953575583) (lf 8707556831907562078216) (lf 12953575583) (lf 12953575583)) (node (lf 16174882985) (lf 999920069864292432) (lf 16174882985) (lf 16174882985)) (lf 3244369)))) (node (node (node (node (lf 1204357) (lf 3539297) (lf 1204357) (lf 1204357)) (node (lf 8191075032088930599054) (lf 9298059835337991585850) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115288670369) (lf 1062924286098538504) (lf 106115288670369) (lf 106115288670369)) (lf 1639378441399517284)) (node (node (lf 95117487743109) (lf 837755302262030364) (lf 95117487743109) (lf 95117487743109)) (node (lf 3825541129) (lf 806225706555179020) (lf 3825541129) (lf 3825541129)) (node (lf 663631) (lf 120955675049996) (lf 663631) (lf 663631)) (lf 2023639)) (node (node (lf 7822122132367603810436) (lf 1080973871932833816) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 106114751766697) (lf 87966299349024) (lf 106114751766697) (lf 106114751766697)) (node (lf 1810525) (lf 87970862596116) (lf 1810525) (lf 1810525)) (lf 14167680482238421467232)) (node (node (lf 15944730714125) (lf 9371756729744811786280) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711688377) (lf 1062970466325332060) (lf 16711688377) (lf 16711688377)) (node (lf 123710025212065) (lf 990879885126402080) (lf 123710025212065) (lf 123710025212065)) (lf 3309861))) (node (node (node (lf 565253) (lf 3309935) (lf 565253) (lf 565253)) (node (lf 10625756967207516209176) (lf 9298185950421209350228) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 11953940559313576148996) (lf 639588118269378572) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 9298240007367613317292)) (node (node (lf 783713206245908614) (lf 1008898685172187176) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 15772115119) (lf 806229005224329230) (lf 15772115119) (lf 15772115119)) (node (lf 14430150867) (lf 8707529813608332689422) (lf 14430150867) (lf 14430150867)) (lf 17114816731)) (node (node (lf 10671546503) (lf 9297933718055750565916) (lf 10671546503) (lf 10671546503)) (node (lf 417811) (lf 16577331248) (lf 417811) (lf 417811)) (node (lf 139103322218709) (lf 1062930883168305172) (lf 139103322218709) (lf 139103322218709)) (lf 3162371)) (node (node (lf 88521223397525) (lf 7822230229749414133804) (lf 88521223397525) (lf 88521223397525)) (node (lf 8389091381) (lf 5460875831733246869512) (lf 8389091381) (lf 8389091381)) (node (lf 1876069) (lf 8191237171017337569328) (lf 1876069) (lf 1876069)) (lf 3522871))) (node (node (node (lf 11208302727) (lf 3383707) (lf 11208302727) (lf 11208302727)) (node (lf 8265006124671624773784) (lf 806221308240166920) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 44535120437257) (lf 5903651734897633214476) (lf 44535120437257) (lf 44535120437257)) (lf 2023669)) (node (node (lf 792713258540826760) (lf 131953476108340) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 7315234829) (lf 806241100255068180) (lf 7315234829) (lf 7315234829)) (node (lf 134705007206549) (lf 96766553096206) (lf 134705007206549) (lf 134705007206549)) (lf 141304224719085)) (node (node (lf 88520954929301) (lf 9298023790048298139676) (lf 88520954929301) (lf 88520954929301)) (node (lf 516147) (lf 999906875724562483) (lf 516147) (lf 516147)) (node (lf 69825364451415) (lf 792718202181648410) (lf 69825364451415) (lf 69825364451415)) (lf 3293453)) (node (node (lf 1302559) (lf 1080981569856520236) (lf 1302559) (lf 1302559)) (node (lf 11658900736126495326236) (lf 81372987424776) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 1892519) (lf 1153029265336959044) (lf 1892519) (lf 1892519)) (lf 3375433))) (node (node (node (lf 92918464454789) (lf 1135001672419401772) (lf 92918464454789) (lf 92918464454789)) (node (lf 10773348927599102148612) (lf 98415418146824) (lf 10773348927599102148612) (lf 10773348927599102148612)) (node (lf 1695949) (lf 792710505600253964) (lf 1695949) (lf 1695949)) (lf 16980582645)) (node (node (lf 1220629) (lf 138554572406908) (lf 1220629) (lf 1220629)) (node (lf 11745419407) (lf 792718204798894106) (lf 11745419407) (lf 11745419407)) (node (lf 6376104027) (lf 140747018862606) (lf 6376104027) (lf 6376104027)) (lf 141304358756543)) (node (node (lf 85232590957989897477251082) (lf 1080958479172468766) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 9076653869361316282518) (lf 14764703795) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9371954918371161129118) (lf 140747824168986) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3490073)) (node (node (lf 88521357615255) (lf 1080966177230372916) (lf 88521357615255) (lf 88521357615255)) (node (lf 17114325179) (lf 8191075019440519381000) (lf 17114325179) (lf 17114325179)) (node (lf 1117019166727536808) (lf 1153043558988234832) (lf 1117019166727536808) (lf 1117019166727536808)) (lf 3490135))))) (node (node (node (node (node (lf 286725) (lf 3277149) (lf 286725) (lf 286725)) (node (lf 122606352326807) (lf 8412670159695316156468) (lf 122606352326807) (lf 122606352326807)) (node (lf 4362592305) (lf 8117360100739585015816) (lf 4362592305) (lf 4362592305)) (node (lf 7315742819) (lf 140752387571806) (lf 7315742819) (lf 7315742819))) (node (node (lf 7379454317793297612932) (lf 702645114417414168) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11342766243) (lf 9127780360) (lf 11342766243) (lf 11342766243)) (node (lf 1925339) (lf 882782498147827724) (lf 1925339) (lf 1925339)) (lf 16980549813)) (node (node (lf 83418980732527781374738436) (lf 6641530511643681980440) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35737416622125) (lf 12013748250) (lf 35737416622125) (lf 35737416622125)) (node (lf 104576584825608357357961242) (lf 9445732842930482954254) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1148555360443547838)) (node (node (lf 120409073901723) (lf 6641602578033813061672) (lf 120409073901723) (lf 120409073901723)) (node (lf 4362543145) (lf 14899634270) (lf 4362543145) (lf 4362543145)) (node (lf 53332690051105) (lf 792721500716531744) (lf 53332690051105) (lf 53332690051105)) (lf 3326235))) (node (node (node (lf 89070240841860) (lf 3506535) (lf 89070240841860) (lf 89070240841860)) (node (lf 1318945) (lf 8412670166292385923136) (lf 1318945) (lf 1318945)) (node (lf 1153027620231119024) (lf 140746616209416) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 139104396091627)) (node (node (lf 918828891648401540) (lf 1144000076923781148) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 101716705222793) (lf 882803942651101196) (lf 101716705222793) (lf 101716705222793)) (node (lf 1827023) (lf 8707854071681992327180) (lf 1827023) (lf 1827023)) (lf 17249018041)) (node (node (lf 1677910035) (lf 6641584557038233780252) (lf 1677910035) (lf 1677910035)) (node (lf 132504104607889) (lf 999887084515123232) (lf 132504104607889) (lf 132504104607889)) (node (lf 53332555767837) (lf 792714903646765076) (lf 53332555767837) (lf 53332555767837)) (lf 141304224751857)) (node (node (lf 6241361947) (lf 9371810772940340330536) (lf 6241361947) (lf 6241361947)) (node (lf 4228341787) (lf 5239505895649074839560) (lf 4228341787) (lf 4228341787)) (node (lf 1153045214564941984) (lf 129753110380576) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3178801))) (node (node (node (lf 13221601413) (lf 3506547) (lf 13221601413) (lf 13221601413)) (node (lf 106113677910169) (lf 9298276029010826690656) (lf 106113677910169) (lf 106113677910169)) (node (lf 1026937276964864197) (lf 9445372553860781031436) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 1648386739964330030)) (node (node (lf 79724190736521) (lf 810742500590780460) (lf 79724190736521) (lf 79724190736521)) (node (lf 128655344124066) (lf 78073312182286) (lf 128655344124066) (lf 128655344124066)) (node (lf 1744981) (lf 84671925010446) (lf 1744981) (lf 1744981)) (lf 68727732019293)) (node (node (lf 13745439023113) (lf 7379508363183486566428) (lf 13745439023113) (lf 13745439023113)) (node (lf 1482805) (lf 1062947930162167856) (lf 1482805) (lf 1482805)) (node (lf 8265136760400524181660) (lf 140747421515796) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3358983)) (node (node (lf 121506572230797) (lf 9371756731943835041836) (lf 121506572230797) (lf 121506572230797)) (node (lf 4362510365) (lf 639585919246123016) (lf 4362510365) (lf 4362510365)) (node (lf 15906676963) (lf 1062946276331094064) (lf 15906676963) (lf 15906676963)) (lf 3309885))) (node (node (node (lf 1237127) (lf 3277185) (lf 1237127) (lf 1237127)) (node (lf 811043) (lf 666607519627640840) (lf 811043) (lf 811043)) (node (lf 1646789) (lf 8117261023746805940236) (lf 1646789) (lf 1646789)) (lf 2023651)) (node (node (lf 1543675923) (lf 1135009370343440442) (lf 1543675923) (lf 1543675923)) (node (lf 129754184654988) (lf 9932529684) (lf 129754184654988) (lf 129754184654988)) (node (lf 1098995421161226388) (lf 107761669537806) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1153060609606975724)) (node (node (lf 101715094446217) (lf 9150593952646429409308) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564857) (lf 655411) (lf 1564857) (lf 1564857)) (node (lf 105785658228184424664121374) (lf 107762474844186) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3260687)) (node (node (lf 34636831121423) (lf 1135039059036438572) (lf 34636831121423) (lf 34636831121423)) (node (lf 8523358271) (lf 5903651732698609958920) (lf 8523358271) (lf 8523358271)) (node (lf 16175128777) (lf 8191345268403510935620) (lf 16175128777) (lf 16175128777)) (lf 3195211)))) (node (node (node (node (lf 548871) (lf 3211615) (lf 548871) (lf 548871)) (node (lf 87421577519247) (lf 9298167918430513791028) (lf 87421577519247) (lf 87421577519247)) (node (lf 8657575985) (lf 107761266884616) (lf 8657575985) (lf 8657575985)) (node (lf 15906726115) (lf 9445795936206219739228) (lf 15906726115) (lf 15906726115))) (node (node (lf 122891) (lf 900803498022076440) (lf 122891) (lf 122891)) (node (lf 15503581351) (lf 999873890375589896) (lf 15503581351) (lf 15503581351)) (node (lf 13758931085) (lf 8707745985290935238668) (lf 13758931085) (lf 13758931085)) (lf 991351)) (node (node (lf 86321931657363) (lf 1080950782188306456) (lf 86321931657363) (lf 86321931657363)) (node (lf 1369121227842879528) (lf 999883785980239898) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14832853147) (lf 84672327663636) (lf 14832853147) (lf 14832853147)) (lf 70927023841345)) (node (node (lf 981886983818403986) (lf 8264916056523206393896) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8120639513) (lf 15839158380) (lf 8120639513) (lf 8120639513)) (node (lf 70925010313297) (lf 8707655924293503942688) (lf 70925010313297) (lf 70925010313297)) (lf 3211553))) (node (node (node (lf 73733) (lf 3244397) (lf 73733) (lf 73733)) (node (lf 53330676293663) (lf 9371954901322555981888) (lf 53330676293663) (lf 53330676293663)) (node (lf 1153027619828400288) (lf 8707863076682223829000) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 139104127590573)) (node (node (lf 9961593097067773902854) (lf 1008893187614048286) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 828759099802173576) (lf 12013633548) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1513262256791076936) (lf 5682263785514463297550) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 8523833435)) (node (node (lf 5838725143) (lf 6641602571436743295004) (lf 5838725143) (lf 5838725143)) (node (lf 8855301943827497320592) (lf 882803945067020336) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 12839366271999406669852) (lf 882786896194338836) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 141303419248833)) (node (node (lf 2214830093) (lf 9298167911833444024360) (lf 2214830093) (lf 2214830093)) (node (lf 1126004372998078618) (lf 7231754255613330292744) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7181492323) (lf 9445723845626832846880) (lf 7181492323) (lf 7181492323)) (lf 3309873))) (node (node (node (lf 1543577607) (lf 3449251) (lf 1543577607) (lf 1543577607)) (node (lf 88521223381137) (lf 1135043461646352504) (lf 88521223381137) (lf 88521223381137)) (node (lf 1026937276964839556) (lf 7231790286609372577804) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 16175177905)) (node (node (lf 97316511015049) (lf 1135001673762045996) (lf 97316511015049) (lf 97316511015049)) (node (lf 7315267629) (lf 16577052686) (lf 7315267629) (lf 7315267629)) (node (lf 51132995510293) (lf 720654011073822734) (lf 51132995510293) (lf 51132995510293)) (lf 8658067565)) (node (node (lf 31338296188937) (lf 9371756723147742019612) (lf 31338296188937) (lf 31338296188937)) (node (lf 101167217918100) (lf 107760126132292) (lf 101167217918100) (lf 101167217918100)) (node (lf 9298167940976408625308) (lf 8707863083279293595668) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3211529)) (node (node (lf 121506572181645) (lf 8265006130714777223212) (lf 121506572181645) (lf 121506572181645)) (node (lf 8389140509) (lf 8707502788712033533960) (lf 8389140509) (lf 8389140509)) (node (lf 15906676933) (lf 140749300564016) (lf 15906676933) (lf 15906676933)) (lf 3547567))) (node (node (node (lf 40134926082057) (lf 16107307019) (lf 40134926082057) (lf 40134926082057)) (node (lf 6778331171) (lf 806232303356608520) (lf 6778331171) (lf 6778331171)) (node (lf 745551) (lf 7231844329804901122060) (lf 745551) (lf 745551)) (lf 2056371)) (node (node (lf 82814444134824463330082835) (lf 131954818285640) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3288719375) (lf 990890334245060628) (lf 3288719375) (lf 3288719375)) (node (lf 1540295950055694358) (lf 9530114062) (lf 1540295950055694358) (lf 1540295950055694358)) (lf 1153060609204256988)) (node (node (lf 828750302635278484) (lf 1135039057962696732) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1466535) (lf 120952453726259) (lf 1466535) (lf 1466535)) (node (lf 140202833862871) (lf 10335420442) (lf 140202833862871) (lf 140202833862871)) (lf 3178773)) (node (node (lf 34636696870927) (lf 8265006131814288850990) (lf 34636696870927) (lf 34636696870927)) (node (lf 8523341855) (lf 84671522357256) (lf 8523341855) (lf 8523341855)) (node (lf 16175112361) (lf 14898937936) (lf 16175112361) (lf 16175112361)) (lf 3342667)))) (node (node (node (node (lf 548899) (lf 3440993) (lf 548899) (lf 548899)) (node (lf 122606218043535) (lf 1144046258828066868) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115691323553) (lf 9127460872) (lf 106115691323553) (lf 106115691323553)) (lf 2056427)) (node (node (lf 1206988890263601156) (lf 756690508969213980) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 2751782921) (lf 1152996279987888136) (lf 2751782921) (lf 2751782921)) (node (lf 1062970472097415308) (lf 999876089399083020) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 2040055)) (node (node (lf 117108525703317) (lf 1080958478769815576) (lf 117108525703317) (lf 117108525703317)) (node (lf 97318524493969) (lf 792721498770374688) (lf 97318524493969) (lf 97318524493969)) (node (lf 14698569883) (lf 6493974571253223391252) (lf 14698569883) (lf 14698569883)) (lf 70926889590881)) (node (node (lf 18143888236557) (lf 7084360464600666636328) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711622837) (lf 17180917879) (lf 16711622837) (lf 16711622837)) (node (lf 12987084341976450695248) (lf 8707745996286051516448) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3195173))) (node (node (node (lf 4630618117) (lf 3162479) (lf 4630618117) (lf 4630618117)) (node (lf 10625756950164884652056) (lf 1080980472223924296) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1613893) (lf 5903597691702104670220) (lf 1613893) (lf 1613893)) (lf 8855504637150434525356)) (node (node (lf 96216999387271) (lf 810740301567524904) (lf 96216999387271) (lf 96216999387271)) (node (lf 12550774947) (lf 990890333708189708) (lf 12550774947) (lf 12550774947)) (node (lf 5839167571) (lf 81373390077966) (lf 5839167571) (lf 5839167571)) (lf 16980599003)) (node (node (lf 14429659287) (lf 8264916049926136627228) (lf 14429659287) (lf 14429659287)) (node (lf 434227) (lf 11811577904) (lf 434227) (lf 434227)) (node (lf 139103322218715) (lf 9932767252) (lf 139103322218715) (lf 139103322218715)) (lf 9482770506746634698944)) (node (node (lf 51129237020685) (lf 9372080988917983051816) (lf 51129237020685) (lf 51129237020685)) (node (lf 8389140539) (lf 8190984947447971807240) (lf 8389140539) (lf 8389140539)) (node (lf 15369789603) (lf 882802289357127728) (lf 15369789603) (lf 15369789603)) (lf 3424567))) (node (node (node (lf 9666265043505212620807) (lf 3416479) (lf 9666265043505212620807) (lf 9666265043505212620807)) (node (lf 123705863938193) (lf 135800423866400) (lf 123705863938193) (lf 123705863938193)) (node (lf 126458200129670) (lf 8191020978444014092300) (lf 126458200129670) (lf 126458200129670)) (lf 958515)) (node (node (lf 97317584773261) (lf 837768496401563700) (lf 97317584773261) (lf 97317584773261)) (node (lf 368653) (lf 720657307662549012) (lf 368653) (lf 368653)) (node (lf 117112149942421) (lf 8707583856803861233678) (lf 117112149942421) (lf 117112149942421)) (lf 141304224768237)) (node (node (lf 10330428896601853558792) (lf 9297996768450533867548) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 134152566751380) (lf 13154312260) (lf 134152566751380) (lf 134152566751380)) (node (lf 69825498701911) (lf 8117288053041151606810) (lf 69825498701911) (lf 69825498701911)) (lf 3195149)) (node (node (lf 990879889489084556) (lf 8265096202707324796972) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8388976669) (lf 6493920521460625080328) (lf 8388976669) (lf 8388976669)) (node (lf 1892455) (lf 13153992772) (lf 1892455) (lf 1892455)) (lf 3260741))) (node (node (node (lf 9740205152083657170950) (lf 131951864864796) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 10773132750418941853700) (lf 882780301741817864) (lf 10773132750418941853700) (lf 10773132750418941853700)) (node (lf 876611) (lf 8707583855704349605900) (lf 876611) (lf 876611)) (lf 9224480056518695862450)) (node (node (lf 14161207443) (lf 131956428898400) (lf 14161207443) (lf 14161207443)) (node (lf 12819243183) (lf 1153002877057654804) (lf 12819243183) (lf 12819243183)) (node (lf 14967038103) (lf 120955809267726) (lf 14967038103) (lf 14967038103)) (lf 115457138711704186634616894)) (node (node (lf 50031738740763) (lf 9372080982320913285148) (lf 50031738740763) (lf 50031738740763)) (node (lf 2023615) (lf 122053777408080) (lf 2023615) (lf 2023615)) (node (lf 140202699579551) (lf 120956614574106) (lf 140202699579551) (lf 140202699579551)) (lf 3326229)) (node (node (lf 86441664369572614550798358) (lf 7084387492795500675124) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 17114341567) (lf 7231844327605877866504) (lf 17114341567) (lf 17114341567)) (node (lf 1117024664420122824) (lf 1062970465587003472) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3260753)))) (node (node (node (node (lf 1335429) (lf 3162467) (lf 1335429) (lf 1335429)) (node (lf 8191210140627843104918) (lf 1080987068354265146) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 141300197695665) (lf 1152996279988125704) (lf 141300197695665) (lf 141300197695665)) (lf 1639370194860933164)) (node (node (lf 95118293082253) (lf 864776900026302492) (lf 95118293082253) (lf 95118293082253)) (node (lf 10920724719606218145800) (lf 806229005090111500) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 5436465167) (lf 122055186694156) (lf 5436465167) (lf 5436465167)) (lf 13872528070710259515448)) (node (node (lf 7822230220957885309074) (lf 1080987066072563736) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 106114751766673) (lf 98417028759584) (lf 106114751766673) (lf 106114751766673)) (node (lf 68725987057755) (lf 8117288049742616723476) (lf 68725987057755) (lf 68725987057755)) (lf 14167680482238421270592)) (node (node (lf 1946378261) (lf 7084387486198430908456) (lf 1946378261) (lf 1946378261)) (node (lf 12416524441) (lf 1153042459476590643) (lf 12416524441) (lf 12416524441)) (node (lf 141302345490593) (lf 999887084515360800) (lf 141302345490593) (lf 141302345490593)) (lf 3326245))) (node (node (node (lf 9463472261) (lf 3342703) (lf 9463472261) (lf 9463472261)) (node (lf 88521357631633) (lf 1080987070233313366) (lf 88521357631633) (lf 88521357631633)) (node (lf 11953940565910645915652) (lf 78074720927756) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 8523702319)) (node (node (lf 927828394321764486) (lf 131952670801960) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 102266259734690) (lf 1112477078420455438) (lf 102266259734690) (lf 102266259734690)) (node (lf 14698602707) (lf 9445399576558056931342) (lf 14698602707) (lf 14698602707)) (lf 17114816699)) (node (node (lf 14429708439) (lf 9371720694350722990108) (lf 14429708439) (lf 14429708439)) (node (lf 1482931) (lf 990888681219186736) (lf 1482931) (lf 1482931)) (node (lf 123709890928797) (lf 1153002877057892372) (lf 123709890928797) (lf 123709890928797)) (lf 3195139)) (node (node (lf 88521223397517) (lf 8264952087519248678956) (lf 88521223397517) (lf 88521223397517)) (node (lf 3959791645) (lf 5682236760618164142088) (lf 3959791645) (lf 3959791645)) (node (lf 7315693667) (lf 8707746005082144538672) (lf 7315693667) (lf 7315693667)) (lf 3359035))) (node (node (node (lf 1122439) (lf 3408255) (lf 1122439) (lf 1122439)) (node (lf 8265006124671624773776) (lf 1112466082901360648) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 180325276262468) (lf 6493947545257412608012) (lf 180325276262468) (lf 180325276262468)) (lf 2056437)) (node (node (lf 792721505079378060) (lf 1135006071808557108) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 11879686285) (lf 792714906264010772) (lf 11879686285) (lf 11879686285)) (node (lf 134704470204565) (lf 8117360104038119899150) (lf 134704470204565) (lf 134704470204565)) (lf 141304224719069)) (node (node (lf 84122774184073) (lf 9298059818845317169180) (lf 84122774184073) (lf 84122774184073)) (node (lf 417831) (lf 999906881429028932) (lf 417831) (lf 417831)) (node (lf 69825364451359) (lf 96767358402586) (lf 69825364451359) (lf 69825364451359)) (lf 3326221)) (node (node (lf 18144022454287) (lf 1080987067414741036) (lf 18144022454287) (lf 18144022454287)) (node (lf 11658900732827557789724) (lf 8117233999950018412552) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 16175128805) (lf 120959433146436) (lf 16175128805) (lf 16175128805)) (lf 3424585))) (node (node (node (lf 92919001325701) (lf 131954280783936) (lf 92919001325701) (lf 92919001325701)) (node (lf 10773348927599370584068) (lf 74774777298952) (lf 10773348927599370584068) (lf 10773348927599370584068)) (node (lf 1794253) (lf 96766418878476) (lf 1794253) (lf 1794253)) (lf 16712114389)) (node (node (lf 46730922074131) (lf 139654084034686) (lf 46730922074131) (lf 46730922074131)) (node (lf 12819226767) (lf 882803943590625306) (lf 12819226767) (lf 12819226767)) (node (lf 6241869851) (lf 8191345238716696985614) (lf 6241869851) (lf 6241869851)) (lf 1153061709118619870)) (node (node (lf 85232590957988797898440714) (lf 1080962877219045406) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1515577) (lf 14765416540) (lf 1515577) (lf 1515577)) (node (lf 9371950412022486253726) (lf 8191345245313766752282) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3522841)) (node (node (lf 88521357615247) (lf 8265006135112823734324) (lf 88521357615247) (lf 88521357615247)) (node (lf 12819226783) (lf 8707583853505326350344) (lf 12819226783) (lf 12819226783)) (node (lf 1117024664419893416) (lf 122060555403356) (lf 1117024664419893416) (lf 1117024664419893416)) (lf 3539287))))) (node (node (node (node (node (lf 90119) (lf 3293533) (lf 90119) (lf 90119)) (node (lf 105014166282383) (lf 1080980470881746996) (lf 105014166282383) (lf 105014166282383)) (node (lf 70922862583857) (lf 8191147077034557440008) (lf 70922862583857) (lf 70922862583857)) (node (lf 8255283307) (lf 140753327095916) (lf 8255283307) (lf 8255283307))) (node (node (lf 7379454317793767399558) (lf 711652313672171544) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11745435815) (lf 16577003528) (lf 11745435815) (lf 11745435815)) (node (lf 128657491869900) (lf 107761535320076) (lf 128657491869900) (lf 128657491869900)) (lf 16443547861)) (node (node (lf 83418980840616371656237074) (lf 8264843990133075312664) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 35737416622121) (lf 10335739930) (lf 35737416622121) (lf 35737416622121)) (node (lf 14967087323) (lf 6493947549655459119124) (lf 14967087323) (lf 14967087323)) (lf 2105473)) (node (node (lf 837756402579759250) (lf 6862963506918730334248) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4362543129) (lf 14899142750) (lf 4362543129) (lf 4362543129)) (node (lf 70925010329681) (lf 96767761055776) (lf 70925010329681) (lf 70925010329681)) (lf 3408159))) (node (node (node (lf 1089541) (lf 3539303) (lf 1089541) (lf 1089541)) (node (lf 35736342749213) (lf 1080987068756918336) (lf 35736342749213) (lf 35736342749213)) (node (lf 1153027620231119008) (lf 8191345235418162102280) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 139104127639781)) (node (node (lf 918828892453732493) (lf 774706006990356510) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12416589993) (lf 882782500765073420) (lf 12416589993) (lf 12416589993)) (node (lf 1695887) (lf 9445723834631716569100) (lf 1695887) (lf 1695887)) (lf 1153058410315284664)) (node (node (lf 2080579607) (lf 6862945485923151052828) (lf 2080579607) (lf 2080579607)) (node (lf 7084346957107568115856) (lf 1062937480237834272) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 68725987057693) (lf 96766955749396) (lf 68725987057693) (lf 68725987057693)) (lf 141304224751809)) (node (node (lf 18143888187405) (lf 1080980470076440616) (lf 18143888187405) (lf 18143888187405)) (node (lf 11585104751532957909018) (lf 5460866824533992112136) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 140752589668512) (lf 140748226822176) (lf 140752589668512) (lf 140752589668512)) (lf 3211569))) (node (node (node (lf 13221666949) (lf 3539315) (lf 13221666949) (lf 13221666949)) (node (lf 123705863954585) (lf 9372063005305799114848) (lf 123705863954585) (lf 123705863954585)) (node (lf 954875284611965060) (lf 5682263784414951669772) (lf 954875284611965060) (lf 954875284611965060)) (lf 1648386739695894574)) (node (node (lf 88520417992845) (lf 837764098355052588) (lf 88520417992845) (lf 88520417992845)) (node (lf 1417261) (lf 135799216144398) (lf 1417261) (lf 1417261)) (node (lf 51132995625029) (lf 8191048001141289992206) (lf 51132995625029) (lf 51132995625029)) (lf 8389615725)) (node (node (lf 18143619751945) (lf 7822230220953321111580) (lf 18143619751945) (lf 18143619751945)) (node (lf 466997) (lf 1062946277069520944) (lf 466997) (lf 466997)) (node (lf 9298167940976811344028) (lf 8191345242015231868948) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3383707)) (node (node (lf 88521223348365) (lf 7084387488397454164012) (lf 88521223348365) (lf 88521223348365)) (node (lf 8389140533) (lf 78074452492296) (lf 8389140533) (lf 8389140533)) (node (lf 15369789637) (lf 120958090969136) (lf 15369789637) (lf 15369789637)) (lf 3326269))) (node (node (node (lf 1368199) (lf 3309953) (lf 1368199) (lf 1368199)) (node (lf 1368227) (lf 693629112828510216) (lf 1368227) (lf 1368227)) (node (lf 13490495625) (lf 8191048000041778364428) (lf 13490495625) (lf 13490495625)) (lf 2023635)) (node (node (lf 1812111379) (lf 1026926277821235264) (lf 1812111379) (lf 1812111379)) (node (lf 1433647) (lf 12013699092) (lf 1433647) (lf 1433647)) (node (lf 1098999269653250196) (lf 8117450176030667472910) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 1153060609606975708)) (node (node (lf 101715631349897) (lf 9298167905236374257692) (lf 101715631349897) (lf 101715631349897)) (node (lf 1515687) (lf 1466448) (lf 1515687) (lf 1515687)) (node (lf 105785658228184424395685918) (lf 8117450182627737239578) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3293455)) (node (node (lf 52229017165839) (lf 1144046258291195948) (lf 52229017165839) (lf 52229017165839)) (node (lf 4228341791) (lf 6493947543058389352456) (lf 4228341791) (lf 4228341791)) (node (lf 16175128745) (lf 8707854102468317904964) (lf 16175128745) (lf 16175128745)) (lf 3244363)))) (node (node (node (node (lf 286731) (lf 3318163) (lf 286731) (lf 286731)) (node (lf 105014032031887) (lf 1080989266974900276) (lf 105014032031887) (lf 105014032031887)) (node (lf 8657575969) (lf 8117450172732132589576) (lf 8657575969) (lf 8657575969)) (node (lf 16846266603) (lf 9445795937305731367006) (lf 16846266603) (lf 16846266603))) (node (node (lf 221195) (lf 1008889889079164952) (lf 221195) (lf 221195)) (node (lf 8486285992611741450374) (lf 999897532694511624) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15906611405) (lf 9445615748240659480588) (lf 15906611405) (lf 15906611405)) (lf 1040503)) (node (node (lf 117108525670547) (lf 6346436649659320827928) (lf 117108525670547) (lf 117108525670547)) (node (lf 1369129474381430828) (lf 1062947928685772826) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14967070931) (lf 8117261028144852451348) (lf 14967070931) (lf 14967070931)) (lf 70927023808609)) (node (node (lf 981886983952621714) (lf 1080958479843557416) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12953526453) (lf 15838666860) (lf 12953526453) (lf 12953526453)) (node (lf 53332555735073) (lf 107762877497376) (lf 53332555735073) (lf 53332555735073)) (lf 3277089))) (node (node (node (lf 4630585349) (lf 3260781) (lf 4630585349) (lf 4630585349)) (node (lf 53330676293661) (lf 1117024661869101120) (lf 53330676293661) (lf 53330676293661)) (node (lf 565315) (lf 9445732839631948070920) (lf 565315) (lf 565315)) (lf 139104127393965)) (node (node (lf 9961593105863866925062) (lf 131951999713310) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 11745468579) (lf 9396215820) (lf 11745468579) (lf 11745468579)) (node (lf 184723389923400) (lf 6493920524759159963662) (lf 184723389923400) (lf 184723389923400)) (lf 8523833403)) (node (node (lf 10268893331) (lf 6862963500321660567580) (lf 10268893331) (lf 10268893331)) (node (lf 8855301943827497287824) (lf 96762392371248) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 12839492374438441861148) (lf 107762072190996) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 9482770506747171700960)) (node (node (lf 51129505521677) (lf 9371954888128416448552) (lf 51129505521677) (lf 51129505521677)) (node (lf 4362559541) (lf 630578719991365640) (lf 4362559541) (lf 4362559541)) (node (lf 106993846205060452603936802) (lf 8707863089876363362336) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3326257))) (node (node (node (lf 2617319431) (lf 3506553) (lf 2617319431) (lf 2617319431)) (node (lf 106113677893785) (lf 1144050660901109880) (lf 106113677893785) (lf 106113677893785)) (node (lf 126458200178888) (lf 666609716033650700) (lf 126458200178888) (lf 126458200178888)) (lf 141303419347121)) (node (node (lf 97317584773263) (lf 1144008873016803372) (lf 97317584773263) (lf 97317584773263)) (node (lf 3288702989) (lf 990890333842407438) (lf 3288702989) (lf 3288702989)) (node (lf 64327135043605) (lf 87970459942926) (lf 64327135043605) (lf 64327135043605)) (lf 8658067549)) (node (node (lf 84626873552489231146975240) (lf 7084387479601361141788) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 134152768102578) (lf 135802840023108) (lf 134152768102578) (lf 134152768102578)) (node (lf 1826911) (lf 9445732846229017837588) (lf 1826911) (lf 1826911)) (lf 3227913)) (node (node (lf 720662262378037388) (lf 1080969475228434476) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 3557138461) (lf 9445372551661757775880) (lf 3557138461) (lf 3557138461)) (node (lf 16443547845) (lf 8191345257408394657840) (lf 16443547845) (lf 16443547845)) (lf 3178821))) (node (node (node (lf 9740061028098481635332) (lf 16107307075) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 3557138473) (lf 792708304630841352) (lf 3557138473) (lf 3557138473)) (node (lf 876623) (lf 87970325725196) (lf 876623) (lf 876623)) (lf 1859795)) (node (node (lf 10403094675) (lf 1026937272937513044) (lf 10403094675) (lf 10403094675)) (node (lf 3154436111) (lf 999880487445356564) (lf 3154436111) (lf 3154436111)) (node (lf 14967038163) (lf 990869989521752078) (lf 14967038163) (lf 14967038163)) (lf 2089087)) (node (node (lf 828750302635278472) (lf 1144046257217454108) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1466519) (lf 120958292295760) (lf 1466519) (lf 1466519)) (node (lf 123710025162911) (lf 990876586591518746) (lf 123710025162911) (lf 123710025162911)) (lf 3195157)) (node (node (lf 52228882915343) (lf 1080969475362652206) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953575611) (lf 8117261021547782684680) (lf 12953575611) (lf 12953575611)) (node (lf 16711983273) (lf 15838576720) (lf 16711983273) (lf 16711983273)) (lf 3178833)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490145) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 122608365592719) (lf 8265006138411358617658) (lf 122608365592719) (lf 122608365592719)) (node (lf 141300197744817) (lf 990866690986868744) (lf 141300197744817) (lf 141300197744817)) (lf 1941613)) (node (node (lf 1206988891270258698) (lf 774704907478728732) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 3825606697) (lf 1153019920025387016) (lf 3825606697) (lf 3825606697)) (node (lf 1695823) (lf 1062926485121794060) (lf 1695823) (lf 1695823)) (lf 2089207)) (node (node (lf 117110136316053) (lf 9371720692151699734552) (lf 117110136316053) (lf 117110136316053)) (node (lf 106114751783057) (lf 882793492458659872) (lf 106114751783057) (lf 106114751783057)) (node (lf 16846119067) (lf 7231844334202947633172) (lf 16846119067) (lf 16846119067)) (lf 70926889590849)) (node (node (lf 2214830107) (lf 8264952085320225423400) (lf 2214830107) (lf 2214830107)) (node (lf 12953526441) (lf 999920075568562268) (lf 12953526441) (lf 12953526441)) (node (lf 12987084341976450695200) (lf 9445615759235775758368) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3227941))) (node (node (node (lf 172037) (lf 3211631) (lf 172037) (lf 172037)) (node (lf 10625756967207516225564) (lf 1080987069293789256) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 55531042054213) (lf 6493893502061884063756) (lf 55531042054213) (lf 55531042054213)) (lf 9298240007368015970476)) (node (node (lf 96217938927759) (lf 837761899331797032) (lf 96217938927759) (lf 96217938927759)) (node (lf 15772115117) (lf 999876089398845452) (lf 15772115117) (lf 15772115117)) (node (lf 6107603027) (lf 8117234003248553295886) (lf 6107603027) (lf 6107603027)) (lf 16980598971)) (node (node (lf 10671546515) (lf 8412490002516081475612) (lf 10671546515) (lf 10671546515)) (node (lf 483379) (lf 12013928496) (lf 483379) (lf 483379)) (node (lf 123709890977949) (lf 990873288056635412) (lf 123709890977949) (lf 123709890977949)) (lf 9482770504547611443392)) (node (node (lf 6241361941) (lf 6862999537914772619308) (lf 6241361941) (lf 6241361941)) (node (lf 3959857197) (lf 8707493781512778776584) (lf 3959857197) (lf 3959857197)) (node (lf 15772475619) (lf 107763951239216) (lf 15772475619) (lf 15772475619)) (lf 3473719))) (node (node (node (lf 9597689991) (lf 3441021) (lf 9597689991) (lf 9597689991)) (node (lf 106113677861009) (lf 2023475) (lf 106113677861009) (lf 106113677861009)) (node (lf 126458200178822) (lf 8707529812508821061644) (lf 126458200178822) (lf 126458200178822)) (lf 1007667)) (node (node (lf 97317584773257) (lf 864790094165835828) (lf 97317584773257) (lf 97317584773257)) (node (lf 892973) (lf 1112477078823108628) (lf 892973) (lf 892973)) (node (lf 134705007206597) (lf 7231916388498450808846) (lf 134705007206597) (lf 134705007206597)) (lf 141304224768221)) (node (node (lf 10330428900450345598984) (lf 8265006121918684200988) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 466995) (lf 16577495108) (lf 466995) (lf 466995)) (node (lf 53332690001951) (lf 8707583863400931000346) (lf 53332690001951) (lf 53332690001951)) (lf 3244301)) (node (node (lf 990878240020267148) (lf 1080980470344876076) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11658630516849915559964) (lf 7231790284410349322248) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 1612353544697692198) (lf 990899676335702084) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 3293509))) (node (node (node (lf 9740205152083657170948) (lf 131952938418187) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 10773348927599370633250) (lf 1112496869227397128) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 876635) (lf 9445453618654073847820) (lf 876635) (lf 876635)) (lf 8121131061)) (node (node (lf 14161240211) (lf 131956697333860) (lf 14161240211) (lf 14161240211)) (node (lf 11879702671) (lf 720660606197432346) (lf 11879702671) (lf 11879702671)) (node (lf 1108007568553951382) (lf 122055320911886) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 141304358985951)) (node (node (lf 85231410240267290920763402) (lf 6641584558137745408030) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1368215) (lf 129754385449040) (lf 1368215) (lf 1368215)) (node (lf 9371954918371161194702) (lf 122056126218266) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3375385)) (node (node (lf 86441664369572614550765582) (lf 7379535397975390371892) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12819325103) (lf 87970057289736) (lf 12819325103) (lf 12819325103)) (node (lf 1117024664420122792) (lf 1153042459476590672) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3293521)))) (node (node (node (node (lf 1204359) (lf 3309923) (lf 1204359) (lf 1204359)) (node (lf 8191210140627843104910) (lf 9298167921729048674362) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 141300197695649) (lf 120955406614536) (lf 141300197695649) (lf 141300197695649)) (lf 1639378441399517228)) (node (node (lf 95118293049477) (lf 900805697045331996) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318121824393) (lf 720652909616037900) (lf 97318121824393) (lf 97318121824393)) (node (lf 778319) (lf 129751768203276) (lf 778319) (lf 778319)) (lf 1693419988264583224)) (node (node (lf 7822230218758660702340) (lf 9371954879332323426328) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 132503030833297) (lf 10737836064) (lf 132503030833297) (lf 132503030833297)) (node (lf 68725718605909) (lf 8707583860102396117012) (lf 68725718605909) (lf 68725718605909)) (lf 141304359002305)) (node (node (lf 51129237069845) (lf 9297996775047603634216) (lf 51129237069845) (lf 51129237069845)) (node (lf 16711622809) (lf 1153042459476811868) (lf 16711622809) (lf 16711622809)) (node (lf 141302345474209) (lf 1153009474127659040) (lf 141302345474209) (lf 141302345474209)) (lf 3375401))) (node (node (node (lf 10000343173) (lf 3482023) (lf 10000343173) (lf 10000343173)) (node (lf 106113677910173) (lf 1117024664016584800) (lf 106113677910173) (lf 106113677910173)) (node (lf 125908377215173) (lf 8117206980551277395980) (lf 125908377215173) (lf 125908377215173)) (lf 8523472943)) (node (node (lf 927837190414786694) (lf 1116985076229275688) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 128654538801314) (lf 882803942785318926) (lf 128654538801314) (lf 128654538801314)) (node (lf 14430134419) (lf 6493947546356924235790) (lf 14430134419) (lf 14430134419)) (lf 16846119099)) (node (node (lf 7895918115861830975622) (lf 6641611578635998052380) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1532083) (lf 999895880608145456) (lf 1532083) (lf 1532083)) (node (lf 139103322218653) (lf 120956211920916) (lf 139103322218653) (lf 139103322218653)) (lf 3227907)) (node (node (lf 121506840682651) (lf 8412526040109193527340) (lf 121506840682651) (lf 121506840682651)) (node (lf 8389091373) (lf 5903597689503081414664) (lf 8389091373) (lf 8389091373)) (node (lf 7852630117) (lf 11811815472) (lf 7852630117) (lf 7852630117)) (lf 3440955))) (node (node (node (lf 10134610055) (lf 3441023) (lf 10134610055) (lf 10134610055)) (node (lf 8265006124671624741008) (lf 806222407751811080) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1477224663142137864) (lf 7231817308207136849932) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 2007251)) (node (node (lf 792721505079378056) (lf 1144013271063314484) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 15906250925) (lf 882803943187972116) (lf 15906250925) (lf 15906250925)) (node (lf 1098999269653364932) (lf 8191147080333092323342) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 141304224653533)) (node (node (lf 88520954929289) (lf 8265096193911231774748) (lf 88520954929289) (lf 88520954929289)) (node (lf 417815) (lf 1062957276212330564) (lf 417815) (lf 417815)) (node (lf 69825364418591) (lf 8191147086930162090010) (lf 69825364418591) (lf 69825364418591)) (lf 3162383)) (node (node (lf 52229017165851) (lf 9298167914032467279916) (lf 52229017165851) (lf 52229017165851)) (node (lf 11658900736126092673052) (lf 8191020976244990836744) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 16711999717) (lf 122058944790596) (lf 16711999717) (lf 16711999717)) (lf 3457353))) (node (node (node (lf 6198790635083801870468) (lf 131955757334595) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10773348927599370633220) (lf 135798813491208) (lf 10773348927599370633220) (lf 10773348927599370633220)) (node (lf 1925325) (lf 8117360102938608271372) (lf 1925325) (lf 1925325)) (lf 16712114357)) (node (node (lf 29139004497941) (lf 1144050654458658936) (lf 29139004497941) (lf 29139004497941)) (node (lf 855780697969049742) (lf 84667764465690) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8255168603) (lf 8707854072781503954958) (lf 8255168603) (lf 8255168603)) (lf 1153061709118619838)) (node (node (lf 102815008792731) (lf 8265006123018195828766) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362543157) (lf 14764925020) (lf 4362543157) (lf 4362543157)) (node (lf 1843297) (lf 8707854079378573721626) (lf 1843297) (lf 1843297)) (lf 3162395)) (node (node (lf 105014166282395) (lf 1080969475765305396) (lf 105014166282395) (lf 105014166282395)) (node (lf 17114325167) (lf 7231916385199915925512) (lf 17114325167) (lf 17114325167)) (node (lf 1117024664285675688) (lf 129757136912476) (lf 1117024664285675688) (lf 1117024664285675688)) (lf 3539291))))))
set_option maxRecDepth 524288 in
private def p34656 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d427c6c4891cd53e2e0df86ec81130aa4043c087003202227c4c6d10a5d3e1e1c881189f0b08341bd4f838a1219d27c0c2ab06f53cae1a581088f770d843e687ba8f03214c3c04e7d8c263caa401ce7d10053dfe35187389efb1d343aac8530ea9385e19f8e169ef70b944f24805900a20e43ea4f79899a32d27bbcf77194606946334f77834206e46be4f7583fa3c2a7b9c6bb0e013dc6368861e9edf0b94465477f80521dfa7b6c9b3135a1c3c4da4f6b9c960c3a7b4c2fd06f53d9e02b8f5f807e01fa6aac3f31ebe08821d6c33f07f20eb2632cd55035a065c0d88c649aab35540dc81a518b5355663881a11aa93d963678dfe9ec716442974f61867e0eb27afc36908453c9e2a488530d863c9a7aec40b061d3d6e30a86749eb31a9439b47af8f921eba7abc4bb0ce93d56352837a9087210c32c4f538086070407781209ea311ac75f4f4f9e7e19d27a6c13107393d2e2968f499e361fc2783c2111e0d20ae41588530fe13d1e173830e8edf13142a5407790a61dba03ac077000201d27a2c373084539860988e609e8720543eec84d0fb93d06084877190921dc279fc613090d3cf630a86130ce93cee02b80c5017d3aae2838eaa9e731fe43c8c7c90f213cde20582369e6b107c1bd86a50e713cce2e0861c9e63039c0814f2f8282046a796c51303153cae13482c49ce312247384e9b837a3a6c05147c190a61f02794c99f075e2662793c82b0c3d3c961cc84229e47160c2974e9b88fa0622238c47108da3a6a790c16101013c7e24282c49e3b144c0c747c390721f0a3aec7c90eb91e3e41c878e9e37214c4014f19853201ca78bc0c71e06006405e4f158a0e15ea789c0c10186015c0704f118a0e16642bd4f0f80ae031405e4f0d836214ba785c0ef0dd93c2602b80cb01793c1e0778f058a260622781c491018e3c060e580a29dff00a404a4efd88b60a6477dc4b31df30c4c77bcecd0fed3bd62378ee29de71a6c34b857c9de31a6c34b85768eff024c3a9875510a2214c3bf874d02f200240394eef805201ca776c1951d7a039c74b478390721e0a775c58f1b1d3ba602080849dcf017423384528f5b203c3d68ee585320c32771ced901293b8636882db0372187c70d80969dbf187c76ec831100d107e20c841f06f53b6e1a1834100493b6670d861e9daf0a6413a4ed59bfa163c6d14ed3893a33da768c14104620214767c29106253b3640787ac9d9708242bc4ec98ff22024256846d0a593a4e01a8e929d8f006c762c49301510a16144837b08a6115414284a5004a12fc27b4ec39d820a8c1bd4ec1855605940424ebf808e122426c84469c83123c7204ebd811600c40d38092873b020c040839d02d93aee101820706f53ae62c784b29d6f00c404c8e1b0c3920c640788309d6b12340544eb3890612142bc4eb1827213da73dc69707f639ea380c6970e013abe35b86e48ebf1d7c428874a9d5b0da41b282229d57166c2a447ed8fda11e2754c7d10fe13a9e01a8095095a3a963ae87c90ff11d3e424874e9d471d84750c853105519ee34a867a90b3216c42c4e9f8a0207bc0bc442b86e610aa74ec25308513a6e07381789d333a4404a47d190a61f4274bc1791d2b387c3a94e93812610e4748c75d0f921f62747c80b10a21fba3dec85b0f792f960d18be489d70dcc0b444b58b8a19d2096c12d096a13aa746c66b0dcd395e0fa83611cae1e22745c1b718c93a2634b86b10df93a1e0cf8d5086a30cf41c7868506a13a1631486e89d071a043734355867a0d5210fc4010431086e10d8373043d3a0611a8e7f8eaa39f6429878c8dc719a43714823907e208a420c77702a51d1e3a388410cb139ee35e87008f631d1c3d883608f4321343d04e2982a60d8471487769cf319b41bd47a387160a740ab87a3107e1de273bc6b10ce91dee34483528e871d0c3bd4e75867e1a5c35e8674869f0cf41a74353867a0d4a3b9c8390ee539ce25d84e48ddb14340c4434d867a0d32374c6ed0cba1ba2494c929132a0ee44ce47cb8d3604d425d84f6885b1a0c375441387c2104c1b08e290f9505c632e866b09c505ae0b8836902d510a62168365085129365178a4d0e1a293a738c1c909b21512737c2011cdb03bc0c44e6b839639a602280a29ccf071c732c0430145398e0b7820b06f539861cc824502dd397e20e841706f5397641687d390921f4a72dc371084913b634984ec9cb3124402181cd014538560228e149caf21343da4e51808a123405244e79ca20dcc38144e189c2197c2734e558cba19ac26f4e53826a05ba728c69709ee19ac37e4e4f80660b2c04a8e4d861a392e3aa88530f4d392605e80bf0106020409e83fd073a0a223a0c0950eae1d043e9843a9c8f1d64722c8391009390e21785c1007610ea720c611090d38fe13486749c7b0b8431a4e3b82c2046271cc03b085e10ec13e8e378fae1e6e407879a9c6b0bb40574e338c220b8431b4e198066386404a4e318da2188204ac08b012919ee33d86a6815f02340574e2f85ee02fa716c021003a38ae15480829c53216c3d84e27828e08d2712c7531c4721443af4e2182be0dea70fc8510efd38763c088530ec1386e418880f0eb5386613c88178eae1e5e42487968223206440b410d821a044401242898d320a241bd4e1787f61af41d64e15891a1122709c13509ed384615382a106f5) (ReplayFast.packedGroup 6 0x42ee10a821706f542e62c290049c5f033471750b78012041285ac1c301de0632859c74d0eaa3b0a278c4f1098503c607890b189de130a857c0e302f142b68298674a157077c030c50102f1017e02f806106f53e161078f84a153129c72050a7a0ca121a852c4fd03ba3fa40bc4f9982ca3e623cfc7b10f3e0a723fec7bb0ff9428e012850d01de063437683f9212239048298269094a19d411084d309e6130a850d097046a1e3c3b248558386215284fc15d06f54276033837aa12f128484b509b83ba11c4056509981ce041284bc1e7015942563268634a12702b47128092a123123c37084db0a95423e0a38884a11b012c0385067a0ce024a845c14700e142261fb82fea10b124c8425087807a0344051508585c202a2841c49301aa0b8c05350819d223eda83fc7730eb141f62ed8454a0f70b2c04a507984d216e2826c67f209920660f78818a0ef122c2e68fae8113035c044507585e60afa839c4a103de02c2838c1190d16046a837c6b7075941b610484a91e1141ae2cf8548a0d30254833ce9108754196307860d0ce9418e08c811b0d160d3a830c68906a9417e073819b0d414176327905b8dbe18da82cc75d0fd9048e0918274a0af16ec21d50558916121a829c51707560632828c2df0c69413e7e7875f00dd40d62509034a09b0e543534123868a0476091801b0239412e16582991dfe3df477750498c220b7c15f504783fa030a822c48b0b92174421f8f830a96189c24350438a2a19d2820c48f0c6240fe3708f83090d40f60fe8fcca077066c7f350398c961b9a81bc1b5099a208281ac1ef015940ce30882df1ff140c6249803d01a240be17080a4a05b133408248d98872223408088d8a0571d5404c4ff580823fd2814c6db0ce9409e24786df0c6140962668438a0470e443458352a04303541718e50a0234044318501f8ea6026280ec7390e6e406e3588704a03302fc11e80c2a02f0fec35e8704896b172c25a501590461daa809c2e7061940463618530a01f12ec27b500d8c9a18da805c7d50ee604227e7c4a31f9d11e63c18478a01314043f6878502f1401e27e817ca00b13ec2964e2182ce388209fc4f5027d400e3ec90018eba024a7ffc3f71ec13ff624585d10c721a0c2264ffb8d061b9a7fcc48b0c9a173431a4ff78c7215042264ff588ce01740404ff381ce067c0bc4ff18d7e0eb27f7c37b1fdb04dc09d80249fd7388c0564fe98f061d940564fe781ce05e27f2c4e50a953f8e00f80809fc30b9c0574fdf806e09fc08485bb098a11327eec05d00493f6e3e584509fb30e4c1a74fd781aa3f427eac77510653f4e16e80a09cd312347344fd185ba39427e7c04b1c693f360dd8e6c9f970bd41bd4fc981ae0aa41974fc7894e018c17380c29f8b13f40bd4fc389aa19d27e0c1b5006202627dfc04708993ef630f84770a5d3eee0dd88549f73007415f4fb7899a10f27dac14b00dd17d62ea85f49f6720ec3214fb18082017423380829ebf387c27e8f5f02f13dd670f84fd02fa3d7e00987b29ddb13f4073817c9d8700a40494ec182c23d7a75bc489008e13642264e9f9c220cba749c4651d7d398e28088189c93012c056416385a63bfa0adc15b02c60dea433c04b015d219624182be90b7129c03180c290ab03bc08d4853812a0004057485183de1a84426c00901590a9630182ed0c890a7e14f82a506f5212625380630179211e02587531c4602ba422c4891f5d210e17b80c2907f00fc76148398262398a41ac0571c9120860458e92903f023c776481d81163ada40cc0311d2d1d0621787408f9b00fc760412d8d2604b2350c08f1d3d139e34b84e68baf1a442eb4439885e10e221ec42f087910ee217843a874f0cdc1d3468d8d1a1a8234ec68d0d391a7e346869e8deb1a3c37a4177811e05da0bec08f02f905ee047817a82f3023c0bc40b1811a02c2059c08d016502b604680ac8127022c04940978116025a04cc08b01311f260dd8f748efb1f343be4749909a1d2239ec84d0e791f1e3e487c68f3b1f243ce47858f921e123bac7c90ee91da63e487688f6f214c3db401790a6005a3cac8530f291fee40c87fa8fc320643f047df907e1f7a407c855108503b642a80ec90172154410405590b601522d7c80f0b5d1ffe40788668f8b203c3e247eb9072219239fc8490e7d1f8e42887e28f6721443d9473b90a21cea3f4c85110691f9e428880a8cb3211c32c47e5908a19622d7c81f0b5d1f8e40e85ae8a0b1ffc28244798fd211e23dcc7e708f11ede3f284788f6b1fac23c47b38fc611e21b0c7b906c11dae3db83608e931ed41b047458f660d82076c76b01d901563a280548e7b1d2402a40178e7a005a39fc73f002d1cee39d80169f5f01042244eb1897e3ac237ec6970df91c1634b87048dff1a5c37f47038d2e1c0a07cc34301f11a9e34a86a69c271a6c70944f78d3613da7d6c0cf1f57018c2538e2e9d2f022c0cd80e71d2e02627d4c023056a06327d3c5d90ce93e0e2858f829f4b11ec24085449077203c41d4fa38b8e173c33a4fa18de21912765c4a90a0e166c7654f9f85ce190a3a0c03505b217043a04f9d8d6e0b0a7ccc0591f313e6e06a849103960b740534f9181a23e427ccc05b06f53e5e06a8f0189223c027cac6c30b76188a735c48901aa39aa7c9ce5d0c393e4624881cb1f1f00f405147518f92)) (q (ReplayFast.packedGroup 6 0x141c2528576a42b116c025849d0ea61d5c711874f015e02b403991e9024e0fac140838b1c51484e0d08850a4230114226514d809612748a68070a41f44ec258520d8eaa482e16a8096a41337bc8ffd1ff1bc1481e1a58904a40b012c24e8e490ebe47a2901c1952311480603184a708a147fe22d8c22a3fb0e64213437386e60d940b751fb88b612b2275c39909d6109a8fcc31d085147de0058274a3eb14347e651f383de39228ebc1b301254456244844493eb1b8436e8e06939712440e580a6938f10043814931a22a13da497c3c9079e0ef44fa492d925e26e449683af126126e649783b3077226e24e1c0e70062475c0be49b7867a272c8f989c3078224b2497c92f136e0f144e351f393960eec1dc893a93970cfc19e89cb136e0f4c49751f185aa320a7bfc6dd1efd27468f889d113860ebc4e551f1a3e2271c1dd89b8a3e30ed41e389b682671a6c34c8456825f04cc0978024a3df11ac22351ed839213640238120a3d73aa425651e988b600bc03851e7806a02528f2c49d015d478e3f784b090a3387c71184a110a147863c187f4a3bf1d543f884ae91bf12c42ac88de9d2f07bc74b51dd869622a28edc34b04f947662e28f82a05741cc8e28761000640aa833c03520cd475e3c187590131088e7f68222a3ab1b7434385469027216440951d3860e0a0420951d1893a02c250dc3d30772286a8e7c49d095d463675484ae8d3b12bc01c918c8cef19dc34e51cd806a3a6421c51cb81ce3caa8e4c02d238f012c0394a2194420c3a525c1a1012d28863d387552241283e5258a210776283a8e2d0730d43387435051c38c06126c3d94feb80963fac3a9456783b613a42b351c185a6187a8dfc84d02f146f60d184fd02f146ee01e80d1010146e60da8619236f391c29651b58fe21f4481251b389f612643db454d8eae1d543e987f1087212b4262857f0a8f151c23e854ca1af064c86b51b188fe0b1209dc13b026202028d7c035229d46b67228532a1d300f487451ab8de215928d4c75d10793b6676c8098a34f144c1008578a34b01042338834a3473bb408483bb0a61468636885309fe713f47f9519f85c2467630882c2a337201429851998f8e20228cbc7851011465621c9193900a14b28c8cea50961463e3ad8767012a00040564619806206d404946078c3214ba302c02f085e13f404787f10fde1fcc3e887b71c461d3c21c86050c0e02b403880730996131c40781e903da0e2c1408744a31b3aa421c518b8346462601a8092a1b3051c0c980e7020a1db47118e1f21b143a624990e88c771c0c37e83650cba1a9a319c63308fe18ea40dc77d10350a2e0128edb05160dea0abc1270456055a35ac6b30d6a121a1cfc39f02dd461e12180b7044103368c380cd019e2fda8c3cd870196300a8c2c489090d460e24881cb0a891a7e33b869e9ec30fbc7b0518180c6129c05f517f8202054a8bec17f075945ee23787f3095d45e624e84af227602ba358c6b10e013c8e27d8f22a21b02340f78501221a02b28bbc0d5014d45d6019917385b202528b8c4af08de18728b7c49b095d45b62c084aa853b0a7442b516b835e44ac899516988021c128b3c58d0955459630086c30c6d458e2a2854d09f21b0c3d988290c3d3ace2418eb30aee100437f50eba1d639b28b0c4850c69457e0df915d8a1a15128adc043039a02a2845c02b2115456626e8fc2a293193402282e30b9a45228abc51322ab07047365153a2a23a9489951518052453e0d78092a29b44c4256514b8396420a8a4c0a9089a150431d51478a1a0632737c1bb1cdd17de34a85f68e7f1cfc3ab51458952082405e51438dbe167c2a484850c6145063f884ac8c1b183c30684d709a219d289fc8310c3944f67f587eea2771da43fc513981aa399a89bc7ef1c46392289ac1dd015944ce2c784ac8f3b1e7441951318ea21fe2897c01701db03b43a2512d8dbe150a895cea5012544a601491278c3a386c04a51259d4a0252891c4fd0f6d40260739008a24300c404a511f844e0c3a88ece230f4916d62da85b1004a115422984a51d61446e2cc8548a23312840f380b0a22f176c1bd5115894a114a889c01f010944462898220a21f1f4421c510d8ed21fb27d9c689069d1ed67d987b4a217002c03951098b76441e3618638a2070b348815105892640ba881c60321f6433271bce3704f143fe06490fea2030a4419550ff85ba0bdc05280bf08fe008415f50dd8a22437287ec5110a1e438287dc8310f6943e601d85c108793cbe017843900e21314797507788d641da87bcf0f07fa3cea87ac2ed016120d6253805d08a620d422850cf807a433a71ac4a31c691e8624881c501451a761c1869c853b1e8414e50f390624332877d0ef020943c62a485450d061acc33a50ef801201c2876c0e721551af635e83fb0dfd43ae1fc818ca04b00e481250e981a6439e17180a4a1cb12ec27150e383ce161485050e18b92174433a50dfa172425c3b48808a1bb185424350db85ba037a86cc04b2135435e015804b21161d343a587811c46426a7a6cf4d010143560ee8e48a1a70b7405450d1808a1234867c0d305ba0292866c5c1218d432e2478634a193085c7894e198b763862863c6030c3938be02b8e2e9f030a8c7c050c58a0e3902861c49f0f6543061c98352a17f1dd440450bd868a040a7b4c2fb1ed1) (ReplayFast.packedGroup 6 0x1fc43ad87c50f36127419b833505aa4b7c1eb8437046212b244acae520e2225484a53038a1a06fc2a45095a0e200d419b833516f62cd4581848f0a1a06fc8eb81b3059e1d6c74b87c520f713141ee86c30a95236601a833b066a462474b875b0eae1e6c3b887d30206050404382910722236419c8335086e09ea44ac0d706020894034803506be0cec1ae833516f62c0c0df91d703661d5c3b881030f460aa444a4f41848e3e2a3b7c76f15c93a5e01a833b066a3d048c4476f8ede2cbc8388b6d091e0b7c308803506720cd48eb82d50eb61e6c13e85bb21291dbe8388b6d091e00d419d8337066a3a5c24b8481094a2dc483d82ed0ec202c483981e715fe2c6c0df91d703660b3c3ad87570f8a1dc41ee876f02113a5e8388b6d006a431474b8b70a0f700d43aa907a9d2f390427c850d15fe0b2c74b5301a0e22dea97fc3f105fd4bf6325830f081a2bd297dd07b05964be63ad879b25bd4bde754916ea0e341c43ec875d0372462297ac4fb0ac54bce3018642a5e318f42b25071a0e24bbe96e8ae49d1f13ec2c0863d248a3a3c2b25071a0e22d9241fc03f03760584930808503fe07ec41f5071806a462c838803f086a0ccc5818a5700ba4bbc58f81bb02c24ba493084c503fe07ec21c84591f020212977c4a3235e4bb63aa92e78fe249c2838ca81085e023402581b90e7d13ce09a84f320e14b6616792d8a31b463421c518b8346462c74a92e6a5d72c7c7378b82a5d300fc0b08fbaa5cf0cec19b90068e7f0cec19c80350e7e4622972c1ff082a0972971c59b0a894b7601a833b066a186426692dca10300d48408618a5c3163425852df86720cd4019827ca5bb06d47a0cf410ead208621788209d6b011475a52db828e040a785c1c31e153b5e19c83351dad4b6619b8335035a102c1eb51b5a36a44ca96bc2cd21994b5627d91b89e4300fc79052d385da393a968ce911f814b3e9388ea5251938ae020846b1c553abe3428eae88e3064c23851e1a56a478487652cd894a121a965c03d05ba034c05052c98312120405e52c7818e0b844e552c5893e1ed2961cf7d00e945b624c916ca197184486552b589324ad2883c04b212d3f6627d852e9ea712440e6804301de14347a9811b0a961a147ec50ed832643b2797c1c101de3cba764c52f0c02441a3bac58f08b600bc266814703563b243a8877521dd4b060e08f06a133064c84c510185ce440295fc5bb088939be2898e6ea57b0b8472852bb819e45fa95cc611057d4ade0a38900a3df01048f75137893a44dc899515d892245727f8c1851fe138de71b843a82a740940a952b58b1212b2959c49d22654ac625080aca18713ec86151fd85960262850c1e72141091612291fc9f1316048e188011f1143060778186822f1a2c08b90c0a5430fa495052af871e1c9e342834e87371c9c1cd867aa55b0ffc38152ab8d521bd2954c49d1fd73fac761525f8946497a953d13b20e5205e40b827c9a1b06840d98d0ca49b13f49268e95012d1abe35786f4a54b079c6bb50b38052012c8598072a54716ec83352a18d5e156437a529f80a2014c3a4529d87e6109a94bc39506a504a60949296a53702641ee92998f861d6294bc12724f611b40565295a52a354c0d18da0a52b06540d78d74a0ff397c3984e9ba0fe02623dcc7b9199e077c67b47b983de07746d142878fa61ee2051c1fd037a3a6c051801f08f602f209dc3fd0102020c09d8f4d02ca0a1c1bd4e4b8626392c04b5293851a0bfa948c6fb041615ea408c76910214476058911d061d4a3e20686cf0e394a360d78096a51715fc2bd5289861a0e141875287859e3232942c2c91eb94a0e0e280a8a5030b3c0dc809680ff02042f9807ea4ff00cc83d527d85320b2c189527b81d2049c0bc527980c60092732c1c11cc949de1649236a4eb3f3c1769272a3e712848f95273a23a0c32938c58f0961389e0d58e26a4ab103492a526f8dae19d2936c393069948760a3921ca493018c3fb9249107611dc320525fa4be02ba935c05d010549a61d482bca4cf11fc16152659e9214ba432c2dd10c9498e02881e1015949860778fcd0a2a1bb4838d07109be046a92fc7671076191292ec05d08a5097e0a0857f04bd496e1a588dca4b3127402584af226201ca92bce4d012d495636783da9f1f12440e28f8ea4a700240bc525181e607ec0c4439187220d32927c1b11e6d49360d18178a497464430c5249894e1fdc3f7883b0fce15942b081db09d2030c22b82e70baa191a120c25504822122923c0c3049602fa922c58124871264258516188fa4582920c041089548fe36886031db1459e24d90251d52459a1f3c33707ce1eea91ec2830b5716ac2eb523b83ca392291cc49b096143fe42f86f490cb032417b90ff014a006400e8865017d43fe17b847b08fe3ee487f523788160c4a91ac4fd033205e2919c1b10b0a3e2627d8f88a46320ac30e522f805e116c21c522d806a10e2915c46b1f5d189624784850c4a152a914c6c30c35489e1698094a44b0b6430e476f8d861dba911c4bb244304f427b50018a5e400440444c38a2613bc07b84c2a43f1a0c271521d853201d28dbc0c722ff0824424512d8a0e16648964359a36e025a0acc38122fd05460ac835902a141f6033907ca13b019484e521b8cfe0e541a75219891a111a8aec1c522b9485e42887528aef))) (q (q (ReplayFast.packedGroup 6 0x2543ad87c50f363b5c535842f01160ce419d87530e7601241ad819103424b640d98af715aa1434077803f1f520092544c6110c6129ae96c8a6a86b72c8c5448b6516f60d6c76092f886b701545bd92dd058e00d404a87550fe21d6c3cd835b0d861b3c5778ed70c22298454a876f207a16ec23e864b0c612bbe0fe92dd20da3c24240903d248a2bba544cb2300aa0b1c01a8a8896472cd416f8055853a01545644b1b81324a641eb4b159d360422588c7e70ac12bfe28b904294a7015c1abc0cb1e41015602a85bb14a61dbc59a405594a6015459a848f006a0d5c16780950eb61f149488aeb859e0cdc19a86c30dbe0f741ec81a1081a2c42570c2c31ffe0afa1abca5300aa2b8459a848f06ae0cdc19a8035037e14340fe87c90312008c16780950eb63b343e28aeb036641ec74b4aeb859e184415f82e725f92b865298b35006a0b3c544c0950eb61f1496c8b1e89671624921405594a601542598b2f16da0d6c8c592dd0d862bfc5709261207912ce02a835714a612cc544918b15d60d6c367864b16212bae96e8aeb06b61b3c3258af495d740f423e84850c721b0c1ad4a89806a0b3c04a875b0f8a0cdc19a8a8915d606cc1eb840d0c962e72259c035167a4a6c96f81b91cde2c8c04941f98eaa2c2202aca5303f201545978b1b235e4a6496c405594a607e48c5829d00aa2c54984875b0f8a12cc96c8af689674c243aa87f1248a1d64722878f14a62c5436192ef0c2218e423e8b25032212cc2c792ea896712c4259846d0a5a10dc3b74b2581de3c1c0c48b2503b6163c9275309806a02541ea8092962b2c54980d1af0eaa1fc497dc49b24e14be68c592dd15a14b7e56c92dd16793b06544918b059649fc3ad87550f361fc476b924514ce41b45864a8986760ce419a8035085e022c165927f0eb61d4c3cd873b1dae09d40248a890522032c760529b95f2462c59e52918c2218e2930c47d090a18e2591c755167e2c263f892448e7f162424c919086af294c14e91610c661b0c865835703f201541ad8b2e86af0d5c8c592dd0e7e0d6e19b8335006a0d6a39fcaf9207a2b6202ac337066a00d40fc8055162a0d6e16781b925350d5e19b8335006a2cf416780950eb61f141ee81b303422bac81e8b0883f300d459e8b23059e4b6494c809480ab46bc0d7858f00aa1d6422d91531c8a11b42974055a5ba462c1af835706ba0d6c217808b235e06bc2c787590e7e1e3c722852f09f61cf402a87890eee07e40aa823494a70a745298ac8a433464404940c189520824060517d8952030a84ac0ef031d296623d84830c71295634d813d06f517de34c85f694a7184417b82bf00420b0419983350c9a294c05d80bf06560cb41f9847b0c6e1adc9578f6122fa07f410689491c2206b452a4a538c220bdc15f80210c9a033c1608a5914a60ca497c83350c6a18cc23d848f0d6e4abc061917d129206b40dc8b2294b3425458d4a53a5f2126c17b864d019e184415f80210582486419986350c6611ec24786b701860fe41d6820d1c22294c52a8a5908b6454a84ac1ad212949363f487ee9f43127c7d0523f8de223f290cc29d159238be2538e2ea42310ec8ebcea922d9425601a80930eb61f1419b833505aa42541ee8e8f8b761b0c31944f388de3a3a09cc13909e538de01d8e36a3a706ec930518785b648fa8adc38523a516d633285b4a21b1284886509b8326426a852c19921493dd60478f749ebf023c7af4853893a214a4dcc1a3249924be49789b89033140440c49c38336270a8a1c48f22853b860458ee09daf00b476b51498b3a4a4286cc03923ad40de01590d894970b6c5254fb7892645223f1c3fd230d04fe032813e8b5f10bc81b4433886616ba357c4330fc51a7e01c8fb6848b0fcc12240a3818e028a1f4c3e90d5d0e0e1c1869e873f04d41cf4eed833e3bb27c9cf930875428e248915aa0f3011490c5071891a4842758c61320f129be34d8eb091b3120c31b483f9d52473a3b7c03525f5125e98384ae853b20fc98088d90c2e41c401a842f01220234055833b06721dbc85182c7012a1d6c3a987551d9a1e6c3e28e230e761fc40258a6f14ce0a742868a6b1c8206fc24b82ed01b629e405884b103b60c3c2bf840304b9428e3b78611107e123c9808035085e023419d833905aa02543ad87531d9a1e6c39d804b14de4b7c2dd863505da192c187840d15291dbe034883f11b2185c8388035085e0234055833b06720cd485182c7012a1d6c3a9879b0f8a1cec024876f053b0d5c32b835d0caa0cdc19c8335035a4b641ee83d7081e09d414e86d2a147184441f848f11b200d4217808d01560cec19c833526120b5404a875b0ea61e6c39d80490edf11a43b7803f21460584042829104e9428e1998a5515ee070c07790a2a6130cdc19a81ad23121d6c3cd87c505aa4b7c88483dc907f4c0446c9071006a10bc046833b067229645848b3d059e02543ad87530eaa1f1439d87f125b201240258b23151220fc22c91cf16d920fe21a8333107e1dba983cea908754c1616a8094a6030b7c980848f0c9a184431a92f98b76425601a82d525f2025246cc1a123121d4c4288b8320e22dec44ac4a521891dbe57281b301562b943b7889500d200d4048835f06760d7419c833523123a5c3ad87570f361dc4081909511b2037416a83010f4609d284ad1890eaa) (ReplayFast.packedGroup 6 0x76c17390f701420b1c77250f78322071c0bc80e71a913c3e27e84cd033e14b24c8c13b1d7626447878c0326362642787d06d007a3e44051931b15a3371c6e4842f22da1fbc9908d5c9323308c83693451c0612642c091411f221f444c880c7171a2e446a18e6715a211ec87b8f0f04063e029a2cf911bfd4d0e16886d10c453aee09d8ebb08b2116c5d88ab1155a015c0659341894e114c42485db040e4c9e10193259f0238840434ebba64a31f2143c2871c853aa636881a50a5d38de0df8546851b07f47c5428b894e460442482071d760a2c1468a6f08ad1c9e1f88424896f1c9c08e413b827612dc7548e369c7300bc0a3834b03524c9c71c4f31832e051c1a58f309c6f38dc6df533f83b63c2a993c011020538de60a8e371bdd442e0a38d349c6f00bc72185c1059a0a643ec8e370ea2442a75cc3f50e053aa625b813b264e126c7548eb8a67b4b046ae533b8b1e371a8d6d1ad0fa93ae66e5917b1d714cc62668da0a43b1b446d04eb99b4a4cc490e917b26723ae46ff53398fee3b3499bc29924ed48768bd921c9ca729bc090811b0726394a90ed33122de00bc3f887f30f2a1f443a7922f098a487414c807500e605040058d43214607341638122a43b1fcc3a7921ca49f4c449275335858e0c3a990c08f26414cce2c08bfaa237141c88d5331a2f6308a997c2d1265b1b44995c6030c3d4ca616886d11f7b06c47de40fd81fa1cea993cc7d02764c968bd8c9e8caf023c32b53238b1232a225bcb6d096e36fc09d931b096e37ba990c4fd23854c6e301931aa63f1f5c98ec8310c4540260479008a3d747ac7214f8989f63e22983c03b0b824c1a079c0f300494c6e01d85c1059a3e4a754cea9095d4c66208859304714c5e2c78dcea62b0b9c942530d9a8626468128dfe861312bc77b830c860b0c2418289909ebb0b447ae4183826e060a985c1df261912de02b84b7018a00f476d8469106912de64f8c7d094e015c23484530bb6114498587cd007e3b6c25b84f521913aa67548e42a2f7390c01d85c1059a1f4c8bd8f92a61704ec62880390b820b34983c6031f2512de2349307261612da989c5891da9445e23487cd222e114a988c30f261f076c7e3530d832e3cda09dc13b16db129c5b6502d833200bc0a380e720594c261688f708d5f10dc298413b827637bc09d86af0fae20c496b8dbe9fcf064c7f352ef89fa4bba09dc13b08b61abc3eb8831086a482496b8c0282774c2422c84a70276327c2538459261204ec35787d710624b5c63e530b8fa61fcc9858c6b09663202985c7d710624b5a357c6af16ce4c2622d8a83260f015c76d803d15594bf641487e90c81200e11d88030a651f1e3e38832a5f3004408452ef833214b2941c49125054bae0478501220710bc88152df8822162c11b52dd811e13f493892d9a3861fba968d2711ebe1fba945c6030fe220dc91c86450dde4a2a828c1c50a1a152a357c6af20a236fc6cc84352412305414c82cd25ae4a6e41987af246d4a664188620a4c3077c2808562a487023c280847921d9003e3cb800f04f13b7e91986d11dbd42e60d590b8a46303bc0e0811aa173133485c5193838a462e286818aa0a31abc82850c986f63da4864505188b2129c8284655811e195284ac51321291abe22d86af1762300c22d8459086a4824253806308a61764228918b09de2fdc24d90f925ae131441887f724e212c460f857f0b2612442838c2521ba44942a1518b97ee308483dc4b320f61fc285ac5c1059a1872789d0f1090d1abe2538459027631f425bc4a70276327c253813b00c6114c2ed85d508a210bc85a854f09ea31bc5558aaf0936180c87c85c125ae20a441887e90fee190c32084b105ce0bac2c98f130422085c631837b011e1f343d98c51096e1ab426786f510ba203c13286aea16b129c09d90b51939449636e8674a16b129c09d92d710621fdc2598c6ea0f73a8496b50518276324279dc1db10b5060e1fc8183043904ee02b80c5007a3c3c09d8f3aa08748c42594fff835a08da7b3c50d21693b5e2c88ec1881e08da74dc1d9212a075274bc035034634746d8ce470131347627e81a30a5d2e7623e84850c6d2db634c869b00c6115a59ec1fd03152cd624786330c4a18e2597c1b903663472592c4cd23264092591c4bb09bd2c360d081b317a12bde04c8e9108712bd627e84fb17e12bbe2c0858d185d2bae20d82a706612b565be84cd15cd2b460b08f6695934b448124a95806a29ae89284ae94cf184482848d98b0216346d848578366346a3b7c48f0c6212142a1473d88f62362369d3072569195e24c86558a021eca1ecc14721160024081435f89fa13ec6b8435d8a02077c0bd435b8c220bdc160433586860cfc0c6429d8b12164c7054055853a2b245918b6500aa0b1c01a80950eb61f141ad835d0dbe1b0c19b833525b22bac1ee83d90366103459587c915e90d7602a82c7006a0254217808b06720cec3a9873b0eb61f143cd835b0a360a741af865706ba195419b83350c2e1dbc1ee83d7081a1b4c42b8ed70e791dbe3b78035085e022c19c833b00aa0b1c04a87530e7601241ad848f03223aac0d981a114d62c3456884990a9a11641ab845b14cd29ae3e48ae48edf01541638035012a1d6c3e2835b091e0cdc19a86110ede16ec3188a6b25b20f5c206864b165529ae02a82c7006a)) (q (ReplayFast.packedGroup 6 0x193415484690bfe00fc02e808502ba17e42ed87cd0bee3b6c1bd82df05ea12dc3194e2981ae0aa401f926a896f0e6c194432ba4764d3c16a8091065603649b18c15006a3bfc3ab874f0ea6388c16f864d09464402195d23b269e0b549cd832b1829106e1c5804b10ce02b41408e28865700d47be8141239a3bfc3ab874f0fa610ec8e385bb05223bfc3a98e230c9a12dc32684a310ce106c17382df06520964195441b898a219c17382df0c9a106c194825306554e6e9a782d526c512de16f86328837193425b82a708360ca49cd825aa76f2bbc613858718554ed616f8636a5c7141c0e492e29b6300d40dc8db127654d3e16a934ea7671b3c791534fa69e33b29d3c1df19854e8601a82d5012a1d5c3e9843b0b764e9c91dc2d527421d049b18dee81db435491d80ec9c53049c1f58e28a7631b3c29952a383224a8a9d7c1dd24694eb62348450a0af415c53353aba2c2145425a4331882a0cc29d4c6d50ce94e667119398a74f19349d2c48f14cd44068e3910110cd4e8e33384de97cb2f945fc53a18e8233e28d5c4a30a0207bc8d54f99807e020c7cc8086a73f19449ab8df6a73b1b5c39a411f8686047a2fec6990d2a17f29cdc1db27330b9c0585397a5663a948d75395835e069c5ee467b8cf61a9c33e854a850f0cf41435057a0ae1fc29c9c2f710b54e4635290baa0af1f4482b538f8d9a103c1ef538da21636629c5c33f06820b129c4c1b9034235ba9c3c6cd26554e1641d93838fee45ba9c0cded08b63082060c2f701813f062c384aa9d233f04748869ea6ff2f6c7378beca6fb12843d9537b8d964caa9bcc7d50ee6042a98ed31d0eb54dde418932a8bf7174c2fd513f8eb6180c89f537580ba11529b9d32110513ac62ec8eb0a6e3180c30d536f89f614aa9b6c1db02ed4b6696c916e9a9706cc0dc8d4aa6d711dc29553698d9a23ea564cbd91592305a9b2c60326c94d9e0b08088a63f170498f8e42a6cb1b340d98ed8a6c700d49af4f7d9dfe3df484650698b7641a29b0c6950d2e1cda9afc49d14d54d761e388c4a6b737ac2668d34a1e700d404a90f30eb5192639b85fd0dde19229acc4c5231949ae234926aa6af06e48c3510f898a443a9aac5ff0bfa16c42e953538b821882324c5d50c914d460318450a5bf06540ef92de9ec71b2c7b15315806a150c2a484c503222bda7adc68f0d22190273ec6fb0e6d09961628e7d1eb504ee132813b1b954b0e0cd8092827704ec893c0350b820b643019126a32f065489541238016048a866c5e30e65407e0cd90f7203d432614c92c324fd3f6624f926087d3065411a426584ca04ec01a83e91bdd0d5e2c28fd884cb04ec01a843504ca4d441f484592412018c253906d1e120d5c1658e0303b607f46a18e631af13d1e165934e90bb0a64281c2e71c9d099609d803507d20992219c03507d3489c3ad883105a64332132c13b05964d4422c849b094e10d4904805708a6176c2ea845117222e346d2813b006a024404a875b0ea61d5c3aa8ecd1c3e1dc43e987f1096612c4701859309ea43243e68d43034e0fa4132843d232e10ca132cd431c063b345c78b8b086e133c2648265086735e4108931510b50fa60ed822d1e8e216a132c0e710763f9c0bb84770a0619041f4885d101e0994219535182760b2c09d934f806a4d3604a934b8eaa1fc48b74f0783863c1a9a3c1bf2315468626684fb23414c6e0e4854681fb06fc2868b3c80e303f4038530d9f0a216a08fc33d023d13fe30584ff0f654bce286818ea5d7180c04580950eb61d4c3aa883b23861fc432085510961204e2e092248deb1bd440985969c9b393491352c589364bca8cbc0e7020a04241188273062545162d78d2aa2831754321456983b615a275dc615057d0a1e1c7837a82b716ec2ff413b886a10bc09d815b050e11648cb80c701463aec9048063094e46dc22991810c0617541738ded228235b275dc15b1b7e056c09d9197014635b46f7906d1d7545060478501258942be2538f08850f0a1c0ad813b232e35b4051d14101450a1e0ad813b232e031c8578019228a4bac1438ebb811e3aec2808deca15f04ec8cb80c710924bac09d91971e06023c0ad8209050e42bc27e8ebb9d7637b2975c15b1bdd465e0ad8c90a1ef127c32a50afa6363702143c42f1b86127c1434ebb893e440a41ac1c702311ed625482090185056e09d8ebb018e056c22c845b0f6a300c59b803d10691ed622d8435236e1ed401e914124122fb424d92eb18411ed622d91b708b2031c21a842f014642bc5688bed0936308403184a72302114c04785010c060b9c2ea87b4a15f11649048b8d10693b7678791971fe52b4602b8edb1069264676e862282b704ec75d80c7132200bc0ad90af15a200648a09145268e12642178d5d050f023c2808603050d2b460ad90af01463c0c8db8ad0a15f45ec0adcdcb02b6010c8b787f10fee1f44766930d018e272c163828b8532404c8c0415b818e028c9a5854f21ee160427d916d0fe2018c5b68849171a35e478d87810fa2076c103820305163c3c91783671a8613140e3815b02360694857534ba36e380a9a4c4c5245d4d1e2178d5f1c86170430187cf1f264c8416389cb1b9d4d160e380a0a59313a40ed92f4a283006400d80c703fa06f496450f7893212bc3fb8ecd0fe21e0478180a3018e35fc28088492302) (q (ReplayFast.packedGroup 6 0x1176014845d247222363f8875522e5117603184a708ca114c2ec85db26a213bc27a8507230a38bc0b58b6d0afe2b2457386511cbe11747bf8f110d7219d2191c10501c6314419192390fe21d541ecc02922e50c8e2c48d40820b038c9ff81051119089e2c78c9a820b0c8c717816b00c6051c2538b6d08ca4d4422984f50bb604141ec8193044e084463141058b262ab4650865108ba397c082488d81c64ffc191888c844f212442d8319062e24341138918911b22340d483d9a4721fcc3a787f100ee3a84015814700c6129c42185d508a6116403a826f07b122362c48c9c908748e43fb87f90f2220ec11a930f25891ace2c7858919450c8e015814700c6129c24d8ebd034e1d6c3ab87590eaa20ec3b8878f0fe212bc91c93c5096611649a884530baa4b14173885b2302076c09e823308061acc717816b0422100c5b685db108619442f18323172635ec85d80e7217a0e82421c211039e2422359c57f1daa018c253845326a2122470284f70ca21344a0385df08891926a068dec88e304f49c940e39c5e305469a80e31921117672f8651042e384432440e39d7a1d643c781a7028e4ffc253806308ba127ca00846d00c6129c23284530bb2176c9a88b6d1d7a1d64722878f0eae1dc43a787531c3e069c2bf8ded09de038c3838f631bd61224283848708e2030c2bd82f90d721bfa238c1db042211c46b640e39c5e05ac0a380e31be219440ec8908820b2464116890c81c715fc28386b30056051c0858105068a038c00480e700de502c1488a551085117603184a727fe119422985d5034e3af43ab87710e9e1d6c41d802b028e180c717845d21de13140b5888d0c86246c17385dd063e3ee2359c57f098a122488a91850a86173c3598b670ce9117603184a727fe119422985db0baa4d445b68ebd0eb21e3c3ad883b0eba069c0458147086a180c320864305ce216c0ed813d046a08cc38990ed281e1172876c14721da503e3288df090e337dc2c28dfa8c930dec35285ff0742173c1aa445d828e15fc22e8e2f02d637ac5b38df10c9235b40e884fd10e21fb2324ce5f04224ff406183150d4a0b9c324445d8a9e146c22e4a5583b6084410b82331602295420186a50741502e6b98211031e3d0e35e857a88bb11747a18594a1db37b475e87590f1e1d4c70f81a721da502aa06c5851bd5502e03184a72802129c232806308a6176c2bf8b671be235b4a04820d1085502603184a716da397c9fe86a5280f407439b82f90802216aa02c2db14d54ffe9ff8e2f280e30347178bdb27c2018c2538b6d0936180c3a08ebd08b21d6c3aa935108a620ec3f885d50bb612cc25893c5258a19042bf82e70dde216c09e8e2f15064e046128e5f2809501e9ff94031a5e501c643426f84e609bc8635407828e018c2538b6d0936180c75e81a70eb61d643aa883b0f1e1fc425784b309624f1422c857f08a617542ed92c50c820b9c377885b03b608cc2018b531bc6377ca02c65127234e4439b540388b64ef29ffcc9127fe3752a00c23503b6210a9ffcd350c063af43ad883110254ff67c2837b05f2030a48bc6f1122d4fee99087eea7f345bc9fbc7f10eaa45d29fac033012914163dd8504a3b3172c8ec53f38902152a9f8c4c520f14fbe10880c2a7734ee43ab53e98c9e4fa29f6c58f24954fae3618532a72b4e545ee92ed012d48a62dd9228a7d31b7c31953e7a066327a9f2c02d26993ee6222844b08fe3ee218ac0c3062a02f22b2c1df21da14042b247c783520d2c16b86cd0f8d4f8e3089054a7c338bc5d853df895243129eed271183d4f6e1d1818ea7b3173422253d79c5e3052873c49321cd4e3e1089094a6e31b2c9b847c7a71e1f1c311447988f23fca9eac6d10a6538e672187d50ee6170416b8e38a7a71a141aa53d19052431a9e7c1c11cd11e763ce861ca79b010476d53cb83fa02f4240818e86b70b7c1ad53c98342482a906d20d0fe1465e8cb84b2a03f00cc80f53c78c9e299a9e2c59309614176241847b20b94f0e01b81a90696040a9e0c4b31bbd4efe01980371899205e0d9834b102e0262579c82b218d2bc65798af106f54ef697b8e42a7770bdc82445658f0220342b253b98fa610f29d0c58f0b0231ca9cdd26d010d316e62d81a9188d4e5e0989062a6c7099c1324e8d8cbe3a32687c1a10372343a689c195034e344a459c0350eaa1f44049843b08720644459534f832a06bc6b75331a662346a802c4cd200919962b784f68bf71a5434c865b0cca17ea14ec58f053939e62c88df28cc7198c73c52a3a3220252934c1ad03662f4a668c1b9035a33425f2cbe5035e06545f7523b834206e46bf4d57834206b46ab52358096422a8e6c4cd1bfd44060d98d429f3b0bd4934484d83ba213491a4aeb835a06e46d548b38b76131459a432b86564d3c45993a105aa2bac2d793631bd52bae69a8d1b272e34fa564cd1b0b263512459cac924760cac16a8035012a1d5c3e9843b01ae0aa432682df15d622cc1a682731189139607b84e495930b5491d864d065600d404a87570fa610ec2dd939b1f3a4e945644f9da69e4e6c01a82d5012a1d5c3e9843b239a0cac2178f9d1a6901ae13a800900d6040a3b7c6df0b3e1dba7cec0950eae1d3c3a9808b1f3941a62478633173a4a8c2a44f9d8096471c1368070896f3e74570432b865648ec16a803520d2) (ReplayFast.packedGroup 6 0x22a23a5c09f0e9622a6582876d867e0d0c979474b80ba0dac1b7833f04323d9c9e68b53171a0b6c000800b15ce170440b411f9c4612743a580ad212e076c3b6805d279a027c8778035023d1db619f8343161e3c745d0474b971a000402493cd013e127408f8b5911364fb456f411f8b82226c08f83350322024c3ab87d315aa10f208fcb0b21022b4a04fcaad222222a45569225023e1d2c24e834106861db40e08a690092012c5318a91004a011404f89bf14e529a67118341067e0d0c05680af03b60b9c4adcf1f031d1db64548b04823f0cd45858a690eda2bf43ba845b023d1db65858b0f0cda198419f833d1cd23ad418e86eb0da206c44aa894b075e256a3a5d225155a22a43a5876d0f161fbc400922915e20cd45824af183222bc45858a8b0382012c576908b028e00ac22c845b16b241e4262834b02152bc658292b308b2198433981c115e2138c83c4af18b1e12745788e2715be47ec5314e278b1e4b448778e2714e54b462c784cd06292bc61b6836b06c60dbc5788b5f0eea2a42914d1111559476e01b91daa44b2ab4454889d160945ce24890cea22300f452a497d8fde49c2454c36b06de05cc10c88a9155922ae1b1836f067a0d0c02181cd1cb20464069816e915307744548341067e0cf416e82bd062e0c644bd8981078625f2454c33f067a22ac45483b705ba229a87bc7ef24712aee8558b36866b0dac1b7833f0686061c8888334823f163c0178abb15a64acc8a680430fe205043e89349023d43be19f834303b607740f38afd1e3a2d72876c33f06862c2c78e8b96937f185c3388661067a0d2c16b85c10ba626fa85ec6d124b542ae1a0833f05be46727eec45b065537ee6fd8b209fb3122c23293d89f7313645be4f6396a6116c5414f558d8614ba6fdcdfb166e038c76ccb8d06824eea6fdc865166d2b26064884894ab0d041a18fdc913b07141c9489b86820d0c01f8fdc911b015c9e6484392b60eec4a746b380ba4f322dbc33f067a226c44c83af113911c60b781188727143419a432382360e4c09042f985b244fc8ba4227a7ee48e2082c2db27c9038e17c80e308e2119475f810506463c440318227094e114c2ea849b0c0648e43fb883b258a0b9c42d81db18c6326c22ec19925a10c8e07182f908e204142328ebf1c5e1acc22e83231769117603184a708ca114c2ea93511d7e011c71792390fee20ec96282e710b604f42d184f709aa112c72985dd0bc2064451b89a900da210a082c063094e119422985db26a23afc0238edb16da38bc22e8f1109ea29549fb849b020a48e49e2857f1c024a543288e5f1d86204c3ad86c305b64dda22ec45d00c6129c23284530baa4d4475f80471c5e4c4c91c87f10fee1d5441d8ec3258a06441738e5310b61354910447185f211c49f082f908e216da003c007001a470a2dbd403190d11c671785b708e2223452aca550fe21d5448cc1ad1231295624d93dc911b11c49fb8063094e2db424d8e2f278a45bc6128459150619449a8888d08a511c624d810508e2377423893f700c6129c5b6849b095e4f1422c8de326a2114c5a9891b8ca2223627a84ef0bb2176c48d45b78b6e11769fb8e2f08b916de2388029111a4f02238c45b0e810be69eb82f919210c560d893d485f3038c2db8471005237ec03180471db6129c5b6860308ca4d4422984f50bb63c449a780930eb620c452a85a90ade15b43288e5f10b60c5417c837b0d4a17fc914873094ab00a4788934f01261d6c41880470c0629549cf82db1be2018c253846508a6176c9a884f51db62db430b8e5f10261b0c31085bb08961124216847d0dee4e442bd447181c600a42db8dfb0c92168c253846526a213a4238934f01261d4c3f38ded1fb235b2238c1ad01261d6c3ac88311c8a29549cf8ac900c6011c253846508a6176c9a88edb08e250226fdc6031d6e16ec91288330eba06b404945b781c6180c71785b71db2375403184a716da1d0422c8deb16ce4d442299151035e13d42ed875b0eb220c47228f111ada13f47b18df10ca2397c6fd88130ade15b442d873105f23d526fdc6c30a6210dc6fd4f1184224e4a76cced91bb2375c8a887591c8a48ca76cc08b0c0610bc3a093811bd6454486187529bf70b6c31048138e721cd435286fb06f516de2db8f071ada06546ea802901261d6c41886031025246e72f85991efe19d437b939c8b6f00a471785b71ada065404987530c0637ec6ec891b1ac537ee30187412702246c6b645b78c0606b4785820d0052129c30b8dd50e8211649a88dfb09ee194426985a70b6d37ee785820d1ece0cfc1078b6d1c22070c03184a71c5e4d4422984f70bb6197c26993fd26aa0e7c1ca811c9237387c48d90f6959337dc9198dfa94ab0b6c9c3491b885e004c8558d628b6f070c2a386c305b23b62082d2ed22a1038e07193ff1c5e041448d8bb1093638bc2db8a5505b24e5252ac49b27da307a2dbc4a71c5e1224283918517b6141c03184a716da38bc75e875b0eaa20ec3f8923922de15fc22c8a8326a2114c27785d50b6e43c496282e710b608440e7491b820a038c7178bb11c5e11743f8875524d2246616d809688bb12cc6104323976613ec91c8063094e114c2ea935109d2126c3fb87ef10761f9c962930f0ac5041607193ff020a0c8c628845d123248e43f88755035a3b0a48cc58f1a7d))))) (q (q (q (ReplayFast.packedGroup 6 0xc481d8e9525854ca60638f8c9d03069c7408ebca0d71b7c835530f8b0213ec2968e450fea4912979c1bd210d02de26280b6a5db16ec83851a1836e4682038c02b00e14b8e1708b9ca5ab04ec06d52d18b7618ca733c60f090601748f78e670976114295bce9b1e594ac628992cca4f3010c84252298086071c84252258f02388c426460d8c1a46128fec4a5236b017422985e10105467601a842f011613f48ce519f89b24b8a8cec7b30ea62e828cac2110af5463e2c792710fe23c6c75093289c37386c946517d83463b0a896c029013143be247912ca1cb015c8be494f9c5e0caa497c67d21c924b632d93a2876324b4497894f12820ec44a1494f87860edc4a750eda1da38042c08df0a1db160c2c38dea9e3f38146f6858d1bf93c763f8875524fd399e870922a9c771b2c77144e59f163c2c2724e27817e0ff405e4dfb838e421a62dc1c701bd2e860d1809296bf06848fe4b5980964ac258cc07916952bf6019935e91cf18b416c803326be2b2a46fc063094e114a46bc78102f11d2e0218e59038e137a317c48d1ccd18b63178b8d0c5a2c645ac84590e96239c5528f6306020db41b582ff24fe1d543f887531c3e01e4336836b067a015c83680cb11ae3c845ae849b0e0a2bf456f850120760d2c46f4b198c5a2e343178b190e962a9258ccb8d023e2c6226fc6610ce60cf41a184df02412d668558b2c964312744334b1980664d32587c03f1c7518b65c690ab0c592c2e22d8a5a91d7144c19f834311d520d619e8343008620d2316c62d171a18bc01d874b1ec6027c47382c705ce4d3452d8aa105320c34578cecd27052b5624980c71ccd2a4622d8a73a2de44ec7e74a6d805e00e45314a698532393a316cb8d14aa009c534862c872706fc1c94a698e962ab408f807920da4d3422c809a937f10dc084490b9c5e04ea317cb8d0c5e238624588e092030d041a1927891c3173423284488c5f0114556862f11c22b2a475c201031d01ae005806a91c30b544708b8d004e127404a87531c46219c17388e78c224e2a470c62f00822a441b6836b2156184417f938a8c5f18bc5c648d7867e0d0c9e5462f88ca129c339836f240213dc02386610ce63f6486284e2845f0a6480987b4816f160496a409b8ce60dbc27b920080f318bc117809b00f20c0405b80e1230102de03c8301016e08bc45cc13b117118be03c8301016e08bc09d862f117322345a9462f80f218bc1738e4f116f0a64541422f959608bc1768078916b1fc43f787551c46214a117cb210c5e01e418088d1058e2b2c24e822f10a602c43ad87551d9a1fc4187889b845a12c2117c7610ece388c3aa8ecd0fde025c187822f096118be04d8aac8b6f3ce411b454d806a419c04a81910a9914e624585cd0c610606766830e816f01e4590840b013e0d04308833f058a0c041b583630846026c316818101c202dc44d85390b6e18bc0e7876d03b118be19f833d1086250a2dbc33f068606440d68197030e2a7229cc09b00f20c041b583630846184404f8b21081618b40c080e111360d0419f82c5016e129c1a186290c5e121c29c818712b206b40cb8c5a8a7314e40ec4181894e0cfc19e88b911ae2384424862f0772121c2db853903020752316c3410c220cfc162836b06da0bfa08fc2c7013d02d62c78039236a13342369194813f0d0419f919c8137444404d807906022404468409b80f202d404d809f06020dac1b1842306da0ab41638299067e0cf445a88b7075e047a238c45b22f5027e180836b06c6108c1b682ad0ce2198419e8a6d0592102c464809f1172239c31685d28137242c1708079016a0c0406f890b013a026c1b1836f067a0d0c09d847111d524361e28992921701e418080df12031d2c48548eb86de0d8c0b4836d06020ab458c8a7315be0a64475814716b2240444e819315f9242e1b1836d00f20c0415680b506820dbc1a1813b16322d7c53982cd0532018c012804302d22b7c0a3890e91d706ac95b48d186da0dac1a0833f05fe0af245cc33f067a22a646b88e1077623aa05ac07916420c041b58363084622a48888079060202d4159807908160b1c1b1836d06020ab408f88b901be2344176829914bd22e6031807a816b01ec1a0833f1ca20af405a80de91531d2c03c8b2106020dac1b1842306820cfc16182c700f60c041b6836308164444156811f08160d0419f82c505ce012414c8a911eba1e9c3d28ea11c4622a48f28a5e91530cfc1a082c3058e0b1419e80b5013e431a3a5c341067e467a08fc33f067a2624494809d1171027e45c827311ad01f61e383b513f501e659b8dfb16422aec03c407b808a3b6a03ccacb093a027c08f81dd032a01e41638341067e00cc049875327320af203cc09f0e9601e419586b316a501e604f811f032a025c3a5849d03ba1d4c71180ad0002012400587570fa6463c3cd836b06de05cc10c8edb00823b6c01f807900f601f4454888680f33b6c01f845906c60dbc03c816d010d01e676d803f00f22434454890a921b3b6c03c803f063e2434454cae716a62e342e090f9020209f23a5c11f03ba027c0ca92a91505047e582811f013e0cd40c8874b0ea61d5471187f11506127402592a9212e076c3b6927121d91d2e0c88ec3012e0b6c548411f813e047c3a9874b066a0644905474ba2ea2c3a08fc49d1c46047c3a580ad03b6) (ReplayFast.packedGroup 6 0x187c36189b70e560b9241ac07907262b4c31688330eba292c54d872b9f220a6453144df89be2b9a392c33d06862c3a26fc66d0cc218b430b86eb00f20cfc19e84df0e4a2ad439581911ee60b9413989d104a62312395c66d0cc21bac17289b68e4b20d40b082991515137e31686030cda198430b86eb00f21b4498488291c463b8439289b705ca010c26f807b0c5e012471a8aca8e4b18b430b8079038e06ec54e932105ca21ea390cb310e0e19b4330833d16ce01e431682250c2e1cac48682e50396071c3758f290e4a265436887210e5a08fc576834b1336265c37a89768e4b3ca4392884b1345243619f833d130e26141d783bb13121c944254859953204ec552472b867e0cf442c89290e56212c48683bb07822492486c33f067a264c1e9892690b30cfc19e88590766243242cc33f067a24941d789268e4b1cac39289a290971c1c1b58363067e0cf439087290e5a108c4da899f133226cc4d683b90cee24ac425823f10b24a844bc4995867e0cf44ca83bb13393ca619f833d1e520cfc19e83b5078e264a598c6530c2e18b45bc8b3106d60d8c19f833d013e1094314840d132a26741dd89a2a893012476d46738cc219cc7c884e291cb00a453548dd91ba0ebc472543f88b600bc1389258a7af0fac09387b0a14f1744853452988b614a26c5cd8b287e362274cc0351d3210f29bccd5f033634a2461c709118505be32685d282db05bc0b6470187ea1c02743c0390d3e13349bc46678cce138a68bd3d71d0e345a9ebc199035634220cfc19f18b92756070890b01b914a624e93d68a4b04ec6de45238a4614a429289de8a5314a429389d493d31c5438589e893b30b2c1668ca48a4b14944ec5447807a3b1276ec1ef1db95116245844c952b116c54a46f58d5215641f686f4a887015c05d52ab90b24aaa7dfc48b1f7d25ce38a870b12e5510601182c4a87f16142c08d84a87b1f8423053f388f64fca6b3d1a51b4135466a88d91032e359a6a8c1b1034a3542a1dc1b7034a342a876cbef03422eca78fc1b9034a31724bac47b08fa15ea4b4d0ed1e3d259e387897492cb25944b3870912d1044e089926c9aaf06b40d08d5098d3355c634429f9c2217fa0b7c29f02dd3e6623d8452853f0a7c7cc46958d2a1a5c39754198d9e1b346f34c6998d2065c63a4e8b9a1e3a2c62381a518a53a2e0ce8e8a9a1f06cc68749af8e1226ba7bec0291ef93d8635b8f60a7fb00c49ab52878c063b8249dc2d1250d148e49a893b0a4624ca9f8c45927e118be063862ea16703143f1503b805e128485985af01261d5c3a787531c4600a481d4e958a023a528e9d32127a13f8e0b091d29f0f021c7f18f8727f9475e8eb9024a3fb47f4a0c502f892640baa1cc49d25cd50de27a8213222d50d679f90f0a86707148424565885e1592a18ce25212d50be1668ee4a85b00f406280a4a857079c87a53a98d721bf29a7c5c1269d46e626691b884ff192c13f4f73a27e025a309c47f0c2643c23dcc7b91aa64a9466241379cf6100410d82211ee604dc0c646db8c220b0213fc27f20ca1b6c2e5863284ff18d431b85cb0b8a4ea213bc02d00dd001613f800504ed50a635f8ae0a84f13748385425941a0ebc51546698cba19a42e9437186e20d94156542385c2428a853d0fd214d458687e9160a843127491292b2a05f010c8174605895e18148bc541f83223ad2a0ec48b23dd3c260fe8f08a707011c47051c5832a4712921c035232d43de8e190f6a38b21443a992029c3b417c70e91f295e72bcc91c4565893a039c0c985892486159431e91c4a69f0b649a753558a2e14547d152179742068c90b501b87fe406a7b2c6cd1ec929369aa8a4d270628caa0dc36706ee05baa0cc05d08ce01047fa80830f9617849ba5417a56a44ec84b53cb89264f2aa0ac04505c2421472881cb01bd504e16e90a2a823425c89d84b2a813018c8c087b501c1467e244919ea7230104233805d01094d563779390a6271c449aa506b891e41aa8d2c225262523662c788d8854b128c15250eb8b36502284ec0ef21d503c628780f08fc722348d2413182621f8a58ec07916392dde3168b76850b4274142477f811e1dfa924c49f249143c624290f0a81f39fc8c4540d89aa3e8aa05c1fd019e21227ddc68709c538ae06b8e2a9ce3143402384d91e1639c41238fbaa813141c8c1540783ba44f624e804b227a47eaa00c0d5038e010c7e953ff8942023471187b3001a425a9fecfe320c5445e02e9116a7ef180c24f86429ebf068c25181dd1ebe1d4c8a7800100064292109c213075242529f6c2df0c22123c82d4fdba456490423d8fdaa44b1fc491287ee9e3300b478c53e185c218e29eec04511c1472614c91c8a7b309bc03753d7895e44c484653d5838e010c05053cb85c218440528487003a3fc416153c1896e18e29dcc60321f6431a8e0c60323813b3e2018ece9c770b643018e3aa1eb128c87a4fe380363f8a9d1cd591b7607bc66b539f87fe1bfa371c6810dc6174a9cec01b003e020a9ccc021003a020a9cac4fb094202348815391949a4e449c1c71127054e463848a30a7071c5c52853558e121c3c51553519b6e371c2668d26909f0dbc33984f68fc31f84427534f806a4ee404c5003806a400c21e5273a4e602ba8e9c03f23a54d260d590e29ea713647a952c380e640ee20d908c9d2b)) (q (ReplayFast.packedGroup 6 0x19fc94b44df897624c21c9d3a91d1218da1b7c49b25c10d0e154926a86831314976405b8682016c02c93248683020404182a31c41027e04f8b53031f063c55d8b8c867f16ec74c433d9c462d6219ac60309461fb20c7cb67224e061c0c7940314b5063e03c8617013e2cdc338866d0cc2035416e85d313961bac04d833f067a17045074187966e0d0419f818705ba1b920c3cb372156061c5bb91271552137c0c3c09f169618b430b8b371632035c04d86710cc20cf42e988f711b609cc15488bc82d3068c815409f8d66027a08fc5d52589027e59b811f013e02448558b771f5a17ca08fcb37023e027c19a816914f62b0c0c3903316ed061e4758b73094200a4048833f06861bfc04a87531c46219c0c78b5882d323ac1c9809f067e0d0c019818701261d4c711836f02d22b3c38a849d10ce063e0ed82e7031e12149c5472590621c8616b932c86df18b4475839315162a3c27d85810da240020c3c62d067e0d0c0c8818703b60dbc52f8a8b093a45d40da875314c6388c023944901590dbe3168acb06de2e1238ac62d159e2e5c1b7d17506d738945ac4335966e047c04f8b67066a0dac0c8833d06862c140d1819b15da011c7dc812086d70cf41a191ed160a066c5734335966e027c01988e7067a0d0c19a8b7d23da2a0c31682d701261d5c3b8875b0f3611645828ae701ce0d2c0848103098a01b488a85bb00090d8e0368004866b027c019809f02d3461c316411f813e024403c80d9163a29ec561811f009606440b48b01066a0d8c3a98ec286c7388c70f909b1d262b8a19acb1d00f22c045b791510ea60af6711816f894643520b4c079158629ec0258b1d012203640b781db02d22dbc8a887531c46128c056416980f229ec58e836306de0cfc19e8f6702d22b8c0a3834b111505be025833f06861db40c78b6f0a264544a188b72823f01e45618b1d06d60dbc19a8b01043206540ee8892813f047c55680450cda19841a0833f067a4444480816f21560b747e88b77057a29ec5618b1d062e1c5458086a715c622ac04f471596ee19b4330833f067a227404fc6eb013d1a9e86b93f1206d05be246866d0cc20cf406a90211cd644e45bb86eb16de42f4571411f955a3f5c03c409f85ae274204dc09b0d4e047c0b78b448137026c163809f01360b345bb411f823e026a353d0ab0d4d1bfe16c8aa88dcb499c86746a796ee05be16b809b81361a9c76c816e8d4f026c0b786a71f551ab625380632402179422b46a78192033c2f9c0e3163905be0b7809b0d4e2aa416e809b0be605bc3538aa901a600f41a0833f24ce0292353c16f013642ac5bb80330c061a9c04d45f382de026c2f98a7b155200a48558b770c061a9e77186cd0ca22de2339c8471dfd17ce2f9809b05ba026c1a0833f1ca20c6415e45f382de026c1a0833f0c9a2b0c53d8b4b16ee128c02586030b8218744148e2305ba3f8415e416f813619c433085f30ce61a9c0b7865100f203543a5862d0c2e19b4330833d0dca1ab45b18adf0d9a496a356c62d0c061704536862d0c2e198433686e5067a3e4c22d8a9714c61b341a58a108d4f17cc339862d0d4e431c41988310eba1fdc9fa916f16162a92353c6730c5a180c04d86510b822a945b180330d9a3b8a339c62d0ce64fd43aa87f1247200cc3018ee3013619b4330836b06c6194437f86a717261c5438589e9063e23fa339c07901363f5c55645f3a22217cc55688e708b22b2c01980410c5a0d0419f80950eb61d4c4188e23218e16ec7d7847f1db601248f282e7058917ce8888b5309bf18b48938aac876344fc77f436d85da128c939409b96ce026c1b683630c5a185c32985e70bda17cc1d882ac87cb116c92c43b186da0dac1f283b10c5a0a44383911111be137c55090f31659137e316833309be00e43398721153119ce316860306664484771875b0ea620c4766883b0ce5137e55f92d315490f9631687070c2e01e41f286ad09be03443a58ae689bf18b419984df15422a645528721800e4b5a356c13b14a62b7a26fc62d0666137c9fa875b0ea620c4766883b265619ce354883489bf18b403c8adb165a1c942e081911ee50f961b6836b0763223491582ff08fe4e2a04dcb3707622d9c31686170ca61c1c339809b07ca18b419984df0fd244448b787f10fee1d547508ecd22424cac3548a9889bf1fbc8b743e58c5a185c45c409b80f211641f2906d01350f9622c862d0c2e01e41b6836b06660bfc39088291066388c3ae84df000e44448908858800f126c30188290fd23d6c41987af1c460bb41528e3501620c3c94483e5000e157494f86ad21fd137e07d84df22422a6471a804927991c86316833306820cfc863932b0b76444439591210eb61d4c766883b0d521c8441a46a98936180c7ad8e2305da0a9471a80b1061e4a2435483e5000e1574425d29f21fd20d696b8abe8e5718b486385bb06820cfc96b8aa50e4346c49154673966e22dc39044df8ce641e21d8cb67166e1c8403c862d09be0e4c1d881910392072c5698a9b0c0620d45258f730eaa16ec3f8916f08b20a645318845216a2b7a1d8c0790c5a185c3298721166e137c2cf836d06d60cf41a1872b23da1c947b183b10922396406382ff0c5a0d0419f82c50c0645bc2428f270fe10ec631686170ca60cfc19e82e507621ca44db472b80f218b430b8603106a) (q (ReplayFast.packedGroup 6 0x4d9616690a6a6b71334296532584c209d298fc7f10fde01dc71193158212002471a5305801638d297cc65f06960d544e052ed85a21b444c852db90a21fba95fc50f09694a9e99782d10e293fa61b786cf0b1a49927a6d429058504be7f48fc48103015c040839d1e9a04bc1579442a54713ec2c0852ea53b0d2c46d52978c96409a939c611116d499e9d08c7080e73edc6d24071805a1fc43f787f30fa21d3c21d843900e609b4038525b808649660e690d29117067444552318eee054a02fd0bb00bd48962c38d96a4430b8483884c509263ad431c819127d544c6898916ca42b470c328886ea3fb00141e38312a3f3197c28c4ef9881a3be28f8c6d5205147b606c8896a36303bc0238024a34706ec86050698c220b1219dc0cb28850ce619c833b0e751fb63b892f88a9b1b7c2479069058e4c542a684850fd946560f784a10346424a8c3c2cb23cd3d5e3438f56903f13f440f5165839a428c2868feca2871314920513b9b7604ec66f4957881e065c4ab4fed81de010c0c4909d04423ea47f6410b9ada34d46768ded20be3242083c10b0006041a895d13b285543fe31593970441392e0d3858924312b8e8958f249083392c97f4387870e2b8c42050f1891212a45a94835811620d48e149558a0e255286bc0632302129c173811f08ad42f62339200a16b29ac64350a78c061c5430e509b8b1e3772629c1af18a5416e6d28e0303ce33e2294c02f0a513fbe61482a518093f9616b93069fc31bdc25a4fd5a39a350a7a2c3691e893f066d281471a853eee5f98c2917fa50845e64fb98352065c6884e5da1f2397485a4f878c9619a27b9cdb70b82372a7b1cfb30c613d3e16491f09e971a8c33a4817806e205a759c4851d653c760188f1c9e63010c91849b3897a26ca796c01d220903b619d80ec90274d844094f29805e4852035c00100d5399e23f8e66902f0b5440b4f2788fe43c205ac1ab016900ae01592da9e4b126c9e240e3844a038a78ec2db26c913fe24f84fe9e2700b47984ed783623b5a787c13b01bd3a6e0f78d5295a70fbc56944278382070c213929d07de3a6a76dcd831ab2064c6914ed9927631e416d8dbc9cb710342078d82969718b45a54e4d817e09240614e4b86ce396a713c2d5059231e2629c1e721253126787909904563fca5cbc58f07c12e360088274970b16ec24b469d899a1a723b9c19d00721dca5bcc48b214d19268d2864888570da42154b7380ba4eb24aac04108fa143c7d78fbb088d210e42183af078e25525b1c1b324152d4e28384d709a22afa40dc597103605425a2c2011e592cc62c693b0965f26643f84b2d89323f02580cb01035a06c40d48c52963b466c34f4b19a6b63752587c9e313ce1c3c4ee4b0ba88206324d1c2f71345264683c8e15098a16ec4c88530960b0b4c1b682ed00023932508d4311d79067e508819f18fd095e12b8f24800f001c9954b01965e31240db8c7081e71adc375405980b203ca576c51309524652573cdcb19f238bc6114ae3824e0f8c3d84665827a19922a0c54108592b7e01f8f8686370e5c18d84248ff7093c792472da3be025a349c2590e5a47e2276c69306c21fec276405f80be030a56dc03b23192b4e1c78424959f00cc9824abfa1ba3d3a3cfc48b088d0f8624e922509610e161f08281070a1e7a55ec59127612aee20581ad1c952ad69539244955300d49134aa5893a4a8a550ca3f14821c5c5134a9b8b3e194439c4a97a0d6192c54b4a55891247bc26884d72456017423380410902142c5248a550b6a19d254cd191244d2a5e8ec9142867f131419f4a8f8b0e2a2e78e84b09507388c30187b3001a38d2536cf831e25292634d8699089d291e26886751f463ac22dcc4890a12142c7d1844509ae12042428f830bb216e4010845291671fc416388b2945b291c524871714591afe335865d0d7e3f92508c19b036a35d2315c36906ca0882313c6270c56121a507c2d7069600dc8638fd502111f563ea8e450fae20c40db86d10a6227a623b861a93a3099c17d92b88e570a64016872a8ee7039c27e84cd204a1f3c3ea8e1f0ee639148d149b78926010c0e08e65132e037a4dac491015126ce2b99220935b1194268911487e70fcc11049a3819e0a340fe801f0175267e20682c9061d26763788fa10c8e11dc2ea856109d24dd24cdc49d015a44ec95949999e361edc8b2852e932f0b8c76247f59c8a1fd48b64995898a4afa4c9c2d3218e20a44198e230eba38d4000922693131d54a1c4987a32245d24c2c2cb1d4d25e60e1850d1e16427411049779f02256e02e8469010924ae16f905d1c8124a693887f10eaa00cc8a74927808247f2492c2cd121b0a6493a48ff8afe2bca473c6511121235e0238fcd08fa4d5422448b9859629aa45bc4b70c6d22ae0e092788fc7032c3f1489d87520bd44ad488d8c22124c24346a18d4247ca445d1f303de140407388d70ec121ee5b68abc90b3128417686f10c8d0876713821c89573d2c255484785c24ae241ac51d23811fb62dd90268edb192c82d475f8c12175a3a5c49305c250b2395c04b238e1d7c71a471585da20a44198831000e1fa43d787f7054a0c3c38992388deb034c37a46ff8da24c7a37ac1d31cd11b962458047288a03c4853467f89aa046a338c08d26f919b638586f48317109c94e83ef031519861fe8fee8be7) (ReplayFast.packedGroup 6 0x1c2447d48c7919a23141dd88c6929723249ae88cc8e2f23ec47c871711d1251650c89ff077628c24a0c95912a60ebc4a448c38afe096a460c8c1143627dc1e08a02918325744a883bb1289210e421894112960ed44a148bf9182230c45f49719eda26bc4d54967806a2bda4b2c96512e6259c4b8470d945a4c4c522870d145127e60778aff03192376a4390290e61235646a9425143d235646a83c70776285a46ac9f9076a27f203ec07d14260ebc51148a9915223741da83c711a931663418e76964728ac64981b7189d28ae0dc81b31a6d28369c494a71925277e6498c99192926f63418b228e23290c51f8711144d0f466a58c59036e329a1e1c9bd07a228341e18a2a87a30f441e589fc937b26f44ef83c7139936b62c48bf8853b0a746d65349828e012c9a44d479a8e051c6d454bd836e52f21f2c02d07c952c6a58916ca25f532c8974bd5980a06dc5ea4ed5836206dc5e94ec59b9a16346e34c5b8086124c7628c5b0149359e76a85811acd2e7631a8e83173953967288eb5037a037aa71c04303823b12a70d44f1cb6365a999c58f26651fd63fa92a2845308a41c354df80c6460482380e0a9bb0b9c80c53db8d9e3b5c20781db27b60f6aa6dc1e7035a3b0277ccef916593b4e76988e4a9b30b5475354d797da53560d19218a9a706e480054d18eaa2b3a3bfc1a309fa1dfaa67c58f18dd47262748560a26344c48e454cd9e5245f2a65c1ef0b0244f2897c45b085e00b4025808d0b0245b489e87f10fe601c40f881f30fa21d3c917843b238e131c14d829504da44ba10ec21d0179532622c916c95770b2c55d41f983f249fa743c34b1d0d531e2c78cf4a37f1e343c587811c4646fa4bfd44f0852169c4bf43e18b1e0f846b254c58012424a8fcc03f23f1530e0199218a983102c7ff436786ce108aa55c4cd29564202a5fc4c50fd952f634f880526b52c762668b1ca977161c6f14205840a04faa5cc1a31ab952de1739460a96b06e490c54b3a2da377a809cecd2025478e24e858710a2478a5c6c34b03662e32a58c7f11e364dbaa57c4fb036e12aa3f6c34b16c6205c3f68756a95b1dcc5dd5199899a0d2c5c6cb8d021122de24982e1116e06f405348b7892622da791c1b7081a1b3c791919927e952ae747853280bf017c1944ec18b163b02a54ce210111529e0d28c608dc3123c1aa868b0dc2152aa52c1cb28bf123c170945f21093a6e0f38e9aa94706cc0d08d0a867f123c318833f0a85468e0fe91a2a94303bc0dd9062a4ab06e492a46ab852e0c1c3a483d707be1efc35583a6899f1324267880ea93f211c00e90849933160c64c5139892644e2a4ec1ef025d111622c84449c330afc31a82611c3116462c88d98a3f303bc01246e78d6a47e4373549b9faa3782a4cc6830d6a1b9a260c025098203e2a4bc4cd18a1525641a9238a92706e45ee549197da068c876472d85a61cb2a2dc2cf035a1cb29c7c1db28b54dbe2c0936e8a2f145c81e4ea9876a14c26f3c4fd1d51183e3078de685734e3c15c90e4a91f02ac5734153a4f6054aa46c64d017f0b7c05f548ba066308aa44c01704c2412273ed0331bfd0a868198cf880bf12a415082a700bd1cf620b8e7c817f033c1ad93bb05ee008405f80bb0e7a07f483750cba8ba432a8d9c34b0366041a2fac5bb0be91dbe325876e961346cc58454878daa1cc2a42d2972907161c61254818b1e06bc90c547fa48a33d2a3ecea522d951ee0dc93b2a8f300cca3bc2d9154951d616580330b1a2a92a39c03328e30b2c55251438b76450aa37c2e513b951b61698a6aa8d71b5c2a454698c9a0b8c84190e7092606f4a2f526589f616049329244a8cf1bdc7d15465836e32c2670c1bd01aa39a25f3cf9103962f9c8418bf28a4b14946705463818e272a81cc5871b99170e33c85c2889b011417086111ffa12342e6844d1c7a18e40b89038a01b439c00e82e30c2240329e9c2d70da20d2c46293d3119951861d186da9fbf00dc0db82c906962e34164834b1fbd1a263449070a5b74b6c8b6545f803a49caa18c6df0d2a2a5a9f7c7d128614f0617086111e5a4f0245bc2e10c223cb445b536b9e363a844f45309827633e2786c58119ed3bce8368ce49d671b449b593089bcf144424349ed89524fba181c30313d927a64f4834106291b4e01786d293d31b444f48f0c86f3124c2468de686eb16a4759421986f20dd410c8ef2a8bb4764720545b98ba3c2c62554598a1a3902a2bc5930b1232aaa2ac14703520d2c6bb8905838a2412a29cc0d01a636da118c23107bd514603b8f129fef12447fb544f8816103c6e64ff7808a17347fb8eb4a89b193471e434d871e0d327dec2d70da2163c93887f11e363a847de544b8dee1cbaa24c01123b5510e41587209e1b1b4478654278382434a76fc2d71dbd3f0e7d19071284e3f0a889c01b222551068748c86a86310eca14c5bb1c794fee1a58106957b06c455e52218c22488271ec4930c2238f29fac2c906961b3c1ef4e338d8638ca9f8c64b0c6d4fae06f9104a79b1b0c1ab5123811e448a9e2c58d24314ec63f79244a75b4dec415836e9b5b23646d652d1a5a2419a9cdc3912735403625b900ca72f4fec8b7538b899a46329bec4d70b9e41c277bc2ed22f11e762c3899f1dee12c223ac01508ea1e7413c47b7899a10bc78d87d10f6e14c434f86012211)))) (q (q (ReplayFast.packedGroup 6 0xbb424f86f100aa0b2c93f92d30eb61d4c14b82931d9a20ec711830f10b2191487a84070d2216b42eb81f12029293e452812d190a2a8c67148a58de204b409587071b6a2bc463d82d51666336404f849f23ce1d4c3088e232426356c0df850d114a017459681db03fe02c438182e716160eac52792e92122134c71f91f8949f293c6924b2d8a1a06fc78593470dc2349435e81b306962532452ccd918f6479c3a992131ab6143471180db1802219c1b582e703b62c2c78586bd1a4a06cc4524af1825604b463d8db50e36370233dc7cd294104b6095812d0cf62cb47c88bc1081a2f9c6748bcb0592116c14c8af106252f9e1768be7133e3b343fb938122dd2f9e6088bd5859224325e0c49b1b7631646034b2d8cf633dc596812b025a19ec5e0840d2062126c5f382ed0fee2f54766933518b52f9e970916f08b6309a5eac7f10fde1f447118fcf184e2f7ca14869e97830bb424d8de525c21e8e3d187f6965b04ac6e4867b825a161c24c8bd51f2219ec471840d09621fdc76682c906260a645e3467b825a2f547c8812b0cf6335c5e0803b08b62cb43fed3ef0fe119ee0968bd50ffa072c37884990b0e124c383861709621fbc3f391ab199a19ec5f347fd82561c1c0968bd51f22072c378858709262ffc3fe8d590cf70b8445b867b1d8e30161258f8a97ab04b45ea86f10932161c24984b10fee1ffc2068e330e392f56096812b17aa337427d8fe9032206dc93c8cae97ab04ac0968c99199a0b8445b80d1180a316c27d8bd51fd1333624c8c58993312642c384930e0e36e492287ef1c461f9c8d58d5925e62ffc0258c17015d3166017845b2852125a60bc2e7154f124c17086111c7a18dc36d86b71d0504b60968c9d025604b46e48cf715470bb44aed27f0eb61e8e766899e84c73dac8f34129869606cc56787570ee21d4c70f8e230eb61e6c01d80e7020604240948437000a205c13187a290871c4c38583de825b161c24c884311c604b249eca431d72289a471c2ed09321e72421c12b11c631f233dca431d124c0a123c58d151504b65458c3c825704ac06a88b68257091c64882470256321c64e87070de2210c096867b01ae11649b3893c8cf700ec247867a927b11649cd895318a1210e01d848f09e219ee82b8b2c89e3116c5d842478256123c38384f112ba0cac22c884301ae0aa4096808926ce4e740b3893d0e0e06fc2868f8b0cf60914123870e927b528c905810b8ea6387c085484386564e0467687070de22a8c0e4893d0e06405c75c86fd1d120d947b3865d069e35b40d08842927b072437882d5127a35b478581db182a0dae1b58efe927b0b540d082df12792a8e69a82d5069606cc40c8d6d037e143451786e1202e3ae47448842945f06fc2868a2e949f06fc286834b036628be370894c943b0b7c865495d9baa13c64ae832b08b213c49c080d726ce4e6c94e8d4089e30cac22c8fdd006a161c16a8aa5178e035c1549367273632d41a581b3141613c44a4495d91c6377a4a9c34b1429238e2c3871989361c6246dc5870ac30b54552412b8256236c2b08c9d01ae48fa46dc12b117b035c16a82df119520462c694b48ac31c1c096ceb9255a3f22095c12d025632443838eb908062b3c16a875b0ea61f147118561183233c46f984a310ce1b3c0dc82e707b60b7ca30456185aa1bc416f89e6825715840968c91159e0b543ad87530eae1d643cd87c50e9e1dc4722812b182e36c460c412b85aa388c02a808b007610bc112881116ea33c46f984a30096219c36781b9015a0b9c17782df0c221b6c15f83290746098414883db0e7609dc8cc812b070d2046a3d8dea8ffb47cc388c81123551586388812d825a1ff45d882df0ac11ff624d87071fba4edc38c471b85aa36c22b0c03b09361c1c22d84970b7618cc7448c9d07131c1c2c386f10b42290a096c8bd093612c43f887f70fde3c6c3ff8e230fce1c646448bad18722a9c6458aa30d9e13ec02586f116b24dbc38d871d23ca15840f981f1025a0e2417787fc8e3312c4a6887f08e23375c642895d1bb21b3c27d88db29a50ef668285811a010ede50e83b714150ee61de893913820ee44e443bd8e220f3c1de89fa8e23254c1db89488e1f1c4438787190e26293a387c71114661c3c51748db805200d4605446d8b1a236c800846d2789236e0148af51fd122f62c685871bc90c1e45e88e9060e234a1ddc8e311f60eec46d46b187ea1ac2624cb6d26192d4e167925495ef0244a484a9b8366524a369c45b0da52a0e2479272884f06ec21348d98e0e236234bc69718b116462c68590948b153c324476d891e1db2518c69b1ead28b62428f4c9453143c858437989220de207ac50f01e9267624f899c944712649754a1f89364a2a50dc6951e69286601c8c48942f123c81f4a03811a2a0a4fec48916a50e16183838493ef126c96e45b988ca16e24d0c4211535249e21f8926866b023419a497388ce399a278c25504a2021a07ac0f509e10c16794918886070c1418189a0928b10344a2487190e223644b98e791b3926be74d93a7199926ae4d58ce91b2607746b449ab9d36332c0ef8cc090e30a744388d9e92e7162c2c18d9a91b3164c46c85871b5125ae4b1896b0e3225624aecdd70b0637624a8c581195523e647c85830b1a370a47ccdcf0b0e3702466cd8b0b124c5a384c8f911fa) (ReplayFast.packedGroup 6 0xd7c6b8819906a234e402190e70d9e03242978cf1057a20021a8c19926b642fc816433b85c643a424987070676538c2078a2709d624741a88a410d9e351c613435193ba0d441db86b71d06299a19dc7070676010c873840f144e0c5c553433b85c643a424984ed11020cec21381990356344219dcd7d184e501c19d8cfc884f126c217842715ea13f43ba8d1089db126c6f28d691a2e023c27e8883084f26643f88f24864301843838871029e162c31d83211bb237cc64a8035035e46bc3ad87590f8a1e3c72286cf157a400426684f91a7203bc16a93da86fb06bc8d78e4729550c8631d858b00c21c1c2d28871029e126c207893d0caa328c55b81b10d9e258c52081d91d1a06c44b186f3081e289c3838f2511ea3fa43fc8321062e13e43c889a913e2109c76b823b05020da41be812709ee13b451e4655835a530a31dc061029e368a2c5c0610e0e1694438814f1eee07544b1458385c2159e0e2850d091e511c0538ec701be1bb405c888c86cb1c1c5198703202e4ea41b2452ba5be39fc901414f8e0e01842d3814f0e0e103c2c586f11279053e030814f1b31145e2d3834c899f1c1c242c5a5069910969d486fd0d76121a1eac7f70fde20ec3f3899c872746448c3414f80c21c1c2d3814e871306a4850434d8852513c513414f8b0e1c1c378814e8677032447a4245894e018c37884990b0e091218dc6f10932161c03184a7096209163f784cf24921f9c17385d510b6159c22b4109835a486207fd4db035a503a05fc0dd11e9018607f8ded00c2042405f823f8a1a42a205fc10901fe02fca528c9c817f03fc0308707017e1034167823f006a479c3ad8ecd06260c3c14882e7269a11649c080cb067623a41228086847f0b3c2068707093635a40d08063094e0f5404b875b151625743e2870b10860b9c1ed83451c9a40641d18940817f0e4c11f80bf1c5e372205fc0bf180d08fe22d916f0fe20d343aa81a11d85042607f80610212028c11f8dd91be6325401a81b9017e370c20682cf01321d6c3e28b530746468c9fa8d38847f018408480a301fe1c1c11f831b1946163405f8c81081a0e248b38c55207a145c240847d090a2e7478482c71dfa2ed21c4c1fd0146116c8578bb48637018407f8109047e07f418d849b017e373c1678a95215e309a11fc0a319163794a058dbb25023a941c4410981fe018411f8dd91ae210940848c94884b37cc3678707017e370c16789691d2d08fe07f8061047e10940848ca2884b08fc0848f77084a319a236c1a5084b13f47f44393817e36ea11fc70701223ddc11f840d059e025c3ad87551d9a1fc418782e7071200d49a6923908b64edc06591808713126c9708de4847f08fc18d80bf1b9d0d3605f8d5e8637126c01a8810847f02447bb8dbb1bca38bc367846c81ff0d3411f848f0a560c041c486f100c21c1c0df80a303fa1f2407e86bd12de10345198ad307de109450a83990636248407f8c4e86370fbc35e82cf03660e4c158831b067626c414c8bd8869b14ac38385830e3608fc37883890a561034519834d28be32421a6c1cb0392313c1a5834d1429160e29583890e0e1c6c20686f11466160c0d08d6c86cb3a241b28f631289160e31d896e847f14ac1c4840d047e1bc403087070b06028c4ef85a11279160e37885830212324a2c1c583251e218c78d93b3141a2b54a1d423f8a560e2437880610e0e103432a823f0e06405c75c86fd1d120d948d1865d06a6251211fc2cf13ce07f411f885b032228ac15890c08cab103437887070caa1c6e38190171d721bf474483650cba0d3c4a24655812228344b78a330c77094c47e43d587aa08fe4b78a33047e094c424453586be14046b7452b8712018405f8dbe899f129c0318587093e1bc43fb87ef249220ec3f385d51f42115c23b91c88713018438383d5071201842c386f1148623f412c825512de133c29a90a8899f1bc43838a51149a41341e98a1487130184383838907ab1c0c956820710b50e4e1c989e687930f541e4871c83d7138451c414f927a290c2018e890c762a82096c1b924c904ae22d8ea68213031c45b4061825604b40308dd919e2370c176840d0592098c64a81091f22243460c41099b861c1c164840d05c22a9c42089ce80c304ac38380610de204240a781cb081a527c0e592ad05c222dca2f8a331d8e0924376414f8de21c1c60b8707081a053c95688411465053e4f98eb913dd04263788061092604b409587071b6a04240e582e1116e49e4a2f83931d8e34942868f8b06961b841248a2f138a0f24500410991f2370427d82e1116e38f406885bb18b652f46924061825a1c1c37888a5149e14ac4308c3b081a254c17382eb05d218441658acf0eb61d4c3ab8ecd0ee249f4189829700c2330c0df850d0e362c2c35e88fd049228ca030c08b085e13fc70f849f03421954304810903d603a40304109978a2b0456282250f621d143bb81091966053c0e481611211042601d834b01ce133c084495392ba30ea38dc50d037e3c2c9a38cb30dc21c6a430c12d114a293c295849f0de21c1c1768859081a0b2488e81db03de31840df850d1e164d1c3708c4f0e371af44a94263859e098a295ca4f114a04b42958cef0e3630ea295c6f10e0e216464989df09f63c8c367928f189e218c4308f1b1c464ecc2958fcf141a13149748bae90b3)) (q (ReplayFast.packedGroup 6 0x624085486390c201044ad829125a633b2430c7e30b17162c1668860822f045c811808490c311ac42285bb1ea236646488d35034e180c40e46f98df21cda2c5c2fb090a0b342d1946e890b29146cc43cf8f96490217dcdc91c0637b41e782fb090a162c4308f910c1a45ec6748a73182121860e5813b1e06031c0518043114635a40ce8d308b1737b41e7858b10c621d22c5c58b079f0bec244848510c2383c5bb8ba30b3e16e42328e93079e072c8c18e150a92134436b8fa2879f353401b82c919520b940d988cb114a036c91583cf23dd22966a6834b0592032c6168299131e0e461c889c090c337b417d8485114a4ca443048a59bda0bec24288a511f2242606d84ea91f337b424282fb114a119425380631d264804537828d05ca0b3464e8c211a1a0a6449c94dd1c9d2296244922b0b761f8c40142fb85f6380a420c48d01a2195217dc8a505f621046f648a58b160bee17d84851bda21843c6c62f0d9f011423289011c2a41e490085c702e228c217dce031bda0bec367878d10e922066f4845b185d21d63068c9d05a63b4c610478d8b161b3e6f682fb090a1b3c232878d19ed1b3e2538063193a180c24d82d3151637f4610802902c60a64771875b0ea6393c2938831106a0b9c80c887485f7380c6f684850d9e0bec431c86319ed214e582829110a5218e234878c90a70bb416989930b7617e42ea92c5106e20f43aa876910a50bee234813b019646044248b6d16ba0bf417d93268d9f1f8c23486cf0f1b0bb464e927f13262c143ad85bb052220ec08f85f88c771fdc31d87ee8d9f33f4620849b1e1a2a2a290cc8b02763102242cdc91c0637b429086cf090a1e3443148718f42086c3dc88ae90c72184306917b1bbd21862328e150b76200a421d44927851e363c6884199ee2e0c37e8dde8f1b0b44248922b0b761e32401c2cd0f1b33dc5c190a68a43148470146fd859a170485345219bda121436786fd0a411dee17692c48a43168c6b3871b1106220487b82cd13ba02744b18af30b8233a46f28b5b0a42001a37ecded090a1bf4701477581be1c6e2d18d6711e91bf62328e151ace0b342dd8af28d9f12146f6813b0d9e377c03c86f3a6fa2db425384650b7241e48c284d11e7902062358f5101011b3e09d86cf1bbd031601e8469018a2b42367cded090a42cc03c84a700c611942298e150bc21aec14e85a5185e0a644d446bb891a129c23290791c2a018c22985d9240228c435a84bb0bbe168c27b8f450e711aae1668af2890b37242428e028cab48ac49391ee890b12142c5863f81ba13aa31dc0071d9a20ec354460da702377a2dbc75b10763b343a98b5b0d5233a22c5c13b1bbd12166f684850b1633dc64e927f0eb61d4c766883b1c462e0c5c382828b1701e42c580e116da129c8c085b9230a0acc16688ca8b1701e429bc48908d6010422384d12456173c52a8b6d094e145e79e918489db0384275c2cd1edd02fe2d18d67017d12166f68427859a0fb62d18d6728dd0a0e169860305da128c4c98b051c6a0a9487a92890c860a0c91e805107da4052040c045091250b406280808823051c44843cf8b7652fa1b2d0f5057b1da419a414f806a0b4c98e9226828703240a78143057a14ec7ec42bd8e0e16840a1c58711ea053c0648143057a4f7483b86170c5a036c5b683518b723f64253860c857b1c1c746818ba706487c7ec4175891648ac493941c829f03243088538828740cc064c70700c2053c06480b9028636746e1841108520b8416489ce828718ec064870700c2164c28b40b98192053c030870703162dd46ec8b711b3a32546e1842f011600d420882bd091e0b3c2148095035a2aec474875b0ea61d644ac80dd06ca3b343e2878f0de60c3c149863d0c7e1ecc27c8e41017226040ba8173038634e41a586ab1086050c11d41759b3a370c2088c950e0e06b46b8817507b6169c385834c857b053c0c580611b3a032438388710909062e06480610e0e18ec15e818b0a1a10a4a2788e9215203720c5c14f019218ec15e859300c21c1c24d8429289e0d3447480dd03160cec6338197094e256429b8e40867706b41a842bd80c21c1c2d2863b0b2603241a6418b99162a2c6dd40c9829e018438382bd091e0cec17190a3079e367469c840f0352109c28681c5014e3b1c37686e1019218ac1a5818b1285109e6ce81a921d230640a38d71084e08cc6ce81db03ba2b246784427a8a21e321e7c33b057a0b8c851848f029e0184383863b084e13ac28681c5014e3b1c37680c90c564e943bd818b081e25644e783cf13fd13ae17190a321d2103c7dc85931e4a1fe43c8823b046e076c2758bf103ba2b245e544eb828e3444a038ac91971109e0a78dde8677053c6f682bd029e018419d863b09d6109c0c881ad0352315407793a51e16076c2dd849b081e164c79287f90f2208e40a08321176a38bc01f862b20c50c860178320884f053c31d82bd0676109c275c40f0b26322c0d68f2515c61fe401887911a624cfc7ff433b829e01846d1833b084e06b40cb8c66884f0d4464e43b78b2607742db8f2486a300d4571433b881e164c6458d5715c63c9401487f918221e4471789ab1ffd0c8622d849682530b5409442bd829e018438388710b4a0c8487482e30c760cec6ec8df318320af4a718d39035613340a3840f0d9e200a15ed0e91832) (q (ReplayFast.packedGroup 6 0x2fc5bb8383072218bc3ba85a316ee1aec1a68db28723119483c878d1bfe131470a85c70b9e4c3c92281910fde388c32d84d507222a4c5e68fa305da2ad43f68bf28cb71e346ff846520f2131498792450fde388c1c881b717c10e467e78cf8870702fc21a865b09120e44034804100ba119c7a891ef0b16045c1c146a980660db21c1c2e51e9e0e0a1c8c0bf001e0bec1c88c9f09322a2c346c5891b490e4632d8e93017e1a345db8c5705320b947a783908d1b196c05f8b7705f61a3406d82cb1edd1a36232848916da129c90085b9090e29bc300828d1d26350c6bc82cb203e0b9443c46778b0216246d546678e6e4074200825a8cb7003c17d8499017e196c5458c9e8cb7003c05f82fb0c5f16046ff429d8cb6199a05fc29d017e123417d800f216611ac91580d10b761aac260c589163e4d94667434f947e28dc26087cd069e0fb2260ca3700d2045c1f6ca0b287a19da19ec1cb1d6a0b1c22c843f095e20ac1f6429d817e0114246829d067a11949be907909a211d406f8870890b3a6c10d88ae87db41c47ca8546867b02fc14e848d001e0bec99481cb1d6a0b1c2328e1520f216ec2688af30b7612642bf83ed218e218c85388290aa60cf454043ed95962b342428cfa871b0a942ae90f4853b0a7405f82fb001e119470a85bb0d5616044ce892519e9081e3f88f1b1d42081a14ec0bf008a003c21a890106821aec232829d0b4a385483c88df240228dc2f085df0f9626a451f891d071a1a34036943c8683018c2538045091a031c051862f1ca2460442482b304060abc2608486840f4d0c1a08eb2817f1aa4103800f07da037405f8427891219521f6c00f0d5201e41038537084e1aa400789d907d9109e007851b0d52109a422c87914451aa617d800f040e0b3435447e1a36a0f3a354c7e10fc6211424c84b10fee1fbc766883b155630f43548006908b119c2c08aab187a326c16688450b76429a3f0c49915160104169846700ba01a421a858111f212247a884470b16045c172838393a6278c4e084610fc20e0a47cc7e316f633d45bf871ba4fe10463ad87531d9a20ec7118282840f003c10388f91762038438d8c6f08ca3afc0b5841118a126c62c48c6e931f162493348f9840e23e24c0c58917ed23e607082d31edd21b62c08dac840f081c650800f040e0bec61282d30932058c014875b15321194418883b12d221b4437c85319f521b65c988f8840f003c17d82071762119443682cd05323a4c1728c510723263c1a5839090db126464d82cd0532160492287f70fde3b343f3830d05ce213c06d886f10da26c2427d2012592216a103c2d3040e2714232927f0eb620c441d884e840f0b4c24c816300521d6ca36883110761164103884f85ca232c42780da840f12640148a990b0215fca36845902c61d6c766883105a60a6418682e713022df446f885b0bb6081c10189dfa3821b0c50d49c58932267454549b19936180c584499d8b02307a4c0c1630eaa1fc4429947e92c706dc98749538e72406c39b494588f647ba007c00f1bdd25061738264927b27744bd855913cd11ae246865484f3086c4c141219f660482085c4fb035e16141ac400f85f6042c235848d08ca385483c8279001e072c99484d11d6a0b1c49e890d158e33cc56185f4927b307453f8a7b0beb167c242c5b928d63e8a007c4651c2a16ec60a878d090a17d427d8eb5058e003a431ca0327a117d627d819125d912164928cee84f3119470a85cf20f201142468c1504f23a4c268816b08ea037c3d0821b135e4e34443447596da129c48085b90be909e660a85a310c6121423a893d01be4f3c13c493d8b4624841a68d9e88eb119470a85bb0d9e11d2490c04512021aea23ac0df1ca20b1c23a48639bee2dbc16682990d7649d467747ed875627e229ac1a9240d11d627d800f893e0a640168475001d11ae648846b059a042c17d87ed0a6a218c0b1875b107620c4232884fa402213c47cc4a716da16e48c2846511be17642ea8063218e4fdc2dd82e7135a40649238f268a6b14d4431c163106f1d4c711875b10763b34430453582c61d4c3f3875b107620c4232920111be13a42ea8063094e127c30191c127ee190436182e70dde216ca6f8e4d248e076c29a873512d2158a3f6c10b182911ae08584ec88bf1b0c98141238282048a007d0c72772003c4164279843626bc4564131a2163052085c43505f601a4235810b1c2a41e42e7884100ba162c098851b090a168c22f87cd069e09e222fc51b090a0174020846b00d210d408b8279947e28dc505845f0fc219da098c48d0caa210443184a10fda3a4c2d18d9b148a079c166860305da260c13c813113e11fb643182d108d612844208e150b761fb49ba85d511f2346430182ed0c8620dc41e87950ed24c148ed48f9894222960f3887588160bb488e47ed85a211ac83c84a10f961fb2431c0c519d91fb630182788beb3cf4243436d83661fb2085c10b192109e6176804108d6256c148830d06da1e9c3d2800b00021e543f482790bea190a2c5c46b0b164e4443187cb16e64dd423d85df2455218e02091ef089611ec2ef8ee690c32d945b4828319d9162e02e846b0bde17a47cc922a82170b340858b7308f648ac2dd8033227e489a085c8610b1601042358a6f10c605843e58e13006647bc22584bd08f646d4121824d244e) (ReplayFast.packedGroup 6 0x128446f44c188b208f446f885b0943175417392c4880324ec172840112711216238830705f6126400382230722003c0df87c90a1a07f459e84851826323c6998e7b005206cc4b78a990ab2248a242c50d037e2cf40fe893b0b3e0eac1d48705127a0ac442d4471800e24221a7c2d32241070e4298ce480b3116439681b31a5d001e00380c5000e0c1c1118391001e0bec02c82cd05ca21e40e1834f18da354c23880970c06195c3a9434f859a12642c48a8b18be14041a744719aae31b20e1c2cd093211c449c81c3277e0f0490c8c8688e301e4166805709320f0425884710fee3b345b684a7090a08341078a8b0352445c6264485818625ec173911e88e32a2c6364059819613aa003c3070722001c7c88223001e0bec16b8059043626ac129897b013a248c2388ccb032e3302238c49908e212c43f78e2321e911c67c883c18b12363a02cc307000e0e447c88223001e0bec02c8d9707fa33aa02ccf911f1e01e402c4365a1ea15745014007860e088c1c8800f05f6001c31f4253843626ac457400780d20b5c17284eb10f2001c1298c5f187214040f7836484a71264129400785ae06fc1e0893912f6092c1248243139e0f144e0921b0cce2d8467583cd000d094e54582d7093210043968939047a094c126897b139e245420481570ef21f7c230440183423592183c00f0446375215ed2130ea6292a111c2232612088c20082bd0722003c17d84711e1e12141838e591d361284346913c89432ff45f98be124124782242c40108e20af4111800f05f612145fe8bb72412162424c8984890b116c02594171b4911c615e8223080211c45488c3088e30af417d800f0722088c20084711522167c01d8a9303962ddc24c920915b6125c26285bb2306151c285850913ea3ac433a44718446100496a84339e9e3dba200c22326120bec0078391057a088c200868d100910067038f91093211a464f840124fe51cc176847b0eb61d4c92e883b1c46175487a85590c8d10062cf8f91193e0b2c93f82ed0eb61d4c7668e23061e43d4839840303b635e47bf84e522bd095e5df81df1779088e09d82bd0446095c2388bc684af0af411182d108e2170454090a68447095c15e822307220bec09d907b1f22333a12bc391057a088c12b82fb1f220ff459586fc84af0bec1c882bd044604ec12b43fd8b121dd212bc3fd1f2201e424c840109621fbc71180591d3643d202cc46900ba00f47c8850d038a4a0c7d4802500b229bc07b8b7320fa4dd424186990bb2095c8c982c50c56198212bc3ab0752405c33a8f810d461b744ad82570e6110067c885c109810ff67c88f8f0909088e15e813b04460bec1fe8c3d093200d454c8589199d0ff615e822305f60ff44d8877518dd0ff624c803528da0fce22c88528447088c09d843318790ece0df8f8b04b63b3c8894223857a0bec09d8391001e088c96a84ea84470ecc17283f3059a232c2cf89dd094225ec11e8243049224e44e783fd1d5a00fc831802314de088c4ed84010aaa279a250c08d0932154c88143f3a24e32821d9c1bf0a1a494417282cd1272232c1e0897b049609244e783f3079a0ecc1e289e513923abc4e043fd879a0f144f289c10dba0d521f9c2cd05ca45ec2e0845913c247542e985b10cde13dc9ba43c183b63e2c9a383f31cf6279c2af83c087e7076c7c5859f13ba155c1e0ca6f13b50c1e09d8f0f04410af615e8dee844312443d081c50036029c8a386ed0c5608841bb82ad1aaa156a110c22107e60dc418342bd85f60e4415e83c105a20ff409d89af094221d4250808d085e354c2e0850127710ff61fe8d9905a212840ed88748aa3180c72e43fd8aa2071409d91651b32079c49181a91a690c1e1fe83068ab70ac41834551859a27547b742bd9be204ec67683910cb60bec415859f182a012c30182bd05da497c27c855b0aba15448c18983244628f2415c2fb0722196c96a859f182a012c30182bd05da497c2a888f48cb7196c6f8436d898a0db232dc3911f220bec648813b19da00d416680950ea6167c90985c1029e3a643618d6d098a38da235cf9119210e4600783911bc20e446ff813b072233e432d82fb08d616041c888059b4a1dd689592388d77000471a465b85f611ac1c8800f0cb604ec67c92092262308a32dc65b0722003c068805d08d23c842708fd511e1196e1c882fb08d607e464f446b9bde0e46007846b07223772317c7f10beb3a84997439185f60e44a21924488d711ac09d83910a7733d45bd86fc88d70e4417d92450fe23a842e0934287eb1ba447d4391801e37541c88dea87db46844029024857b10bc15e8fce87230e441e0c13b19d90e469ca82fa871b1ce41fa872e870733d45bd8b7f05050d3e43c887721ed0d3624c8a8b0b02377208bc6d111f502fe1c68a02801f02fc17d800f09320e0c2468045069a01a402e8467216611ac8f780d1069e3d44346858b022e10d41c8853d0a763ad416383ed114a347c1a582ed1292284c4f583c1056227ea1f6ccbb19aa0d2c0d48948872328dc1f68a3e869f12348f7846700ba19dc2d1858b091a3ebc3438069008a10d41a7434d8706011424680bf16ee003c17d834d08ca4df483c84d108ea0e4434680df1cd214f447a439188ca3854022937d091a41e4268847503963ad41638391152617d46184391921a33e21a6c2fb001e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f4096817d069a326c62884cd12c50d3630b862d03fe058401f8c3d19360bb455a8c6300ba11a433d43478dbe4c0a0becc91017b04b430b80bd0c5a05f40ffc057019611a45b6934082fb04b430b80bd0c5a05f424781ff1b9a167c36f9303286207241a38dbb2746356474a8d22868f185c316859f286206446e4859f091e1b7c98191890ea6336c4288d5c83ff05f405e81ff1bbe02f409686170c5a05f40ff8ce516ae378c1768a97032206fc16a902b1ac907fe09686170c5a0d1c5c48e050b3e1b7c0ff4347825a126402a842f01160d1c67d8b9505da0b2c93f8a8b25a61d6c3a9829705263b3441d8e23061e43d41f185530ab207c421143478c2e18b42cf86df0d2a07fe30882cf204e476419f417d817a05f46e48db7006a371c66d84fb0b0246e402e84691a4e1f3401f81612942485c6ae41699b8e00d490c8169297105f605e812d044a07fc6ef80551bfa2e1c67b849d05da0b2c93f8a8b25a61d6c3a9829705263b3441d8e231c3e0c3c87a8e3507c60024028929f0f76217c3c4882703ea13f40d1919d02fa182495085d70c8d07ee0fd8cf683ff02f41a680bd03fe00d424c81f919ea34fc165927f14d61d4c3ab8e230ee238d4005800903660d2c4df881683ff058401f81f919ea07ee969829112b505a60b0803f1fc64ba40ff81fb125a25da05ecdbf1bda04b40b483470812185c05e8b4b1bb62d3c54b859f0dbe06440df8d631a5a039c1678031169e185c5a5848f15120d2c8ec8543098a2c5205ec12d081237c42cf848f0dbe4c0c01a842f00ae032c6b68d35059e398c80f81db0c0202f481384810b760db42a143479bda37540b4812d00ae032c6f584fb076635b42048d35059613ec2178e63203e076c30080bd08f60d1a204c46914a50ece0fe8fe31e1234d423d8483059e0d1e26681b5006a026474887590b7639148084169825a37c46df816919da37b4176859f091e1b7c98183b31ad905a66768ded1baa0bb41a38168876749fc712907282d337ac6b682cb02d10d1e0b98055006a10bc045806916d237ac93f87530eae388c27f87d3037243d471a81f303e2014c1a387db08c648b42d784c525d234d21a3c2cb0f7a1ec41d3834708122c6a19ece2301160bb471a90f524264a24029805103b607cc2a9855907661ecc3238b1306790ef601a805508e2353c7058d0524fe0ef40da84cd21021d4c3ab82731c461dc498a4471885e126c045927f077a2a2c3ad8753052e0a4c2c0883b1c462e7c6808e3521ea0bb402881f30aa61564211c7bb0f66191c413875e877b126c54592d3077910063238645067b1dac2d688230bad0bee6048dc516862d1c292912f1b7909e62118952825b04b40038dca825b04b42008045091a09e417d937d08ca41e4268847485f709e40968401067a001c4908dcc84f304b4200833d000e0bec2388cdb1b7e01146c381e704f2037c3d08e59043605ac272888684f3079c276848d23de48ac2dd82791d6a0b1c5794279838a14f413c453790a2354a238c0071b8e001c66d8537067a168c17d84fb000e2334238455595e6156c9874537867a001c17d8d851b82142c66c4401800e36dc17d8007025a0cf42008dbf1b0e13b409d8dc719b6079c29b913d180514de21784ed011a14dc6ae850121ed14de01e84ed25060b1c7b98af28803001c20082fb000e0cf428d85a31b7e336c2c084fb08e30234238450b89f648cc400860327fd0cf609680071b9a0bec6df85370a160d042aa8dc70b3e126466d85d30abe3adc19e8ebe8ba702340e58eb5058e12348ae850d2606134492886c309ee4cac41488311c461fdc5ac92390aae154c43f91c28abf336c693888b1ab9142e17d8007025a36fc29b846520f21314285455b858e507a2aac841180514de00385371b6e300ca018dbe8a6f0bec003812d1b7e14dc7c884690a1213849a88a348a6f3e4422c850926a2371c285c6d126de1c94403450981a2071c0b08ade89db16246c34401827636da183cff500ba119c020865508f61f842284223a8f232fa096c0071b9a0bec183812d1b7e088c20080e11b6e31f416c8e9305ca05ac44484e59b0e300c0a38d268803027c200848923de48ac49384c18a6e0372200cc791b061cfc48c4223844636fc6db8c7d05b2119417288cb01b6237c2ea8c0300522112111c12d013e36dc63e87e309122954233805d23de48ac26884010446336a200c4890b3e06fc98192510dae13dc7d183918d321152096cc7d025a36fa183c00704a7449c63e4223857a3572096cdc7001f1b440964007801e088c0038de08443051c69740078982001c0078223060e0bec1108d8f0b1212cc3fc879104a61fdc76682d709c9094e9858be884430c1c2608401000e088c1c8800f05f6088412982d71b1e12cc3fb8ecd09cb0a6491b42538a1a12445fa85890966129c3fb87f9090e3b343c88f5d05ce216c0ed8f3703522f5c85182b71ecd088606f822104a513061c884010446003c17d81cb0982031c0518e5909ca35ac699819d114513962cf80c71396124447a84a71092460415984870a1645a447e8555136623ca260c00f000e088c16b8c0d094324346724401800e1004276448588b2175446f4401801e088c2008c8688e3220c87b4401890a003c1118471060e0bec49d849908020644396809708b21d6c41d84c12302) (ReplayFast.packedGroup 6 0x16c02c8061094a431404c4247881a098a04cc05b069a016404c805b00c241b41238c3d19360bb43d1836e848f126c8368409048e33d2204c36d28ea37721b6c4a5006a0bb424d82cb28e249fc3ad846906d9026602d805900c21294862805b069a016402d806120da33b4648805900b6026403043e78c6626f44eb439b859e288204cc2ed08120b3c4cf87a70f4a1d5471186bb0131070e2c68180817b0b2c0e18afc80b7016c6e5805b017a01641f387e310820e6c64f43e79bde016e05e884100b631f405e83e70847122491583f58b760be21f3c05b18fa0f9c02d80590e0e3b1405e87e305b200cc5528cdd0d9600cc16c91751dea46421f3c05b1b7d0f562ea925c8773127424c8c40817b02f402c83b91f220344383941907e90ee67c880d1007a1c1c02e926b08d23c8447684e111e210dc47b86690bde1b8c8da87170e12129438042538b82108a05ec0bd1b9602f46db8253017b016c05e8059193e3784485839b99f21274545849d08d2161c70182cb24fe0bb4252875b06db4974766883b0baa0c3c389864684b30bb41ea418189362a2a0a7c3d50961045e55986fc80b70b4402c86cd00b61b34206870705ca13ac0a789e5139e045c1cd86b104b22c3a0a7c2e509d627944e792af1ec23a741dc40bd9b7e37bc05e80d100b23e4438386e926d102f66f780bd1921045e2cd850d037e08048c584a51e8502f66ea80590d9a17040a7405b80b21c1c3748f7a80b3016402d80d1116e3e440688e010dd2045c703405b817a167402d8059830202f402c836d07c6122c30b862d00ba1294915813321fa25cc82a43e3994241b467d84a51b9a153c1f18dcd239e0bb416588b487c7116492e85d51bc60bb424e8055172a0b2c93f92d30eb61d4c14b8ecd1076388c18786470c8643d471a83e30c16212a1b6c0bd0302016430b862d00ba1294099859d07cd0a16167934c83871164176927f1c9e1d4c1488e23010a012471a405980b2372c02c8285017a31f46e684a50906119c4aa9149094a0174233845109ea04cc7738b3707e5016614280bd00b2070c5bb8e07094a119c02e845109ea3b9c4aa813322920fca0e1c059050a02f40e18ca1094a119c4aa9149094a119c02e845109ea3b9c02e8133155a0fca0e1c0bd030201640e1906d08de129402e813315960db467a43f38bb63e0471093908387119c4294059817a125402c8b771c0e167402e84a5026637fc283914908d22dcc22984f509de070a02cc285030202f4836805919420b4c2e98d3319d600c41f945d38ba633ea02cc0bd03020164643906d0b5b30f42adcaab0df901660c080bd092a0a142ad80591de5070e2ed85d90b59016624e906d00b2070a2adc2d320da479c3ad88310ab6141c25291490ba6129402e859d20da2b2c2348b7308a613d42ed89de8ba70b4c01a83f387e64d7a2d6c41f14363dfc937455b88d2214c67a4495850a125428d949b09c2327c16782e513ad12560c080bd20da1254650846910dd125605e859d0a360a142708181092a017425281330ab6321c2d688eb0a26080495884c3234e11a48a4857b0d7213d492e8f810bb6176420f8e2106f6286c33a86a50d0a0e822d6c51b03ae3a2ca4b89608ab741b423481c30ab30b4c29ec42f23ce1d6c3a9875510621fc4a4a4285817a0a1429e919f1b8e0a146e58285017a39bc78f8c7d0da20b6404b93770eb514f61428dcb050a31f4241d1271b6d000e0d189b90006531220cc49d21250a161428e0709060a1416880bd02c203ec2a782251c02166c20c4483850a381c28d86e905a21b447bd446f8da24a040dc8ee10eb61d642378477106239143968531268611648a1441980d20b944ee881b12290a1617280bd0b3a058401f906d11a20174252813308d22dcc4ad925d0f9a13d420c8284830337c405e81810b3a016e068803d22220174252813308d249ac02d925d08331bec20c85e90e6d11d627e84718b822c72211c4cd0faa1a7a0c0c1811b7d0f9e2348b7308e249720c0c18119210ece2ec8f4a8303060405e83e70322108c283906b0765108e1f3840901790f9e0c080bd07ce37c42cd8507091e43bc36f906b260607246b68d3500622d7c0738031098a1d5c3b88f2a87cf060483b80bd07ce41b42118cec88e313d427785d908e1108e16780970ea61d5c71187711c6a00040048deb08463cac69a44718bb6107c8f88812884734d42668dd487cf02f40c0816107ce122c2528ee72722178491543e79baa37ac1678423006a02643ad87591c8a1d4c70f8e231d9a01740b0803f20da13f41f389670a621164042829119da0bb471a830b00120ed480343e780aa0b3c26584c716d233b417684a31c6a43d48ce800900a60144304860b200e196494483e6884739bc6b641819b7e06046484409941a39bc59143b3834206cc6b98e6f1a7906060c08dee86db12244fe91ee830302f48368ced017a0b4c1d9860305da128c1b680af0002489c771875b079a06021d9c2d320da20dc04b436d85da0b3c3b087671d423b348e083cd061d02f609680bd069b034445b417d8b0252ba05ec12d20ee02f463e80bd025a05f41a68c870c2e18b41d9848f15623284628836d0b3e1b7c01c8191037e318c0738611204e16ec8ec834b0a861314805843c8767185c31681c906db2ac454b8ca0869b02f464380bd193a)) (q (ReplayFast.packedGroup 6 0x1844958405f990e303404f849b00be081416a92cf1b1d081615c8acf05aa1d4c3ab87550e9e1fc4326836f1c4600a41a684a519ca378c0258b210842184416f82e70652412414882a7004600848e382771c3211640a0847d08a608148a48288869b52cc922860c867b0b7c36d42b9a50e378202fc2b91f5a19345b6849b013e2b3c3a987550fce1fc41b78d8f0b1e454c22c88df2402176c6f182f727260d6c16f884f027a0fe43068e5f00bd0ae624d80291f5a4d5c6ca920922a50aae0149356854b3dd43a942a393121862149d2d71d4643d2128c4930c220b8471e86370b761b0c8d6843c849f4cbc17688330f5e3d720ffc6d10b8243e40ff87d708ee4a620ffd19b21f107ee02b8211057247e20fac211029e0ac487241c3894a50dc5b9415780a20024202929f0f1207d427e8ea9200d053e28992b680b3007c83b801f08ce010402c809b0ca602949c8815f01e61a642ee83f32456112c23d847d16e645243e540f388ce0174773937509be2512068c0f30b9e1a0c22540bd894a4372052c5e70bda3b9c23d922a80ff10441a7401f80b202f40ab801f00b2070c01e80d11f22053c0fd864b0926373476290871bf60294742805d08d249ac03f939b0bce17c4128824f24ba1c3446a84a51cf507ee0e18f9101a200f400f805901360174234926b23763c84329939b0546179c2f6815f26a213849ba869b1262107c32f866b1b961bac2e08a0514760f1c51241c3803e31f40a7801f00b2070c3258dcd006a336c24e88111b8e0b5444a8aa50b0e37220e1c01f18fa449c6e54157803e36da0a7c01f1b7d026602e925d26ea137c7d2401f83fe053c00f80991f22321a04cc099029e007c02c8f9102ae225424d864b08d2389c0fd93bf012a1d543f884b119ca15fc7c893bf012a1d5c3b887531c461d6c41d8ecd1c6a0bb40e18009061e05042068d3305070d2c0d981028387388c71a82ed001a0c3c2068de916c20cf20abc059003e02640a786531f223b646f08ce50e0e11a47c881fb277e02543ad883b02ae129492e85d50ef5055e3a98e230eb620ec418849d14064cac15290f50aba16da0a7c099003e01640ab81c31f2230f4234864b112a3e4424d82ed1942053c64e41c39f22070a0fdc46908120a0c2f3848282af01640ab864b003e225404c828324fe1d543f881fb247233ec2c38cf683f749fc3ab87710ea6388c3ad879b059600d49af82ed1c6a257400580091a8a476c1a581b3137d055e04c82c9006a02543ad883102ae4b5c67c4157806a02543ab87710ea6388c3ad8ecd00d22a9489382ed25a643d471a8b8b171e098c944829105260024028840508120d840fd8743069606cc0ab81028133007c02c8f9101322d245a68c8519c60aac3258ddb112a0bb4206839b050634b2155c71b1bc1026600f809908d505a6043939d1e81026602c801f013233b432582cf23ce1d6c76682ed133e37c204ccf9102d20262141c46900ba00fc0b081c90f9a102483185e714de4dd20b4c2cd0596325a00fc01f01a200f4882801f00ba034401e8059013611a4935807f0ca63c840b4401f803e07fe02c80bd813607fa00fc0bd1bba02f464380bd19ca016400f82830c9651d41f1896928e50a0e05e8de1019700cc16980950eb61d4c766883b1c462d445aa8282817b032c05e8c9a829f161c0a740bd819633d400f80590556192c06580bd06da015416582ed093a00d48f38aa50eb61d4c2c38ecd1076388c5cc8e4f061e4a2471a8293080e1c4c02884008557032c67a803516fe2dec0fc8dfe8197032c00f82ab00b2192c61e849b19424b8417687a2856b16344a842ab8196007c0e1c5ad193d032e02c80cb0c96007c0e180bd817a007c1f183bc8197007c01a842f019633e4169809509361d6c3a98a99106220d20fdcd4315d22b940fcc2d308220252065c01f017a0b240fc84cd036a479c3ab87710ea6388c01a80ca83f315646a141179c4a43d2065c34b262902f60658c9b019633d400f8161007e02f2065c0cb003e01640fc864b0936102423482910bce497425281170fee3b3416482aa83f30164065864b003e07e40e18cfa83f301643258161007e07e40fd947507c50aae186831305da10346224117a5c2491465540cb803e032c1648dff21e6045c61f40cb82c200fc00f805900ba11a420487cd0592179c92e9375094a29bc83181910556032c64f42ab83f207ea065c6d10a7a499464e401f8196034401e91051baa007c383865300b1007e6f880590196007c068803d01360174234926b00fe05a615182ab0bce057c22a84530d3624c423d841f0cbe19ac25f80a506a6009415a86eb1151007e068803d02c2071c03f801f023613140b485511be905a601e80d1038e0284163850908b21bfc6f740cb9baa01640b4834d20da032c24a8c4f19263c8c64a40cb80ae032c01f816100fd12568368deb059e36c46f6434d869a3242241c4a524b911be3889072869b0b2c676834d02d1102601f816112b50d368f3875b1d9a0bb44cf41699baa01641a6816902750d3664882cb00b202640b4c64b1be102668f387531c461d6c41d8ecd10c237ba02dc1b5216d016602d907700b6016403084a5218a016c1a6809918fa02646db809900b21c1c02d806108123b148368b371b8e336c24e924b02d2349a204cdbf0133026483b805a8133) (q (ReplayFast.packedGroup 6 0x2f2c5de81df13050d4e999848d093602342588883165d0a7681089b720424ccc24d84b10fe23c6c8109333008a265c0c882e321ce123491093330a36168c14e86c324ca3082090c1e702420ae2087c09f021d0c7e2c78bf684bf126c12f42579d36095a151c5811841097e01994d6821f043c5d8825f250e308a12fc49b04be12945ed924b150e163415082df22c24f8a12fc51b1536126c61085812985043e28d810f01b20c7c0ea8c6517624a1c12f8c23054613e47f482a111450c7e5d89287021e2ec412f851318460a8e25293e284bf126c99981b92985043e08792871761063630893b4821f043c0c68c228127484c0f787531002000c04992a300020efca4e418d808e122c0c6879f0892131426a8bb104be12945248b788543193c612425f8a362bdc9878c20831b146c22c8bb115ee48348b7410f821e308a090c4f323a1043e0dd80ef1cde011c245810f098a0484224818d184206e4987418d8b9203bc08784d509ba29743f690e0824306ec077810f091639bc28d843f1762299c3278121063e0634a4c9290831b120452c818d0d6e3fea090c51b0c9e2bbc2d081b91141043e0238fbf06460482068c05f021e219402f810f013e03440718fad04bd0a7e92287f70fde20ec3f390d7050f13a41d9425fa50e31ba106c5cf1f464d5479e83ab161503467d6851b01a208349c981db04be327c6d28d43103e35e212fc465240204f446f85db16da3f64326825f09760a9c85d84f684cb0d6c7f893e284bf11947ec85cd125e17fa106cfad02d6146c0ec8b01094e146c9c982111ace168c4838fc106b606149f1411b82360c8ca0d883881a3146c7d6820d18ca075402384a716da0bdc7d5939308ca238446f92010bb6176409e820f042e13bc2b785752176097c14384dd22b2099475d80d1063e0c744098da51af2381c2c78956850f146c223844b08fe177c2ee82bf058a0c74068896b0e62381a12fc13d041e15d44d9804700460c8c26e91591e7a2afc221825f05821b0418f86e90d4a0a7a12fc023027a083c2ba856f008e03441438119073e398412f4287872a0a1c12fc9650e66381a107c0471ca6135427b420d9f5a018c8d88b6d2726099c1348211041a3e14107825f02fe0d6c28d85a31ace3eac17b804708ca237c90084f70cbe19ac26a87050dd6111c225847f0bbe1774160872f063a1c34703425f81de011c82991590645043e087825f05463f5c24d82a1199d0c96171848d094a183c37284dd09aa419487086390c6a193c7fd42a3a7ba33e214ec5d10c2218dc1aa83250785097e087809f04be119483c84c5008a123486981911fae38542e385cf09360a741a9858f054649c21a9c51b1aa613f490e82d713210a762628191261e0b7428d81c106aa05ac0b8829d146241f40328d671b460aae91c82a39e920c52032c4a500c90a862c7835324e1097e7eb846520f2131470a85c70b9e12349ee804b008a146c16e90d30322369486f8e03094a4374524825b146205ac1aa81d320fa0196228844f2562008403285df0bc23e741bd83a1083a0dd212dc4d51f85053e02286111ffa1234252905521ba143c516802104d204cc33a410f821e096c0149357021e096c28d814f19a203646678cf9270607640b5908f1969053e087825b00524d5c04f810f04b6036428d814f16024e0c575414f809600a424d8ec321261d4c3aa8e230fe2219c1b782e703b6119428d903320b636945c88e07094a0a8c0ee86511a8635e40a7851304260eac12f84510afa15e403287231d3d097e328846509ea13bc7088fa30bf20cbc2ed8e5e84b74f9c24d8fbd18dd043e04f810f055630f402586030936146c12f802d05ae1c849d68829105a20c471187e90e9e1fdc05680af1eb648e492281db15622aac6508c510afe32742108651036e0db463181d703d2096a12fc6d108ca012c24d82d70e424eb4414882f1062388c72287f7015a48e492281db156232842bf8c9d11ae0f8c63184c509fa0694298413f89aa03c2087d3e7013e0a84014849b0096043c81981b91d86424c3a987570eaa076c711874f0fe2219c1b782e71c0e1084328832f0522486412f8276821f012c014849b0a3640cc0dc8acf21261d4c3ab87590eaa076c711874f1c8a1fc4433836f05ce2e447038b8b171e108432892452432380c2bf836d1af213f40f4825b049a075c1f184c509aa13740878531027e1b0c40987351c2e4d8a1f1c04708ca112c22380f128ce25d21b6c20106d90f862c084990ea61d543f387f12992213a05dc2f72776008405d43b38932160497a436d8b3a129432884650a26469c8a4857b09ea13bc70886f71f4617fc1d985f884b7089412d814100de456c4ac4353a6d61fc202fcc0d00be0d4c432836c877b19344cc436d877a03541b68de1092640321dec36d01aa0b749ea80d5077a4f4c68443bd85ae1c84434937286db06f48418de10c0606f406a849b05ba45dc050847b08fa11fc00d8019003a010c0c482bf03b60b9c1b69465009602b48bc876708b220ec1cdd14108a50db616b889686a7017c432835286c30b8c24990e7014e010c0e943539b1e017c1a983e119c90d4e4328d8f06a60d844db8de086c333941a98de11a5e012c0d5814721c608146ef434d89360d321a9c49b1f7a363a1a7cfbd19950d369388d8e857313ec9ff42058926) (ReplayFast.packedGroup 6 0x127430b802907b20b643ad875307622a94771883b1c462c8405682ef0cda19042d5882502223d942cb440599360fe604f83f3894a119452483e388ca122425289fd21ba111c88a801b14523e8a120c4a5218a327a03ec05f04820fe41f983e319ee01f4014849b27f2116475f8ccf1c9632d2082c1a7243101f63018029020a116475f8cb505b63c747718cfb06961b0c2cf84210ca2268439a921b202e01f44ff43e387f20fcc24d83e30c06101406c804b00520b6c77f8a6b154a3b8c3a984590d9a388c75f8da31c0a02b40b5822b11cd1016301802909120b6c77f8a6b154a44a4771875708b215fc2dd86c30ee23afc6a09115260606cc26291cb1aed0f8e24d840501b2012ca08802901160f8c22c8ebf1a36215c78e92191d86424c6d387530aa64852202c09f0c0600a4244840505b60af45528ee30afe161c36193031af510162328603005212242cf84210ca23dfc9b082db1dfe44a477187530b761b0c7118449135a1cd4590801d202e25021fcc3f3187a10141fc8c9d093632842c384b10fe23a8416b9386880b3274025941118dd0fe664e859f084219449b08f7f0096027c301840103220fe43508013221910062dc84890a92151436b8a4687f306fc63143f3993600a467a83f312d251da1f9c0290116012c3288dfd05b650443018eff154a3b8c6d087530afe1b0c2108e230e721cd45ac921b202e154c03e887d23850f8e014940487231a6c1c843c38dbe0632121c5f71f4e17e2120c24127ce40cc1218e931af233e46a18e1d1c05090e0148cff1c1248ec6bf804b03de1062120c24104861c6481983a18d1a380a1cfc6771c11090e121829d0a1a0e24495932318e90e26a2b8c730b0e31da14ec98f1945090e8198c75194a310c6548e930096315c0a3838884830904819857f1bfe122473881bf0a1a4c0c8af92510d06134427b8c9f005233e46a18e03016e012c2c383550832381c1a585570ca22822120d03304820b5464f4241993e33e40148aa4816f440464f405f80be02dc6014121848a3c9205bc0b700be36da05bc05f024202da0fec4a700c6460442d90190406090c14e419f848a3202090c46511be176490084a70a36027c0908223033e07f42468e1520f228c435a90dd041f1b3c232907909aa237c70a85dd0bbe48042d184f7124204b42158aa083fb0484111819f08ca237c2ea92010a3603848c0884905ce04f4107824103fa2c041e1420f9092088c90082110ade21ac6c38d5d13ee372a0fec20f048206441e1419f88ca48049ee93831fb203840b584e509762124332888e8243119490084e911be1754031851b0f1a07f41cf83a102421ed41738c7d1d16372c76191a92589048628d812105ce09043fb83c31076067c9628d2a8243216c0ed82410fe21fbc3aa87e702420ecc9bc8c80877f43747d143a1873e07f428d878d08ca480446f85db0bb21754253806316da027c78f83a10f6a082427a84ef05ce0efc1e183e31d8a48e21f1c59d083e0f8c40991590d2e25d435a43c38fe21fdc3aa883b1d864b1464143bf808e176423286530bba16741f1844922b21bdc4ba43a187421fc412043a19e3e1d5478d8ec31902317464185811bcd0e7e0fe851b0f1a1194900848b27063f642e684c50976487c78f8a890c96373459888090eba04820fec51b0f1a07f463e92871b9509069228dc883fb027c2328b6d03fa235c900848b11c23f642e6801b02e212ec497818b094e018c82381fd1512192c6e68ec5273e0da4782824115d90da627b85a106d21c9c3864359836206946a9429d808e29bc33f84f6829f29bc27b8515031104867618c7c816f017c05b812101be3944163814f1b96119470a85bb15e6088e2c78d86829f02dc06f92bc8243017c66d805f093602dc28d809f0242053c2328e1520f216ec2e385cf098a088c2528a4904aa0b1c246809f1b96431c41687971aba474c016801521ba09f412d834b1a4d09567288eb504aa08f40e3817109c628c4287857884bf43748ac42239b92160411185551ac1088e90791f2829f017c09080b729ca053c2328dc91c2a16ec163858115e6372a0a7c1bd091a4ac415b8b4482434f7405b410f85c2053a05bc121021e31f405b849b0b9a3f649c1848b0052146c3088dc9094a4f8c287921f0c62192c7458ec5243102de24d858118fa00a405b92190346088c6b040b798fa00a42c0849b016e535465f40b78052012c8ca93831fb202dc683410f821e048663e802926ae372a087c48b0c224ac46e4858109f63f642628c7d03720b541ac40bb83fa02ea068ce230241017e068805f021e219402f80d1021e0a7412f43759aa6038c5f94353976e038c5d54265894e09949c9425f9f5a0c7c12f8bb0853b017c068810f1e223eb414e80e31756003c5fd429d894e0bdc9c98265176e30b41f08ace81271274616809317e5043e087849b013e0a741a98fd7063e0e5425887f11e363a841ba4395872a2f321bac9e906e90e565fe8b9717e50d4e087809f053a338418f835280cb41f40324353893612c43f88ea11e360d4a1bacde71aa50db699984b10fe23c6c19281b7261e14cc3688c2c86a72fdc4f48c22864b2f7c5e9923317c10a76022851b2042265c14e835303a62a1c1924353840a0a76022899703220b8c810851b26660a7457a821b1fd2168c1508353177e)))) (q (q (ReplayFast.packedGroup 6 0x502c21587f10eaa45f46bc442ba2da380a202cdff1f5a101424d845b1ace5362202c45b041b19349c9835b05be0844632906f25a10536074806500be326c64f814d0c9a00bc24d845b18de44cc3f88f1b0fa210ec2dd820d193a0b7c31981b1279908367888203a7260d6c16f906f0c6505367d680e980be116c195806500be326c074849b005e116c2178c3d18de2abc64f808d0096163c05a9133226e45343f887ef03c205343e88e230872479426382e705de03b4a4440e9893630f40178aab155e44bc64e804b011a089422d842f095e125c1f285290fe21fbc038829b052a09b43e88e230e76080c72491e501d24f5c918420398a239bc6314065a806017e0328c0300ca36dc101820d080a017a210c2e11fed1016022809f06f10fe6090812c87873bfc3aa87f10eb620c475f8eb708b216ec8b8420380be08340328b6d0406027c1a88dca8407027c1fc8379003a2db42dc8e93004a0b9c63e813522e90096253848929be460442d80e10406092c11e80250a890de623284a70912112422385cf09a20d4a106c065041a017c66d83f9008a23846e584651c2a16ec749804b013e2cec6e494110abe0b5c6c3837920722bca1a9c465149216e428b420d80ca336c106805f00ca0f0c1a984650052027c6e588e10b9a3f6400c89ad09ae0e4483292971b9a236c6e443c380ca31f21a9cc7d09123a4c02586031b92349ca088e1d1b0e10846ae420d87f2017e032805f1b8d0196106806518190d1e2478aa5103215fc2c38be9068e304a132ce7308a105b653b81c9152e05b4609420d841a027c02f8065183e3edc61184651c2a16ec13283f30c060f0c61042659cd62fda106c09f00be019460f8405041a09945e3420d984608341a98bc71d26126c0718bd307e610aa1a9cba506a609945db43538c2e3eb41a9440580ca1014a45443d97ee2b8c612442ba4d200c421f9218880b027c032805f183e3a4c2028bb107e610ac21e843f9302308221ec03128ed10ae5ef8bd30b1251e2202c09f1d262ec42448603080a108601982d9154a3b8c2bf845e880b0fcc61091750ea6387c5ed905f17d90de60df83790b9e167c200437988ca12244d691151d62112426b801b2159097e1a98ba4841b3eb45e3407d933a309a032c07d10ca01920a7c35509ae1a22032c07d00be01940a783791bba339492d8f9b1bc2363c697820d0c9a1434102892b0192378a106c49d1aca4354a288760829f3774a098ce51f3605ac7cd8d8f044200b469782dd029e35940e282d70352240a0a7c04b093a064c86a80e70ec21d8c75080770e9e4f640814073808603549a2406580ca053c0398fb719f101ce0228f9700e6097c0b580451f2e3edc9be8fc106aa350c35381a9069624146bc4073808a3e5c039414fa7ba37fa032c065041a053a12fc045091a4962106c0451f2e1194749816b041a38542dd937d06aa180c12f8cf707870b5c821425f809650446a086a728a9083670a85bb008a3e5c66780451f2e12346d182d705ba434c8639283032214dc414414f80ca053c67a91a524721fbc71191071bf9019604f84a508ca29241f1820d044a119470a85cf0b8e12945249079008a123412f92b1284e185416e816b06aa28c4032425f88ca083483c84c51c2a171c2528a49091a33d46ba903704be34fa106c3f3029f3f5c6d040f78a1a06fc0c4801b01ee083422440ad9362327203ec05f013e01f40a780ac86e7129c9c9835b1fe23902084c5890211053e6ee814f16da129c115c64d1439053e7d68de101c6363a088c6df0c9e0632056c07d00be044406c8c87005202b4326814f19ce332c24781ad15c60dca0a7cc8701b202b46ee8d8f035a4aa40f388951bbd02b66728ddd1bc2012c24d802907b20b643a98aa51b1e388c2c980ad02de378c0ed822b1aca19444488f0b02d5044602f807d1bba053c0884373878633aa0b6c8950171053e326889501724fb46f1411199ca3774643816d1bc234bc301804b0936089401483d905b21d6c3a9875d07623b8c552883b1c462c8405682ef03b619b432085ab104a04441b98ddf1c3a161c2a985571aca378c19a850d037e4944328814f10fd0dce2a78f1d0b2d05b6025849b1bba321c6f083d902da1d4c6ef8e2323e602b46b281db23e905b6252859b0a0e180c0e4804b0936089401493f907b20b6422c875b0ea60ec47718aa51076388c2dd86c3164202b4758931b0a920b9c0ed866d09b6134c23f8f150af2190473a84f50baa0b1401084de81f3327432b8c6280fb01f402f809f02da10141b9402580c6134407c84f7004a1104900437386e610845b683511f5a4e4c0ed8e9307423f046d28e811a8510865b68351193d107e32885990833397c4094405880a05b2203d20108b24e1486b4405813e10142038fad094e2db42dc91850c02119446f85db240212249c98615027a45a427b84d1135a16ec2ef85dd05b23bfc3ad88310c421b0c2a1907f0b4d101e7d680e318dd101604f837396da0f8a0b6ce7d01c63eb46d041358eb61d5441d87f1258a12148b7407d80be01f404f83f31cfa04d41fc8cf4826b027c1f98405013e106406c84190096127401484a50a9e11942038a4907b20b643a98aa51c4615fc2c980ad02de38040ed822d045635d43288513112223a42bc8373073204d40b644198a9e0894203c6030096) (ReplayFast.packedGroup 6 0x516410e406581d2017c032849b1a4e31f422d91df21b10196074804d0936003c02f802f08b61f240328dcd22de09143f8819f1abe1d540d0918880cb167c36f93592635013644a800f80ca003c074805f01da3c3c6e3813b08b610d408c88cd009a47ec3f887ef0fa2388c812814b030634a410691071a29052e22d802f0fa210ec21a804d027610bc1158cc9029632fa0c1c04303823994050847d1fd9046622d81190276361c0fb818319b507de09d81f7005e116c21a842f22661fc43e8843b1aba052e78d858f09fa50840cc91230c0e1492076c0e91b8e019400780e900be116c07688cd093647ec3f887d1204a09b40a582410419052e02f80e9001e019407688cd04da26dc0a5426d88b600bc24d91fb0fe21f4421d85bb204a09b46948d15024237343258e3c84db22ac0a5c35908b600bc24d91fb0fe21f4421d85bb09260b8430882a70c72357c36187f481db0194074805f01da116c08ccd87016a349a076c065001e03a402193eb267a4b041ac84fd092612a4170888d0a1e027c7f48dcd16da09fa032c0ed00ca03a402f84350296013408c805f086a0bec6e9422b8456357c57c8afb225d08ae0258435009a116ca658b3f168218146e9414b80ca089400780e900be00bc22d842f0936080c914820d011a012c1158241204a1f3c3ec87d31c460ce43a887f31c92479484691c722da0a041f5814b028a2d0472b42419a522b7456c912e8457126c22d94cb0d3a34a2106ccdf23ae32ba101c0c7094e4f2c424406581d2017c032815283ef127466d4153a806372a032c00f01d2017c017845b086a46dc24d82e118b64d448c6400f81d2003c02f8c7d1b8e116c6c3849b22a5013624e84992275003e074805f001e31f422d8dc703724624a3e8dc8801f03a42a780650156003c112805f08b603b463e80550b5e06e48c4882120ce2ce469387530cf2131c24d8e6f1c3e35748ce86090c161d1c40787770f0e054c004804d237a401c1d281f682a713f48c487570fa61d3c3a98e1f08b63bbc8f4829b02a503b60748dc680cb003c074805f044a336c22d8c7d00aa371c2d781b916720c12007c0e900be0194112813b08b610d40078dd1190614945a38b431ba606e481d400f8406337461b800f19bd019602f80e908b60194a018dd1228a320a032c0e900be089421a80fb1cde01946e88c830a4a2d1c5a194cd1ac103a6076886501da03a41b9820c82571b7c22d854d0afe47ec459812a841b017c076820d0456038c64f845b1c064ad43f88755035a4622115d4031f5a3692106c05f0456083407680e304da4e4c1088d13048109b60718c9e845703b40748f07041a089402f822b18d2327c120d1890eaa1fc422d916e845703b4071820d81da017c95d94031b4903b6074805f01da09b4115820d04820b8c851845b19ee1b4c95a85bb0fe21fcc9f480770e9e10148458009028e4f0a202c435197a19340644241a296333a106c0ed05ba017c07480ed04da08ac8518241041a09040a3845b080a4ad43f887f300ee1d3c84580092785101622d8e391a05083665d820d1971090616e8405199d08ae13680ed01d2017c22d809f0096090417190a30456505c6a081470a5108ae17190a3229608ac025849d011a116c2178071095d08ae21a8ad70c9a08ac064905d1a41101624881cb22ed09b6074889500be1014136442ba77a33e2202c0e9112a090602f80e901da500c16e90a31f363f0429440ed80be3f7407680e900be090421a864d017232841f2c64d27d9090602f9403193d03b602f845b0656019412080e981d22194076420d8b821b4a0c1c49d005e116c8ab81db240a39240a08761221e3cc2076c0ed01d2017c04f8183041a126c017845b04da10141f282e3092600bc22d9083032206f4215858109f6484459285bb054e32b2215ccb90ee6331a202c02f08b644e41f2c3e50c9a1ff21f2d16d2266334a153c42f23f60e3c3f8420d84da08341534399998a0e3e78d84fd1d92448a153c64d005e126c22d82a70ffa44ca153c87b052909b6a018cf8841b116ca00802f09363de48c6418381da03a402f820d04da017c017845b0306193415387fd25650a9e1538d1b005e127422d938a854f26dc6a994cb1b45060e0c1804b08b60a9ca1092b3282e36043f887f30fa21d3c1c780b51a990e3e0218f2e854f060c5938b29225e36ba14ac4a5029909b602f80e901da0a540c1845b25ee00bc22d843b0b76513422d802f04d90a5602f80e901da083422d92f708b600bc21d85bb0306513422d8da5284244dc0ed91571af109b67ea8438841b080c06a802f08b60b74039883f087251a47ea420388b620fc7214183893a0234017845b085e45bc96c918d06421fc428f8ea1287e4caa076c05f01da03a208cc5c1064103b608c940301da33d20a6c4930c1e38f495f888c81db126c076412589f22232076c04b011a00bc22d842f231a12bc19083e50a521fbc03885bb05360a541368e230e7612e4092944d173603b46d54119a8060354a348cff05ba00bc22d8073107e35248e6843881d303a4032805f013e0534202842b0c9a116c2d784350936454ca46820d0172080c32682f727260d6c9dd82df13a231240bf8183003a0a9c1948399083a0e3c08c8d208407116c24d91531aa6068c83385bb040510ae202845b0936454c6d2845b2576)) (q (ReplayFast.packedGroup 6 0xd745d54023801e000c032805f004602ec0508865033a3eea0d0c35917f2065c5f7419d983e10bc9cb8bec8177019401182dd10ca000c007809f0c22124c1b080ed003a265c0c8819d017603a40078fe91849067632780f1950e0a52076d049063249ca074c4f9259902ee5fc8bef179230ac038c40f076d008e0018065001e017c0118071014310d42178bed17ee48244fb8c1e80e3008c27882df18ca075403882d523d901c616f8c6509520bdc1ad93bb13a2385c01080c3042e08541d6906f0cc601c401a843c80e3193c20e94870c6617bc1944023804601c47f28bb680e300d43a08c2917fa126c8b5402398ca07540118bed06562ecc5d294211755008e16f843509520bdc1ad93bb13a2008c010801d0186085c10a83ad0cc601c45d480e91caa0c8a038d34b2311000e00180651f36017c00780650006028403880ed09e203b405d8435224e482205dc1bf0a1a41ac21a80bb184903b64d180ec8143000c0328f9b0141033e0d08bec8143003c02f80730141030616b8f32814301c40018065001e017c05084f100be003c032800300e202840608bf3185a06849e48fad0ea621445e640c180060894032800f05be5234060800f01e22fb2060c1c917da193416a81a1127102860508bb7091e03040888bb8818310d405d40a1865652346114071800601947cd807081271294132407180be01c40078073a24e2ec2038c00f18462254001c07100060194007805f012603040de807318520b5c2e080d505ba02840538019003a11ec23f9307218e0afc22c882905ce114c3f4811e80e7028c06782dd00e6067427d86d1085e06940db8470834b180c27d8bbb0e4219c4414419d84a62f7a067cc2d05ba13ec2c081bd01aa01cc05080a717c2006c00c847b08fa06dc592935b0312116440081db08a21f9c14340c18182309c5f78c29093210bc43282dd179201cc0f78bdd033a180c80440c181821b44217886505ba01cc0a980cf034a2ef45f8808d1f11033e16e807302a62194067820117a20fb45f842018da211d496d8bde818330b45f9858110ca0b745e680731dba2f82049c06500e2035404981bd04023c1400d8fd28127003c001805f00ca01c460f809301821b4416e807302a62fb40d2c603085e13f4990882910021abc30d40c185ba01cc0604153834a06dc5e840cfa95a2ef2060c49b085e4e5c34e8bd0812710d49048bf30ee650045f0407180060194007805f019e01c4060815301262ed41dc858109e247ac5db4153a8160192049c435224e4824195407180be003c0328003019e10bc060815300e2449c91d80931799054e02f800f00ca000c06780c1085e054c038cbb717522ed404780711f11054e001800f00be449ca4740cf9766449c61440c1819e030409540cf819e04ae21a80ed2412449c278400380ca000c07ac0d528d102ee32680b88007017c0078065000602ec278806505be0194001864d05aa232a05dc0ed017603d4a46812a81eb2ec48bf832a80070194007805f01ea13c4001805f001e019407a8c1f0372054c02f41f7886a22049db900517c5054e8c487550fe249149c0400380be003c032800301ea13c460f8e6f153646243aa87f106de10d45ed8c250542129484084cd0b3a16ec8d382d505be0f9a001c00f17da017c0078065019e000c09584f1001e01c402f8065019e000c09580cf23121d4c9c08851178d04ae5f6807106562ecc5d292db1769000e0078bed00be003c03280f5000613c403280cf044a03c602f800f17b604a45e34003801e01c402f806501ea13c402f8055093611642528a4900ca033c112800f013e307c5e38a850c9a0b5427e8fe9233a000c61286090c160b7c0ed859d02a2131421b812b01e2093413f8523126e11f43134151a3121d6472290031d1e14c2095c459094a292407d84c5086e132c26380f10e8e09fc3bb897502a21bdc25a891281eb033c076c32b176103a65d98773174d01c60d290ec80cb300c007c0e900be003c0a9404d894a141c27784c301ea15dc10f8578801f003c074805f005e116c21a848f009a126c03280ed1b9a03248c684c5025601c42b3862920a101c6007806501d2017c02680ed00e204ae22d802f093610d46e680c9231a131419085bb091e072c312812b0c52272c4da8ec7003a12dc0c1cc0522bd04ae0e5812a8297115c2f2845081db03a4007806500be013424d80ed03ee019402f800f093603b436f848f20a201c6038804d0436003c03280e901be396402f802f08b613940b58dc9030645344438cbf03be3322076c6df005e116c0e5859f01d904ae1708b3480e304ac038800f091e013403284a7084a017c074849b086a3734064845b005e4634262814b09ca05ac2d38dc909da1bc448f414b891e072c06389cb0c52152c9f98f1713661ab2038c0e9009a017c007806500e2192c24d814b03ef131491787d30fe647ec0c1c4ed1b91052e36f848f005e116c71e85bb08761f4c3f991fb0afe4b8c2a1412b80ca508c0074071801e4b1c032c0e9009a003c02f80650936116c217814b095e04ac6258c37011a012c038414b8936116c07d84af0fde388c0958c81186e47cc9c78e488257116c017811985aa4d32076d3590a8d0196074804d001e017c03280e101da03a424d800f00be192c0958c7c81db212403184a7086a373405c86ad027a) (q (ReplayFast.packedGroup 6 0x38d487a864b04c601240298051070e234c46588a311220abc0864201832e000c24d802f059e479c3aa87f109620696032800309360b3c8f387550fe212c42bf875b10763b3422c88df0baa48045b68035060200bc30b862d281213d460f82e71ed22044323830f184a1bbc201864b1eb1067654d9188832f00bc001916f0fe21d5493f8bb082ef0a6477c412b89264f02080c48f0c220b8479680b50ace12da05ac61127c1024e30b862d00eb517409b402f812604ac00780b50592116c8b787f30e9e1fdc76687f10f2a00bc24d918d15221844170876d21460a6478c831300ea002c13a8101081a32f2049c12b001e02d4049845b22de1fdc766802f0936463426283210b762a4414c82c924ee0c4c61a840d0ede3112095c0b502ee04aa0c2d311046505de30b862d09360c842dd8137894e2db4247861105c204da091c2991e32048c03a412b894e2db424d83210b7602d424786170c5a04ac1638611026f18e47588a168257116c8b787f30e9e1fdc76687f10f2a1e04017849b231a024c067c00f06020a6418482e72302033c07040b5801e0b2405a800f152233d4007849b08b600bc8c6916f0fee3b3454880b501260c04266812b026e0b8462d8cb4826f4cdc61a412b88b6003c017849b231a133454880b5012604ac9148cb482572a4461e411d8816493a066c4a72302216c07082e1111a3fc436d40b588b6003c8b787f71d9a126c19085bb019a047425386110256124c170888d1c7a18e409b80b510b6061436d4137894e192c373412b86020384145411d88b600bc0078093093646348b787f10f021e543fb8ecd0fe61d3c067c4c500c6129c14c8f1900ea0c4c184800b0012050417382752032460442d9047068a04041e283af018e076c08e8177188d033622d800f005e03348b787f30e9e1fdc76687f10f2a1e0424d8063053249dc78c83130612002c00482e704ea27b442d83c5075e4db46a940cd88b645bc3fb8ecd00c608ba05ac2e71dc9028662884cd1935024e007802f08b60a1203ec68f0d22191a039c2111091008e24e802280cb0a8c03e402389322f2a001c09f00be003c0328003004602840398491038a0b7486980a7003a2fdc05a809318460b5c2e093bd2702162457940938a1a12440e290d30036451c16e8bf70032428c21a84a525623cfc09982bb1846033c2cc911b22ba3c9c36e84ef0126115c2f580cc819f30945ed85c10f8d03362cc911b0ca23c9c19484ef0e3e15da05ac50d086a2254495904906320324612407380be003c06680650006008c0508bf700e614341b982df125603640958197176a2ee41c481e70de23c9406787f7032202d43ff8e6d026e0f2446741978256126c0d691890eb21e3c3a98e23067630bc2c481e7034904ae5d2833b179d0336011800f00be2254039c073184502d60d681a9174d028602f800f00ca000c01180a1016a03345f640cf9e4a3ce476040cd90ca0b7485180cd17ed01c60cb8070819b2f1c5ed8565184102d604f805f001e0194001802301422fb425280b517ee219416e90a3032e1294248850704322f6c0738c23094a141c16b85c115e61f1c507857f184a131402680bb8a861b7455f40b58a0e2232050c05f001e01940018023014204ac44a82df0936086c06c80b517522eac5da8ba5032e14040ef8589033a46fc45688a7046e14fc1e588b0816b033c8c487530176033405a8bf0834b19340d240cd886a490c306832a81772efc6a9885117f5028602f800f00ca000c01180a1015610bc1b9825f0176022c6a98bfd17f6126c301850120b2292a05ac589093600d406792188143008c03282f727be019400791811846038c0664023801e307c050802300060194007805f10ca2fdc10080b50936046c938836d0fe2133478d83248237010c07781c121a611f48aa909d21fd02d6100809f00be003c0328003004602845fb811b016a10d45ed84cd2412163c15540b5816a4ef45f0411b97ee21940d880ef0382414c8ab81db0936087c16e8043015211ec21a84591492046c262842d043a482461286d10ca225b210fc58f22661fc43fc8f1b0fa21e4411a81411e62131418a8439179a00044cd420180be003c0328003004602845fb886505c6538c76a8200843b0dbc7a48b3084030b8ca7184930c224ac424d858f043e080410e8bba843f2f7c10ec64d00721334128421583b6287a106c8ab0926184476a8bd3256213349878bfa8143003c60f8003001e028402f420181a225f20d2c0b1046e0b9c201832c81432fdc9808bb08047003c001806500be008c21781a501422fbc6148c27011e140443690f6814302844328af5266610bc100820d011a43dc1ca420d977a27dc5e64201977e2ff404690f6834b028416e8865034210bc3088c1f0936124c9998af5034a08045de808d077a50e2100c4932666069457a864d011e126c4cc92e6834b2bd45df8d5317f61934428863710023d52050c1a103aa02840cec0d90436224c12b8bfb17e207745e540a18342028417b80ab0342097c0ce80bb17f10676055825f033a02ee1ba80e3248630b2050c35b074602ec0508bf9034a2fba050c3a30142203417b819d2666116417b849b034a213c5f841a5a702490c278419d97562fec1f09188817702843f880bb17f24ad461340bba666126c25640a18eaa1e048c48ba9176a) (ReplayFast.packedGroup 6 0x18b41808b6d094e0d4446f8e41093617648ec8e27142e410494b86390bce178c21280e91916323c14c8587081a1bc44b888bf0d262692074c0031dfe1d6c3aa8ecd0fe212c4a5d800300be03c444040cf8c22033c24d80a7187231042e6929705320b2477c8c44819f18441808b6d094e0d44720849b1c4e476494b88e5191605dc6474093805e18b4001805f07e622548ff8050805f00bc049800300be327c24d82cb1dfe1d543f884b11bfe160470140a7805222e2049c02f0006017c316809308b203a40538fd9098a4e0c0678c411866258c61f40cf9fb21314470802727060b5477f875b0eae1d543cd87710fe248e47868cb705322e32053c8e100320e442e68eb109163f649c186110c5a129c05385390c72192c1638425019d03c6206927c819f480425d892f0c22129c82a862d014e13140788c9b09f24804253800300be0c0415a92390fe23c6c067852c81e33bfc3aa87f112d248e2074c003190e024c07482d51dfd03a63aa87f1016b48e40018ddd0b021832049c61101261734758800300be02d424d8fd9098a4e0c0748c41186605f461f40e989361194470801907223f64262848b0b9a4e0c001805f094e48040539055097624bc29c86390c960b1c21280e9194e05dc65140e989f24804253800300be0c0415a84ab019f3a2c1e8836929bd02d647080270509029e341848b094e480482a86b509762bfc28c40938006126c0498c391912322c8b787f10fee1fcc3c087951d9a1d3c2c0800300be0c04713802d0532033c77d930f079a52c2049c029023100be316802f0006017c64f82cb0006017c1808cf91bfe50240dc829905ce495a028c93b27ca3232017c49b094a00bc22c8a490006017c180809327c623849c185cd1fb2143c28985110032075c7458eb10cea1144341867d001e15ac2b8864b12ca32840288cfa8127000c6438ce5011f000c02f830100a32174a04402f8006017c180808f01c200bc25293e308ca4e0c2898b01039e227a017c00300be0c040708e27005e12bc3f887551dfe01cc61c402f8006017c017864b00a1023e308808f094a144c82a8e6f0006017c18093bf1c4e42d2047c611094a000c02f8301005e192c02893e308ca23849c185cd1fb2122c287801903ae3a2c0a5889f0ae6036c42d84e30d16487c31c82b1118101461808e27095e1fc43aa8eff1912317c2368c8e805f000c02f8301001e389c25787f10eaa3bfc643400f8c2212949f193831fb214e4287921e8007003c001802f00a22a0437e402f805e000c180813b001e2f1a028c02f1846003e007802f00a1015690181dd022d014622d8a91060204ec215402f805e015402880030602023c06f8e59086a184417081011e5a159c5418ae1096e19747c3835508520b244a5408f894e2db4017809300a901460748055005e072c00183010936124c21a861105c2019c842927913963b1c013801d0586211c1fb82ff25260ddc0288183098a463422c84df08a901461618ae1096e1afa017c02f183e02d40018055005e03c40289333024a48e43fb8ecd0602037c017849305c23cb4053884703a60b9c942820c80a3015400180b501e248a402884590602124c017861105c2019c1c8808f037a4214763801d0586211c1d4929308a6115424084e90312076c0ab87ef1c461f9c87a83b31795023e17086112452014424d8493005e055c3f88f1b011e00bc0a992a327661b0c9f881f6811f2bd45ef8bf102a6023c3db4157805e185c3169239248a4edc5ef864b04fe0b2497c4051893600bc21784af0fe21fdc3f787d11d9a388c8128a6117be2eec53284fb011a0bb477b867121ea13fc000805300a218240f9918d0996131c32c82c925121eea078c003016a00bc074933324721fdc7668301005e0334173928517ed03a61018054816b1294001805501e202d401780e9024b0c0406f902e816b03c42528055005e02d4074cc1f005e0c7c76a92390fe23c6c5ed812526b502d60178c1f005e03c418f8055258206845b68493094a183c001849b0c2e18b421792390fe21fdc3fc8ecd0f2202d422c920117ee2fb4277811d096a0b1c1c740b5805e03c418f92390fe23c6c02a92c10342126c02a84930c2203a429786c3016a00ec5c2406785c2019a078c055005e185c3168c1f24522f6c26681b7043a309432580f0821b0c7c60f405580aa00bc0ab810d1756065c08684f122dd065e00187f90f2222545da85890eea4c2c5d2823f175104360ab8055000600bc21a8895021a3d1c3068bf707fa2f1a086c157112a184401a800309362db42538e41021a22e20abc02f1762126c02a8035005e2fdca408c1e80ab00bc5d8805500063d1c0ab8895006a123c01784350c1a2f1c16782ed154a479c123857f0ea6309490986df26062fb20abc0031e8e000c5b6805527be129c24d86111c82043601786170c5a10d430691d9290a2a2a033c6110042019c1619089257101560cb84f1093600d4017810d153648640328003034a00bc086819d0eb239143a98e1f1c461d6c7668a9b00aa08942a782cf178e2f6c60f8a8505da38d487a84cd04c64a240ab41a5805e043424d8035153648640d28196821b000c180820101b6126c01782cf23ce1d543f884b100ca00d424d8225005e39bc57b810d183e2044612410d859e479c3a98e2301f601545e38a8505da))))) (q (q (q (ReplayFast.packedGroup 6 0xb34033408f811e03a4017408f81d2023c8db8507094a124424386010006363c016800f0006017c16684910a0e4cdc3d38ecd1d4201dc3fb861f270e48e43618de30afe446c2a181c5039a13146b28d2f04424262074c08f019a01142328491089216ec001805f001e0c041f9833311a20b1c8538aca819b011448086f2811f023c017808f094a01142468465088e112452485c70b9e033405e85bb0006017c007830101d2180c08082c70c3a20a47118fcf19e90406468825481d31234022800300be003c9978829105a388c3b887971f9e2b2c14c91591fbe32d2066c04508ca123422485c7094a2924223808f0006017c00783010c2e037c03c8e511cd202f42a091591462074c830844f2562177415b83ba811f023c8db80630006017c00782cd0532033c1a680cd0fee404c4f640cf80063772066c00300be0a6400782cd0936180c1a687f71d9a0c34173885b03b6363c22e8d64811f46dc03c8b6d094a011424686cf08ca112409f83be80eb003c001805f040e12c2028c09100ea014400d800300be003c16983b10b76058c3aa87f124721d4c7118fcf08ca1d5c3b8875b10761e6c76680291e1a0e0c14c83c3222a32d42628b8c80eb014400d800300be003c0b187531c463f3c23284a5149200a456583e326ae33d2028c08f0036119446f85d5001e000c02f81630eaa1fc43ad883b1062185c180849b0c0601d48e092390c820b9c361857f0dde1c2c8c0885b025a0384124805080eb04d40b14051a19a194a00dc00300be003c180801b01c20b3425082cd23020b9c028916f08b2237c2ea92c500cf20f43d78ee48037003c001805f059a1284001801b190e00b403184a7001e180c24d800300be0b3454c93e51dc629a42bf84590d860b9c900806710b6406409e900f0a8d006e00d802f801e000c02f82cd0941006e0018ddd0006321c03184a70006017c53494dd0006017c14c802d001e0b349d686030936185c180808b02c62a649f28ee30ea61164293851d00ce237c8e1812d0bce21ca00cc6110841003e007802f1845003e03a802f001e0064001805f060250540018bc3112a3044001805f05da127430882e10eda304c2c3846f17d24a0c0e282c9081a006c37681db22390066316802f00ea003c001805f178e0bb406688950936184424788e108ca17347ec8019004e26b494b8eb109ae0e4433a86d90c720b1c001805f019e03a43ce8bb881d3520c55240cf976a257461740cd912a000c5e18c110006017c5d683fd17ea00cc16588e3068e304c5eb864b02d9003e00793dd00ea18b4017800f019a000c02f8bc314ea29c46078c11011a0bb41fe9245156a2fd43f887f70fde2fa43ca8ecd1c4606f48e88e3524f207cc0f8800b0002003402982c925122f5c8618745069606dc8ed86091016170c98f40cd819a124c30892b1021d003e0178075001e000c02f80cf17922ecc0329472819f00bc007849b0006017c01782a315162ec2007c0cd08ca1294470801908a213bc0c58fd9270624bc245861127c6003c2b8864b019e309203ac02f184603a49ee80e90c5a04042538b6d00e9040601780e90006040460882e104062fd40908c130006304460785810b46000c02f864b05922772080c0030202225460741018006017c8db849b17ea49c43fc87910fee3b342c782c9023903a6017862d184603345b6835101d20332078c61109160b0c31c801d243e5112074c4a727c6184424580630006017c180846527063f649008171125e12ec90f89b30a72030c325939f184a033c0328368819f4ac42b58e8b03ae2592066c003181902d6001805f060203842d18d67117502a67268732814f0f046ef409385ce213a033c003011e321a028c7ad0fed00be01780510006017c5ea8cf8805f0144017862d0006019c3798de080cf0144017800300be0c0403383410d9e119470a848d00c6129c5b6862d0086111c2da825b017a1ad41d0820e80cf000c6f08051805e18b4049800300be0c041708c5b00ce4f7444a82e10c221db4249829900a232c46748ceb06960b2420686f10b0e0c4c3d387ab0f2a1fac00291090e39019e001805f06020b8462d93dd00ce0a64053805119cd029e24982e10c222f546588ce928ca3c8c9328ceb0d864fc2033c00300be0c0417093dd00ce124c30884a52562223409984f90a1e09fc516801d015206440534093805e18b45b684a7111a024c8ec8136812700bc31693dd0406129c4468b6d09260b8406780f108b2480425e827f01d2024c76687f70169024e001805f06020334173809281e34f740018ddd019e03a400193dd0936017c25787f71d9a1fc478d82030602033417383111cb603c4325840b1b2d03c69ee8203094e223427c8b6d09260b843088e3d0c6e172c2e286c31ace2bfc6a8852e81d3000c14c805e819f4f74253888d09f22db424982e10c22000c95891b70a1e354413f80a79bba3fa46f14093a9c20c42017c00300be2f540174051859249d2017c00300be00bc04980cf0936014422c8cf911be175464f84a716da000c02f849b0c5a0c041658eff0eb620ec6f08e930b720de48c2801d0c023e7c012405186020144053846518863d3c17288df13a60a642f3898a819f024c017862d0006017c06780e9187a126c308800300be33942e6929719ee2a3c67d40e988b2123c308800300be) (ReplayFast.packedGroup 6 0x164c70080331dc6176c32886c3083101d6033800300f2003c64d4067a50e019a039c49b1251019e16b800300f2003c00e92390fe23a8499640418036185c0018e2f2166010424d8051119a12c4096819f000638bc46689868083126c0204065804a445a020c0031c5e42cc00d80411b1231fc99d82268083180c001846711be175471790b300ba088c91c87f10fee1d5441d864305ce43944f681db22ea31ac22e8c5c8037000c180801b00820194180801b0c2e000c2338e1500be16ec09688d90d55019606e830680bf000c23390791c2a017405285dd1dd21f2c9ba40418936006c30b830100a204b446c8a8b0036185c1808051025a000c859804118e2048465140518006119c46f90bd00ba179c0284041859a000c85993a10602119c46f90bd0c2e01749d68af3025a16ec2f3804080a31774020c3cf1dd1006e001830100f2003c01180dd0936006a012c21705fa216a011c0030082119c2528079001e017422884f51dce3fd47d891b5073a05942f39241051204541098c651145006e166800300f2003c00d801d250e3684001804108ce01e4007801b003a4a1c01181a7252a07ec69f40238006017404b875b0eb23b343c78ed10816061200ed4cf1935006e545800300f2003c64d862f0961003e233805d094a11442778ee70722123470a90790b621a1c86e86748007003c001801b1819003e24d80230122000c02f8301003a036c028800f05a6185c012848908ca3a4c03d8b05132616ec88a844909ae009c04a82e506aa1d6c462883104dd0096007801b00ca01ec25291750006017c176800f0ea61d547118a0321ea13e410a401d8936014403380230122006c001805f0602003c30b8063094e2db40398065011e04b404d814b1d2616e45378379051a0074586802505ce01d2039c00300be008c03380910602502417380750366008c039819116da129c2bf801b01523b2c283919f230a13bc53186128153006c60f40738036068c0da937e80cf15fc03384a900f2008c048800300be0c04070801b001e2db48c08849080e01cc173857309de01d40c88be5091250d48c240758006017c00782d30e5a025c22c875b11be20ec08f40518936000c02f8a8b004501163fb87ef1076024a011c04500a2008c00d8bb0804701d400d800300be0c040078617004615fc03381cb011e04b404d865326fa2a1c200408f8036161c610402380f6006c011800300be003c25887f70fde20ec04780939c4602fa047c7f11d42006c007800300be2a34168808e80eb006c032801b0046000c02f8301001e185c25887f70fde20ec711807b00ea309c1b28fee80a3011400d8051176101ee00d8bc680a31234252800f00a201ec28381cb0b3643ac7558ef1090e3ad426b84d10d861804163861f10621fdc0498a6d0b66385422c916e8127006c001805f001e0ccc38a8a5e80f7006c03d8c1e811f4e1c31d407b8036000c02f800f178e2a04953405180f20fcc001805f0602037c72882c7001e119470a85bb00a22bca033c01b087d014600d810c808b119446f8b6d094e006c007800300be0c0430b804500a2296c5da849b063604b42ee8067176612242dc89ad222a121c26b8f3c80cf237c2ea800f248a16043fb87ef10761f9c04992c480a30334074404580362ec490084a700c60114246807b1c2a41e42da90dd146100bea638cce8037003c001805f00a200bc080802f0036119446f84a7011e0144001805f0602003c30b8067015232742c3812d0136177488a89ad09ae0d4a054c02f0036019c244846511be176490084e916da129c028808f0936000c02f800f060212c43fb87ef1d9a20ec3f380a9285e0b9c8c0885b29be03840ed824b047a158c27c8501230a151454e84d11e4d02a6749846511be17545b6800300be0c040078ab906f216e4962801d05ce0092033c02f00a2045c067802f0036119446f85d500ce0b9c08b800300be0c040078617011e48040878707025a179c2538063016a39349238303001e000c02f802f011e126c25887f710761fc4750801b08ca237c30b83010e0e04b42f185d5094e018c924932b258a1bbc36182e7015102d6001805f005e023c14c80b4822f00bc04780511939043e017808f00a2003c001805f0602185c32989690b42139c0968a430de23272067c581193500be08780cf005d043e067808f0006017c00783010c2e119470a85bb0b9e045c749849b021e04640e58eb5058e04742bf8587025a026c329840114ae429c566411d8006017c00784b10fe21fdc75087951d9a188c14c91fc8233043c022800300be0c0400780df1ca21e84163821b029e2bcc2c487b923ba346a08bc465019e023c08b8e150b76000c02f800f023233d45bd9364823341e42628e150b76003c2c08554822f38542dd810f8006017c401800e819f129c0678491001e043c06394631e2e460420382b31366121a087c10f0006023c02f8ddf1b1e4ce4259410f819a033e001810f011e126c06780c7022e3772067c08f0006017c0078d6709621fc42fa80ce822f21240ed8003001e0a7c6ef410f811e03a624680450006017c180800f0c2e018c2538b6d0f1a119448084511ace385483c84bb041e1ad47d1408f811e03a4028800300be003c080c925187903a6047801b08ca000c02f83012812237c17385d500cf000c02f800f258a)) (q (ReplayFast.packedGroup 6 0x360c58b92a71b21017e24e807b0b1212c400380030fde1274034804528a6017a039c0230136006c0398dc917061bf2039c49d0156000c02c80071b76364c16b80bb0816379402e846905da01cc88e85d503b626ac22a850d038a29bc0c4409b800601d400dc023000e000c00d890b013601640528c35186e41ec29040a58046006c04d80a50c06033405f84b2819b000c02c8c6b153e1bf2052cab70dfa320204dc09b014a006c2c480c18c0648e405fc7f11d420302054c5db05e60a3a052cc6f014a326c00d80030552094c2048c50814b008c00d82d70b82000c5588301030e10bc30190c7105203e404cc4690112057c15480d7037e05a404c92e50bb652a204dc0231939017e0018f91000e3e3c72c8d591db62142028c0030602026a020c0071bbd008e020802300a2017c05280a90b1e170435540a9814a01040118051027614ea052c05f0082008c99d8dc7288648e202fc0410046014409d800300b2029402f80bf199e1294001846900ba02a205fc02f163e4a9a02fc00300b23682028c00300a2017c05ac0c50035017e0018059009a017c05a80bb8936463a05ac0070006332c02e84a508d202a624e845309621754926877a814b000c04ec0591b0d026e02c806680f7001c00180591b1d0106001804100eb034c01e834280a3001c6ee404d800e3baa020c01b0082008c21780030602061c00e8c9b00ba12940998c6f247227dc3f88c630fa2070c05090f88083006c011800301ae001c7f2845926ce129405084e10b82497447785dd11e1008e011804100a2124403c8507000601d409d805d094a04cc03d809701360b5c2e0855115e613142bf8593017a3cfc0268543224a33ea04dc00305ae4ef4039845907a9025e667808f963e1bf203dc0791b0e000c16b805d094a04cc30184910a0e17049de80c115e61164416857f0b2611443e98dcd09de43e426280ba80eb001c00184a5018a11a492e85d500be0b5c0338ce500e7126c176877b107a20ec3d787690fee0c3c44d90f480cf001c6c7405f800e36da028c041003604ec61e855b18f901060019173000638bc02e84a50266008c03c801b18de11a41548b7324ba13bc27a85db0082070c88b8c3d18c60b5c2e0807115e632842bf8651083e1cf436b86dd0bbe090a020c6030b82314416b80c103520d2c3e38af3105a20bc65087710f2e1f0c20f88430d8608c2011c003000e007c02e84a502660c040c3859b1f22035c283849b08d20aa4716925d0baa176ca5484150416452478a86ef0d7a0ffc19382c7058a180465092fd270d006e0038c86801f07741f4400780ce003c0018007091247bc915892709a2135c233805d0722016452a807900360f8c79e858b00be04b438384290b4e1c3c80b8e89255a152404e82c08037000c02c80790981003e0018007091247bc91590d1124e035c0078003091248ac2dd91ef098a3d4400d8c750d52347a00dc003091248ac2dd82f918dd003e0038003091247bc915892701ae119c02e83910d66003c38c802300360e82011c4230005003e0018007091247bc915892701ae119c02e839121a21acc64f800f015a006e25289fc801f000c1549391028212248f7846700ba48ac26883910d663e8c2dd8e2f15e648e416387f70ff220ec3c883e30c2a1f2c9ba85d50bba4b1417382c106520eac20187b90471001e0019077000e008c020800f003638246d5807300a20fe2039c023001e0104003801b011e37446d58e0919fe0374a15805f1c4604b43f78f24800f000c83b8073000e008c020800f003636bc24d8d8d0cee2a2a039c073000f000c03a907700460104007801b0006119c6d78c751b1a19dc859805f2472001c12c8cd480eb000c83b800f0082008c00d800300ea42cc02883f9195101d600780230b1e010404780dd00be133c096400f8046006c0338dff00ce008c00d8da500e6003c033d0770005003e011800300f2003c00d8c9e8083000c011801b00ea010483b8daa8083000c83b809700ea0104011801b000638bc67f8e0903ce0e7c03c846700ba0e441548ee90066050403391971d0235fc6a491f90f9a057457582670b46162c0798ae300f6383204bc07500064344011801b20ee329203ac00320ee01d4011801b1b4901d6039807480f70dec2ee85cf1cbe0e3437c86ea80eb000c8688023003601d483b8c7480eb010400190d1004638bc00d8075283a131403d8c4103624c3a03dd2fb0fde034464e4075800638bc6548c4301a24ec2020c0410006008c00d90771bfd010602080030046006c83b8da4808301cc011801b0006119c02e84a508a213bc8688079072201045bc8c9e8083000c23390d11f5e122c64f402380060174715805880370104011849b0036185c03a88cd09621fc4750808f01ba017c096807b0e0e373c66e8d890b4a1bc40f38983138e290a047c307000501ee30b800308ce385402f85bb26e204b203ac0750046000c233805d05523ba41fa806680eb01ec00190d100460174233829d00ea0aa4774407580ea000a03dc02300f6000c233805d05523ba403385bb05b2359c579407b8046000c02e8467060e0aa40698ee9274201d603385bb05ae2bca033c05d08ce3f6a011c04100ce01d401182d900f5008e0018079001e0374011407b80f23684301800308ce0174252845109ea3b9c1c882270afe) (q (ReplayFast.packedGroup 6 0x27741388ca119361a7c0648b9718a2070c631408980060aa402e809700020b7c32684690bfa43a400e8007012a007c02d85a3014207aa030c05100c200d4000848f003612740038111112a193406481091c090186000848f000643a4003811119421934030405180a2020e00d849d000e00cca408ddd00360894000800700ce2254053406780661582030c8950191014600380510005016e001846900ba000430b862d007e1f3484f895a803f000c154846900ba000430b862d094a2dcc22984f509de176472f837b0d4a17fc7f088dc8037007c00d806700c2000c23480ab0122037401a805d0112361c969918705221d4c3ab8083010e388c3b88da1007e050471a933100b6346a044c0011b0e0b2ca3982ed230e184444a857f0ea6368c711885920e6369c6a9864b0dbe143419f40618036019c00f849d00c2022400182a90002193402e8459072200d430b862d000e368416f808f007e1f344ad815d012e0dec04a88111b4d025e13380a8812b105c17a8328811f36849988d1b09c2269c840827113ad022600d801f000219340488001091e001c44a81110172369a033c01f00cd00460d98010803f006c0038003003e000432688bc80c302ac195401b811e006c03a80611ace019c6d18003007a12740009085032212c43f788511aa622ac998930f1b410186047801b00c201d46d18001000600f430882e1210a159c3b681911aa6478c6d34075811e006c6374061811e006c001800121d231ba00dc01b00060004003801f21d201d4234864d01124d9c27080a124da281c1a58c508037000c0008007003e43a4247864d00c2006a047c00300ba12940998b7309de023c03c8c6f0002185c3168493000600f41709085111a09fc0c884f91b423fa46d3408f894a000c02e846908a6176c09980010c2e18b4003801f01ae0aa432694a9082a0bd41974079912a000203ac0070006007c028d4410001006e0888ca08003000c0008051121633e424e80750006006c180805900a201e404889d500020b2c21982e5035a102c55d945b112e2324148845908521ca404387fb02260fbc46340798002000c028890b19f2000424e8075003601e417692851d9a1fdc9388dfe80f3006c03a8001081612740018c9f059200f424882ed07fa447470181db03ba12942838d79090e4a0c15b919280eb000c00d830100b200046d2407383ba424a00dc0011b96000c03a8073000201a4573800100a2000c485832b0552127402e8b9108b218b40d68acf06761d4c3ac8e071c46387c3c780791a8600fc0428141011e006c0e18dff109a35e2047c2250006014448580010742416c11a407980a2000c485832b00020cec7038651159e1d5c3b882d5035a0aa402e8b9108b20244112862d000e03ec1a580110282021c03c801b094a47346ff84e103b211442c7893312be251c2b6831d0be60d54342873080f312740288acf0ea6388c93187590f1e1d6c3cd82d5035a0004001890b17162e3c01a822500d20e8482d8237212647441c291f680eb00046e58001000601d464f4073800201cc6d24011869600d40838103086e004440b4073800201e400180511216023c19580d708b20244034807315ce00fc0448d4302824e6c05b90d902520d2c44c87571af21dc40df8fd5020d023e001807900ea000464f40798002000c02c8d8c80e70d0c00140518002001c6f0401b894a114c48d8450800300048938001003601cc03d800308d2237c2ea84a716e601440038b6d0602016403c808f012a029c697806589ea019204ac001030201ca047c60309360b4c001806900623af40d3934d15323b8c3ad8ae30b1220ec23092c50c821f6c17592aa80e7001c00d800300f6017e7178db68047001c0018d831c5e332a00dc00100360b4c24e8023006a2a64554875b1d9a1d4c71180450036008c001830100b2023a022c2ed21ea08b418740238002006c00380ca8037006c00080071ee60be200dc001224e000c0c38001000e006c15484690bf6008a020c225000e029a011d1750eaa1fc491c8041000e160405380070006377415e80991ac9006e001805d030e000424e8007094a04cc00d802308d22dcc22984f50bb600cc3018ee3259e2a943618ddd0b26107c6f140238036000c0c38001000e363c001805d094a11a422985db055204cc04880d7081252a49ce939900664e6c20a820b05ea025444e875b10622a942bf825d03ae3c541fd82c50c02187c36188a880370b64000c0230136000c02c801b0002011402f8097013a01cc24c800300b20314003834f19cd025e00180c5199d017e02280010046026c00180590036001c466913b0182017c0038db90c063b7a02fc00300b2031466440458046006c04d8001008a017c04b809da0f6000c011801b0002025c4858cf6812f000c062807b800e3392039c00700060314674405f8046006c04d8001008a006c04d82d70046001c89d860300be1704821405f800e000c0628cd6808b000c02c8007018a33246658cd3085e0b5c2a885c10c064b5c26288290cae354c47f915c8003006c04d8073008a127402f858903ce5044258800b00021fc43fc8ea10f2a1e442e082d704fa188c1e983c7046d017e001801b013601cc02280ab00b2025c001809b0139011624e805f00f6162425887ef093a001c02280d11b7101ee0018059000e) (ReplayFast.packedGroup 6 0xbb421784a3011a180c0e58491059a397496b84c5105243ac8b187e90106167c7d0804c804f00ec0e58f911cd63ad41638045121a0072001c003000e00ec0228027229600ba013c045004e03540174027808a3e3478089cb004e0b1c3958f9b0132023c3018f731f2500060008b188177000409840b980022c8a05bc00106bd02d60008a78815b00046b640a980022d9a053c00116d5029600085948143000460d409d800237e204dc0011a7502660008dc4812f00046f740958002118a047c0011b6902260008d9c810b00046f640838002306203dc001181501e60008dd880eb0004696407180023752033c0011a7101960008d3480c300046f8405f80022d9202ec00116d1016e0008d0a80a300045f5404d80023072022c001182901060008c00807b000453e403b800233b2017c72b0039008e0008f911829007e0008dea803b00046df401b80023662003c0011921000e0008c911f223662000c01d0936008c545801d000e00d400d849b2902000c234801f11be176c9008057072200bc00086170c5a15fc2c991a51c0213d427780250c963e041bd86a50bfe12d436a944a8047000c00f8e2f003a006c0178007006a126ca408dc680370074003800308d2007c46f85db2402015c1c8802f1c5e016424d80010c2e18b46c3918707261d546b387f100ca13d40128da125c2346c7c0837b1b4e4204352864b02b5001e017801d0936006c01d8a8b000e000c02f801e803700bc001801f1c5e016400e849b0036001c6c88023009a2a2a017c01d007a00bc020849b006a0422020c079003e129c001846900ae0e4400e803d005e000430b862d0c2239048ec833b252e381201ec041007a00bc00e8003003e38bc02c849b0726161c253801b10f6000430b862d0c2239048ec92971b4d010601e801f000638bc02c8469240213a4253801b10f6007424d80010c2e18b43088e4109f214348ec8d53252e4f246e687530de2161c588403d8006007c717805900024f7c6d1402f805e00f4003801f003a2db400086170c5a18440199197094e0484720850d23b24a5c6b5403d805e007c00093df0006007c717801d0936001c6dd8041151500be001801f1c5e016400e849b0036000430b862d000e008c43d84a70c224f7c7208d9323b22a2c94b9224803f007424d801f00a21624545801d00a200f400f804500ce16242a78001003619340a18cfb00060aa402e80970002193419584590bfa0b7c00d809519ea016c1be8cb4803f00f400e849b00360144112801f005e2a2a00fc01b19b6006c67b80010c9a000c154801d008a0cac22c85fd00a2006c00f833b19f5014600d800300f6000c02e801b00020aa416f8097199e000c15480010c9a11a402e83910c2e18b406b8331295100f600e849b007a01842c48a8b007a006c0288cda80c300f4001801b00f601462a78001091e006c3268111028633ea01ec0010036225467b401d807a01840388051000600f4717805900ae126c000801d00ea020c2d184b10fe21fbc5b68f1b0fce326c64e84692172048442788df18a2328417e85db0f9a192c02d85e904f1020e03a8051000600f47178059003a01c402b849b09621fc43fb8b6d1e3620ec64d846911be175403280a118a24bbc0d5935b18c611dc7cf89ec80e3000c05a803c80cb000c2538b730002185c316806480a3000c01e80010e960144001803d1c5e016424d800100e202b425887ef0fce129c5b984e9193a3904930850d18c501c600093df00790146001803d1c5e01640628c6e807b006c0008045010a020ca63803d00e2014466d8cf519ee48e43f887f91e361e4485c8cb511564c2c662403d8036021404194c7008a10bc24d80010c2e18b40018051007a124c67a8acd24721fc42528b730c1e13bc25a861105c2421495881910731021600d80010006020c03c807100a200f466d8cf70b1212cc3fc8791261650cc66240838036000c038807b80b2333a038c01b0002000c8748c3c80cf006c66d406180021d2c0014051803630f2022c01b00f500ee003909a803700ec00d849d00a201840338035290201146e3406781060186028803b0036089424e80611ace12c43fb8ecd00ce12741128d6709621fbc6e380d11b910186038801b0076014404482ed093a02140309270810b0004001803d210a06443088493093a185c3168b8108d2017425292b108a622340a68d750bce13e432581dd237e02147008141263101c600d803b00a202241768225093a0074038408998fa000424986112562371c5cb8d5c80e312c4030c7f71d9a4a12028c03b003601440308035008a01e46e485890ac10116a39927f05961d6c3a98ecd1c460112030c03b0036089424e80ab000201e4030807105da102c164911d0b061ee2038c01b0076018400082250c220b842b3876d1b9a01c46ae406785da4a12030c079003600ec63e83fd1939014600d800100a2019c44a804080a300ec00d80ab00f201440208001044a001c30882e10ace1db44d5821b12fd01460038c7907fa322a01dc05100361274030803b01125204112800100062e0432682a900ba0b7c04b833b1c02025400f805b1ace041469f401f80060aa402e809700020b7c3268095003d0226000800321d20144030801b093a089400e84b10fe21f443268469055217f430b862d000e0b7c04485a91352)))) (q (q (ReplayFast.packedGroup 6 0x168c32482d5126900567d68005803a005404b82cd027601c4002800700424ca4040801b0816011414c83130f4e1ea403b87950e9e0094032816b01763c4c01180ac804b073475f84d908b2034a010c01f000a001c00a8021027601c4859801b003a025c166804505324a6c997402182760d040384015800a001c00a92c7003600743a5861105c24f7c851816b01760b2400e80450532021448783710eda1c0c48b8060802b0014003874b003a0b2401280150952124c05480a705c222344e8850f04fe007402282990036007c03085a90b220082012c01d008a0a6400a801b0b46192417089d1059200864c682ad072e102c4e64015803a031c0518ad500ca0b241a582e1003204ac00084e120c226ea002c0050c2e04ec038801d05a6180c05480a7002a006c93f875b1062431c2dd8021250e007c24490f11d6e48ac88a80bb008a11648644021803a006c93f8753012200842448eb7245605ac05d80e105ca2222010c08500360244045801f0b461924861810b10d61314070846924810056002801d0122016402282991c9e0b9ca04801d05a6016402281630eb620c486385bb0532393c173860300663b8c36187570ee21e6c30b813b00e2021400a84891d6e019401080ad0a1a06fc2a584c5017d008679d8e62802b021400e82d300b201140b1875b1062431c2df85bd05323b341898e4f05d20bac17387570e9e1d4c70f879b0c0600cc7718617027601c4048808b00be017400f84fb019a1b14861812d002a003421884a70d5a537c13a82770cb207f40568d0f06fe49ec3dd4005812e009400284a927be4f8c289802120ee006c00f80ad03460244070938303a205ac05d8884804312a49f18513015a4f7c00f850f014e02a487e84f9003a0b2c02c804505324e0c03289c300ae0e8c01080f1055e1ed2002c025012e41dc00e82cb009e006c01280970152029c0228005008201940d3912d0eb63b3405e404180823adc2e48f83094e4f8a027c059008a02140128097003a02a4053804f00d6019406180ad0a1a06fc07e906b0dc2405c1a581b300c21bc44a640c385320b2c0cd8e63225a076c3ad8ecd1f8e0c3205ec6110b9a030a035c1c91d6e3afc2539044809f0164002c045003a0a641658097004a122c00f927f0eb61d5c3cd8771009e01940da834b017e01ac00284c5209616ec2224057a4fe1d4c70f8ff303b63bb41d180e702e61d6472287570ee21d6c76682cb012241a4173830b03ae100c00b83b50282230c68e404f804a4e0c04b4025812e013c02b801d00360244165927f0ea61d5c3ac8e1f0ee239149ef801f035e03cc01293df003e006c038800109c2019405e80ad03b207d44994025a7be07ec04880a9014e075401f84a9004a2dcc09c911681e7006c00e927f0eb63b341658091008a0a64a0482e708160c2a02bc01d009e006c0388085012e015c247927f0c221d643c782cb020602b425380f28207184405480a70a56077c030864b0dbe4a5c8ec94c10afe0cfa02bd27f0eb239143c7808b010a10bc3a984ff0eb61e6c76682cb006a017c02e801f0c9242e40d7810b2186019426584c70c1219643be840b046e08ec93e81df03c601140aa80ad00ae47e41c583812649013e04b801d00b2011402780a9014e49fc3ad84a71d9a184472091d901874a5c93e840d00c1013e0818059008a00740488299094e013c056850329bd013e93f87570ee21d6c3cd8299009e000405f8064809f01c493f875b1d9a007c042842f01161d4c861927d0fce129c03184fb093e017c02e80fb009e116490084e914d20b9c31e85690185013e14c904b21921dfc02780ce8207007402c804504120a64281885a8203019427e8e6f0159026e9a4850b0135016e0cc805a81f317041a583df070a0012076c08d09fa077423c402b81da00aa065c001019503ce286848681271fa404940ed83ba4a92074d06106aa1a2c83840999c3e494c04c40dfa2461d8489a40db859e44b205cc4fd0171034e01681228127128c0494039836e00e2068c2df01d902fe16a80be819f049c11440cd806638ea041d0ab0105032e16b81fe818b0b24944401980321132060c1b127b500e601c9198817f00c45c640bd899a286205cc4a3140502d60d182a51741028630182db1ee101062e884dd1f7d00f6020803d016a07e405040b382c2035c7fa408f827e167405989750dee3e8c04740b388ca011c2238449017a503204cce231c3e02cca5b817a811f11940238eb122b2112a041c61105be4ae483a8fca809b02e49fd402b9d360222013c2d516c61d6c3ab879b0ee246cc4ca9449002f00cc14140038006001c0268225002e02b4013822502d602ec0328023838a008c29a4017808a012c046822503ba05bc3b087630e9e009c3c08077008a00b405d806504ee039c0c9802b1fce09ac2398016809b020c7c781c501a600740268f531e1601c40ed808e809b3e3c069801d05da01940e28225004606a41a5840b1286013449f408f852649e404b4083892202b40ee84a3219e0074176840b00f70b2488e404da5fe0fc41b3402f805a012c14c904e804f396486d90a2804712441aa86850d164142001c01f0036000c00380270076072c8a58023003a0bb47e787671d9a02a40538a97133e0182013cf91004e482401d802f1f36249400e402f9f2201ec7c88f9b0082) (ReplayFast.packedGroup 6 0x20a404980888033002c00b88ab012d005e00e8017265e004c12788290172354a00bc01d05da002c2518097015a49e40e3801b0816077403d400989fa180c25180df066a00243c293ae8017007400b801b00ca0d2c20581b105920bb4251800b0f261e643cb8e231c3e1f0c3d48e3521ea498c42683df07ae031402981e50d920cdc1d387bf00ba1d22005c0370696102c0d882c905da128c942911d0f4e1e940ee81e503c21f0471187e907be0f5c71a807d0d920cdc1d3800b00a61efc13a82970e91005e00b809700b2006402580448033007471a87610f2a01dc02c82c900ca011414c8019007201c200bc01d0027016499788291c463f3c022401180264292007c2d726a500060078021000201940228029002e00747e787610eaa00445d09151015a39bc00d4011801e00440118020802f003c0088021002e008e44a801e802f005c056800f008a00a4025805f00ba00442518ba109fa068c849875b0ea61d5c3aa81dd03da07a43cd8e231c3e1d3c012886705ce0bbc824833d04c20e8c05a90070c16182407582df0c2200a402f805d1ff219340388151099610dc3f286590e861eec14d827702b209ea00bc00f008a0004032801100420244055851301de39bc06c801b05be005c00f91510eb61d643e2878f05aa0304030864f1195005e0078021112a004604b802300223a4c89380708023128c00780210002017402f8097003e01140328603009600a4013801b035e45447af8feb0eb61d4c3ab80ad03b61f14711874f212a219c1d182ef00221b4416d8016804f003c022800100ca029c05484a3004239bc89380ad00e2068c7f581db019a023c030401787b60f74067827300dd004616d8e1b0021003e013800100ca003c03880b30036003c03880a7000201940138301030e00c404b86031ea2007c7af8033015a005c0174031801e41dc038400f8062128c0138069000202ac032803f05520cac22c9367003606548e2920303ba02543a9875912b61f747118e1f0f1e050440a884d001e08cc20780a4806300d401880ad0002019401f854f004e02ac1548e2912b6006c0ae801712f2007a018c02700020c040c38065014e02b4017c1c30109009e000802700ca02a40538059003a006c1768055015a49fc3a98e23038644640424027803a016400080910156019402e805f01ba01c400d8175012e264c16984110b764a3475b801e804b00a402580010e9a1d849614021808a008401182d5004e00940428ebf08b2136402384a30052012c0008eff1efa1d4c3ab81411c461d3c42a9035212e471c5838b03083500960258ddf1dfe1d4c7118025206a076c7858d64804f0b5401380971dfe1d6c41880a1003d009e0108023270601c2010c0230946013c00e80850042009c014801f242e02b2013c027005e0c040c78021094603bc0dd801f05be414c05381b91fd6076c7e6864d2755009e0108031004e06b46d040278052012c2518c53004d00c62518feb03ce006a017d127012d009e0dc8da08043021401081db03de008c78580ac80470004032402185aa0daa00bd14f0ea61f9c71184a3005d004630182db1c61000601080170156006c02f805d00e2128c2178ebd0eb61d4c3ab875d0f3620ec3e28e230ee21f4c9318001012e01fc19a801d0656008c17882ef0062009c50882db0076017402f82db034e4d3c129801101f213240a486c70a0900c600b801b004201c475e875b10761d4c7118001012e02ac02f805d00fe0074195802305de0bc425192630f36002c025805d00be00c404a87db0f620b642e0834904f9008e22c8603094602bc88c8049010a12941cd4001802e006c01180211d7a03ec00087570ee21d4c71184a3034e00c401e80af00123caa01ec0170036008c01080fb000213840d3809105da00740ec82df05aa24ca011c017003600840388ebd0ea6388c44a8085285600741f280ff00c10086010802320ee0112017c58509f6079c15c92f12231009e0d3803100e5008e0118069002e03ec00d80bb005e0072011d0330043025c9fe801701f6006c00f8ebd09121d5c3a78021008a02ec91a8459004d008604b801700360b6400f84890c06069c91585bb1039005e02084a30042012c112805f00ba008c00f86190eb61d4c4188e231f9e219c00e82ef2066025c16c937b05b218643ab87710e9e1d6c3e281b500621b441a583df007a03940a28016807b104c8ad8fb480470084025803d003a38d43b08755004500f60208465014e02a402084a3004240cc04b803d05b21d4c3398e2305ce39240ed804d015a38741f18084809b122407b40418082015c026801c80af128c010804f85da0b3c339404d80e2449c04b864d07ca22540648060808301c401080fb0122007c00086190b5e1d6c3ab879b0ee2013403680be807b0f64010403b8696390c2e08363002100962518e48804706cc06d4021808a0084011807100b2035c0ba4021804600c4010809700e2011406b803126ae109c00f4023808a016415480a7224e025c06b8023010e4e640b3815f0105008e22c894e8043016401e40158356016a002c03b000a005404b8fad0042006a00ac01506e60012010c86501c500560028865000a001c00a809701c63eb400d4015800a00547178045003e006c8a887531c3e018c0d782f705be0d6c9c983a303b63f1405689ed02fe)) (q (ReplayFast.packedGroup 4 0x2600d8011001e002425180150026005c27e80e703ba05e43c187651c92011200bc00f0159004e00780090022002c251851b21d21bd404b8603002603b40564013885e01c2008c00900c9003e00d8009001e00440d8851b019601c2008c00b002601140088205012d004e87480968023002c16e81b1002201e404e8065092619340a38a670b763a1a008c1b10016128c04684fb26921614883809b00ea1d84249864d085e2662007c00b2066025c004800b01d2434416e801b00ca05ac05d834b05ae2442004c0090035003621790fb001d00260088009015a003400880130da2180c00584a3015603bc08d8f0503b639243b08ea10086434c246800f00e1004e00592cb008900460098096801b07040568013012e0026004800d0946004400440138016010c24990e921ce0b8ca71899703220344130801b00260114056802d0096128c27e81dd013204bc3c983a3067a0c6418b8a670b7609f41d789ce8027002c021849321d2439c17194e3132e0644068826900360c0404f84a30026029c05684fd03ba46fc76b80610c9e4f1c0c686810daa19d428784a51119004e25180b70056004c71180991c920142009c08510021e2c2c2823707960d5a005c01d05da002c25180170032004c8ab81db016217d43b04013803200749978013049e) (q (ReplayFast.packedGroup 1 0x22006c097001e180c00484a3011a1b44008825302020032008c00f0c06002400584a3011a094ca0086d100ce13ec006400f8016002406a8fd100e1) (ReplayFast.packedGroup 0 0xa001c00f8007000202ac00140078002001c006800b01ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34656 : (runProg 6 (evenMask 217) (s34656,get4 s34656 0) p34656).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1.H4 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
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
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [58] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [58] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6291 := (m.poolC false [12, 63] [58] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [58] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [24] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 45] [58] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6635 := (m.poolC false [43, 46] [58] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 53] [24] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 53] [58] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [58] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6655 := (m.poolC false [45, 46] [58] 0 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6671 := (m.poolC false [45, 63] [58] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  intro h8 h18 h30 h38 h44 h55 h56 h82 h85 h94 h99 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u119 := (R u55 Z2806 55)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s34656 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3742,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z754,Z5607,Z754,Z754⟩,⟨(R u91 Z1598 91),(R Z6821 u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2700,(R (R Z7822 u44 44) u108 108),Z2700,Z2700⟩⟩,⟨⟨Z189,(R Z4657 u56 56),Z189,Z189⟩,⟨(R u27 Z941 27),(R (R Z6001 u44 44) u108 108),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1895 101),Z6977,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2977 121)⟩,⟨⟨Z475,Z4905,Z475,Z475⟩,⟨Z1201,(R Z6262 u104 104),Z1201,Z1201⟩,⟨(R u37 Z2291 37),Z7162,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3260⟩,⟨⟨Z648,(R Z5264 u56 56),Z648,Z648⟩,⟨(R u27 Z1397 27),(R (R Z6632 u44 44) u108 108),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2437,Z7389,Z2437,Z2437⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3776,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z775,(R Z5694 u56 56),Z775,Z775⟩,⟨Z1652,(R (R Z6864 u44 44) u108 108),Z1652,Z1652⟩,(R Z2778 u38 38)⟩,⟨⟨(R Z294 u69 69),(R Z4761 u8 8),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u116 Z1022 116),Z6054,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u37 Z1973 37),(R (R Z7021 u44 44) u108 108),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R (R Z3077 u44 44) u52 52)⟩,⟨⟨Z510,(R Z5053 u56 56),Z510,Z510⟩,⟨Z1244,(R (R Z6322 u44 44) u108 108),Z1244,Z1244⟩,⟨Z2339,Z7201,Z2339,Z2339⟩,Z3299⟩,⟨⟨(R u30 Z679 30),Z5366,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨Z1446,Z6678,Z1446,Z1446⟩,⟨(R (R Z2482 u104 104) u108 108),(R (R Z7468 u44 44) u108 108),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3833,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z807,(R Z5848 u56 56),Z807,Z807⟩,⟨Z1753,Z6896,Z1753,Z1753⟩,(R (R u55 Z2827 55) u56 56)⟩,⟨⟨(R Z350 u69 69),(R Z4797 u8 8),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z6137 u104 104),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u121 Z2109 121),Z7058,(R u121 Z2109 121),(R u121 Z2109 121)⟩,Z3155⟩,⟨⟨Z565,Z5115,Z565,Z565⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6475,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2374,(R (R Z7273 u44 44) u108 108),Z2374,Z2374⟩,Z3322⟩,⟨⟨Z702,(R Z5439 u56 56),Z702,Z702⟩,⟨(R u30 Z1510 30),Z6736,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u18 Z2560 18),(R Z7661 u104 104),(R u18 Z2560 18),(R u18 Z2560 18)⟩,Z3599⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3887,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z830,Z5961,Z830,Z830⟩,⟨(R (R (R Z1842 u35 35) u44 44) u52 52),(R Z6924 u104 104),(R (R (R Z1842 u35 35) u44 44) u52 52),(R (R (R Z1842 u35 35) u44 44) u52 52)⟩,(R u121 Z2934 121)⟩,⟨⟨(R Z405 u104 104),(R Z4838 u8 8),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u85 Z1131 85),(R Z6201 u104 104),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R Z2165 u108 108),Z7115,(R Z2165 u108 108),(R Z2165 u108 108)⟩,Z3201⟩,⟨⟨Z602,(R Z5161 u56 56),Z602,Z602⟩,⟨(R u27 Z1377 27),Z6565,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2403,Z7340,Z2403,Z2403⟩,Z3384⟩,⟨⟨Z729,(R Z5495 u56 56),Z729,Z729⟩,⟨(R u27 Z1558 27),Z6761,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 Z2677 116),(R (R Z7751 u44 44) u108 108),(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3749,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z759,(R Z5628 u56 56),Z759,Z759⟩,⟨(R u30 Z1617 30),Z6826,(R u30 Z1617 30),(R u30 Z1617 30)⟩,⟨(R u55 (R u37 Z2712 37) 55),Z7834,(R u55 (R u37 Z2712 37) 55),(R u55 (R u37 Z2712 37) 55)⟩⟩,⟨⟨Z193,(R Z4736 u8 8),Z193,Z193⟩,⟨(R u91 Z971 91),Z6005,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1936 101),Z6995,(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u121 Z2981 121)⟩,⟨⟨Z484,(R Z4917 u56 56),Z484,Z484⟩,⟨Z1212,Z6269,Z1212,Z1212⟩,⟨(R u101 Z2307 101),Z7178,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3265⟩,⟨⟨(R Z666 u69 69),Z5316,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1401 27),(R (R Z6636 u44 44) u108 108),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2444,Z7428,Z2444,Z2444⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3810,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z783,Z5735,Z783,Z783⟩,⟨(R Z1656 u94 94),Z6871,(R Z1656 u94 94),(R Z1656 u94 94)⟩,Z2794⟩,⟨⟨(R Z298 u69 69),(R Z4771 u8 8),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u116 Z1034 116),(R Z6070 u104 104),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u101 Z1999 101),Z7028,(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u27 Z520 27),Z5077,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨Z1249,Z6339,Z1249,Z1249⟩,⟨Z2348,Z7233,Z2348,Z2348⟩,Z3305⟩,⟨⟨(R u30 Z683 30),(R Z5399 u56 56),(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u85 Z1487 85),Z6715,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R (R Z2487 u104 104) u108 108),Z7474,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3547⟩⟩,⟨⟨⟨Z88,Z3854,Z88,Z88⟩,⟨Z811,Z5852,Z811,Z811⟩,⟨(R Z1761 u97 97),Z6902,(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u55 Z2832 55)⟩,⟨⟨Z382,(R Z4802 u8 8),Z382,Z382⟩,⟨(R u30 (R u18 Z1106 18) 30),(R (R Z6141 u44 44) u108 108),(R u30 (R u18 Z1106 18) 30),(R u30 (R u18 Z1106 18) 30)⟩,⟨Z2126,Z7070,Z2126,Z2126⟩,(R u30 Z3168 30)⟩,⟨⟨Z577,(R Z5123 u56 56),Z577,Z577⟩,⟨(R u18 Z1321 18),(R Z6537 u104 104),(R u18 Z1321 18),(R u18 Z1321 18)⟩,⟨Z2379,Z7280,Z2379,Z2379⟩,Z3343⟩,⟨⟨Z710,(R Z5450 u56 56),Z710,Z710⟩,⟨(R u30 Z1514 30),Z6742,(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨Z2573,(R (R Z7668 u44 44) u108 108),Z2573,Z2573⟩,Z3613⟩⟩,⟨⟨⟨Z141,(R Z3991 u8 8),Z141,Z141⟩,⟨(R u85 (R u65 Z875 65) 85),Z5966,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u116 (R u99 Z1854 99) 116),Z6929,(R u116 (R u99 Z1854 99) 116),(R u116 (R u99 Z1854 99) 116)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u1 Z417 1),(R (R Z4855 u8 8) u56 56),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u55 Z1155 55),(R (R Z6207 u44 44) u108 108),(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨Z2170,Z7132,Z2170,Z2170⟩,(R Z3208 u94 94)⟩,⟨⟨Z612,Z5177,Z612,Z612⟩,⟨(R u91 Z1381 91),(R (R (R Z6603 u44 44) u104 104) u108 108),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2408,Z7357,Z2408,Z2408⟩,Z3390⟩,⟨⟨Z735,Z5507,Z735,Z735⟩,⟨(R u27 Z1566 27),Z6769,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 Z2682 116),Z7762,(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3757,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z765,Z5641,Z765,Z765⟩,⟨Z1626,Z6843,Z1626,Z1626⟩,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z247,(R (R Z4747 u8 8) u56 56),Z247,Z247⟩,⟨Z989,Z6018,Z989,Z989⟩,⟨(R u101 Z1940 101),(R (R (R Z7009 u44 44) u104 104) u108 108),(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z496,Z4953,Z496,Z496⟩,⟨(R (R Z1226 u8 8) u56 56),Z6289,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u101 Z2316 101),Z7183,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3271⟩,⟨⟨Z671,Z5333,Z671,Z671⟩,⟨(R u91 Z1422 91),(R (R Z6644 u44 44) u108 108),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2451,Z7447,Z2451,Z2451⟩,Z3475⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3816,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z796,(R Z5748 u56 56),Z796,Z796⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6882,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2800⟩,⟨⟨(R Z324 u8 8),(R Z4782 u8 8),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u85 Z1070 85),(R (R Z6076 u44 44) u108 108),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z7043,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u91 Z544 91),Z5091,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1253,(R Z6462 u104 104),Z1253,Z1253⟩,⟨(R Z2354 u38 38),Z7252,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3312⟩,⟨⟨(R u30 Z687 30),(R Z5414 u56 56),(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u30 Z1502 30),(R (R Z6724 u44 44) u108 108),(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨(R u121 Z2516 121),Z7482,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3866,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z816,(R Z5871 u56 56),Z816,Z816⟩,⟨(R u99 (R Z1813 u97 97) 99),(R (R Z6910 u44 44) u108 108),(R u99 (R Z1813 u97 97) 99),(R u99 (R Z1813 u97 97) 99)⟩,(R u116 Z2903 116)⟩,⟨⟨Z390,(R Z4815 u8 8),Z390,Z390⟩,⟨(R u30 Z1110 30),Z6169,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z2148,Z7076,Z2148,Z2148⟩,(R u30 Z3178 30)⟩,⟨⟨(R Z587 u44 44),Z5128,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1356 u94 94),(R (R Z6541 u44 44) u108 108),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2385,Z7297,Z2385,Z2385⟩,Z3359⟩,⟨⟨Z719,Z5462,Z719,Z719⟩,⟨(R u30 Z1518 30),Z6748,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2584,Z7675,Z2584,Z2584⟩,Z3633⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4051,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u18 Z896 18),Z5989,(R u18 Z896 18),(R u18 Z896 18)⟩,⟨(R u37 Z1881 37),Z6940,(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z441 65),(R (R Z4872 u8 8) u56 56),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u55 Z1168 55),Z6222,(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨Z2209,(R Z7147 u104 104),Z2209,Z2209⟩,(R u55 Z3219 55)⟩,⟨⟨(R Z617 u108 108),Z5190,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u91 Z1387 91),(R Z6609 u104 104),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2420,(R Z7372 u104 104),Z2420,Z2420⟩,Z3415⟩,⟨⟨Z742,(R Z5568 u56 56),Z742,Z742⟩,⟨(R u91 Z1584 91),Z6774,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2691 116),(R (R (R Z7802 u44 44) u104 104) u108 108),(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3763,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z771,(R Z5659 u56 56),Z771,Z771⟩,⟨Z1642,(R Z6858 u104 104),Z1642,Z1642⟩,Z2758⟩,⟨⟨(R Z272 u38 38),(R Z4755 u8 8),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u18 Z1001 18),Z6030,(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R u37 Z1960 37),(R Z7015 u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z506,(R Z5008 u56 56),Z506,Z506⟩,⟨Z1237,Z6310,Z1237,Z1237⟩,⟨Z2325,(R Z7194 u104 104),Z2325,Z2325⟩,Z3283⟩,⟨⟨Z675,Z5350,Z675,Z675⟩,⟨(R u91 Z1426 91),Z6655,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2464,(R (R (R Z7461 u44 44) u104 104) u108 108),Z2464,Z2464⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3823,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z802 u8 8),(R Z5798 u56 56),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R Z1734 u38 38),Z6891,(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2804⟩,⟨⟨Z335,(R Z4788 u8 8),Z335,Z335⟩,⟨(R u85 Z1079 85),Z6082,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u57 Z2074 57),Z7048,(R u57 Z2074 57),(R u57 Z2074 57)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u91 Z554 91),(R Z5098 u56 56),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z6467 u44 44) u108 108),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2365,(R Z7267 u104 104),Z2365,Z2365⟩,Z3316⟩,⟨⟨(R u30 Z691 30),Z5432,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u30 Z1506 30),Z6730,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R Z2537 u97 97),Z7646,(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3880,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z823,Z5930,Z823,Z823⟩,⟨Z1818,Z6916,Z1818,Z1818⟩,(R u57 Z2929 57)⟩,⟨⟨(R Z401 u104 104),(R Z4828 u8 8),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u18 Z1114 18),Z6185,(R u18 Z1114 18),(R u18 Z1114 18)⟩,⟨Z2161,(R Z7110 u104 104),Z2161,Z2161⟩,Z3192⟩,⟨⟨(R Z591 u44 44),(R Z5144 u56 56),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u27 Z1365 27),Z6546,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2392,Z7333,Z2392,Z2392⟩,Z3376⟩,⟨⟨(R Z723 u94 94),Z5479,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u30 Z1522 30),(R Z6756 u104 104),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u116 (R u99 Z2623 99) 116),(R Z7743 u104 104),(R u116 (R u99 Z2623 99) 116),(R u116 (R u99 Z2623 99) 116)⟩,Z3641⟩⟩,⟨⟨⟨Z178,(R Z4355 u56 56),Z178,Z178⟩,⟨(R u18 Z906 18),(R Z5997 u104 104),(R u18 Z906 18),(R u18 Z906 18)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6972,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u57 Z2954 57)⟩,⟨⟨Z455,(R (R Z4898 u8 8) u56 56),Z455,Z455⟩,⟨Z1182,Z6245,Z1182,Z1182⟩,⟨Z2276,(R (R Z7155 u44 44) u108 108),Z2276,Z2276⟩,Z3241⟩,⟨⟨Z640,Z5206,Z640,Z640⟩,⟨(R u91 Z1392 91),(R Z6626 u104 104),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2430,(R (R Z7380 u44 44) u108 108),Z2430,Z2430⟩,Z3436⟩,⟨⟨Z750,Z5591,Z750,Z750⟩,⟨(R u91 Z1591 91),Z6787,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2696 116),(R Z7809 u104 104),(R u116 Z2696 116),(R u116 Z2696 116)⟩,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3743,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z755,Z5615,Z755,Z755⟩,⟨Z1606,(R (R Z6822 u44 44) u108 108),Z1606,Z1606⟩,⟨(R u55 (R u37 Z2703 37) 55),(R (R Z7824 u44 44) u108 108),(R u55 (R u37 Z2703 37) 55),(R u55 (R u37 Z2703 37) 55)⟩⟩,⟨⟨Z190,(R Z4659 u56 56),Z190,Z190⟩,⟨(R u27 Z945 27),(R (R Z6002 u44 44) u108 108),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1896 101),Z6979,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2978 121)⟩,⟨⟨Z480,Z4906,Z480,Z480⟩,⟨Z1202,(R (R Z6265 u44 44) u108 108),Z1202,Z1202⟩,⟨(R u37 Z2296 37),Z7164,(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R Z3262 u119 119)⟩,⟨⟨Z656,(R Z5294 u56 56),Z656,Z656⟩,⟨(R u27 Z1398 27),(R (R Z6633 u44 44) u108 108),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2438,Z7424,Z2438,Z2438⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3789,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z776,(R Z5703 u56 56),Z776,Z776⟩,⟨(R Z1653 u94 94),(R (R Z6866 u44 44) u108 108),(R Z1653 u94 94),(R Z1653 u94 94)⟩,(R (R Z2779 u38 38) u56 56)⟩,⟨⟨(R Z295 u69 69),(R (R Z4764 u8 8) u56 56),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u116 Z1025 116),Z6061,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u55 (R u37 Z1974 37) 55),Z7022,(R u55 (R u37 Z1974 37) 55),(R u55 (R u37 Z1974 37) 55)⟩,(R u116 Z3089 116)⟩,⟨⟨Z511,(R Z5069 u56 56),Z511,Z511⟩,⟨Z1246,Z6325,Z1246,Z1246⟩,⟨Z2341,Z7228,Z2341,Z2341⟩,Z3300⟩,⟨⟨Z680,Z5371,Z680,Z680⟩,⟨Z1447,Z6680,Z1447,Z1447⟩,⟨(R (R Z2483 u104 104) u108 108),(R (R Z7469 u44 44) u108 108),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3835,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z808,(R Z5849 u56 56),Z808,Z808⟩,⟨Z1755,Z6898,Z1755,Z1755⟩,(R (R u55 Z2829 55) u56 56)⟩,⟨⟨(R Z352 u69 69),(R Z4798 u8 8),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z6138 u104 104),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R Z2112 u97 97),(R Z7060 u104 104),(R Z2112 u97 97),(R Z2112 u97 97)⟩,Z3158⟩,⟨⟨Z566,Z5116,Z566,Z566⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6481,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2376,(R (R Z7275 u44 44) u108 108),Z2376,Z2376⟩,Z3337⟩,⟨⟨Z704,Z5441,Z704,Z704⟩,⟨(R u30 Z1511 30),Z6738,(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨(R Z2562 u52 52),(R Z7662 u104 104),(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3602⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3888,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u18 (R u1 Z833 1) 18),Z5962,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R (R Z1843 u35 35) u44 44) u52 52),(R (R Z6925 u44 44) u108 108),(R (R (R Z1843 u35 35) u44 44) u52 52),(R (R (R Z1843 u35 35) u44 44) u52 52)⟩,(R u121 Z2935 121)⟩,⟨⟨Z406,(R (R Z4845 u8 8) u56 56),Z406,Z406⟩,⟨Z1137,(R Z6202 u104 104),Z1137,Z1137⟩,⟨(R Z2166 u108 108),(R Z7129 u104 104),(R Z2166 u108 108),(R Z2166 u108 108)⟩,Z3205⟩,⟨⟨Z603,(R Z5174 u56 56),Z603,Z603⟩,⟨(R u91 Z1378 91),Z6566,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2404,(R Z7354 u104 104),Z2404,Z2404⟩,Z3385⟩,⟨⟨Z731,(R Z5503 u56 56),Z731,Z731⟩,⟨(R u27 Z1559 27),Z6763,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 Z2678 116),(R (R Z7753 u44 44) u108 108),(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3750,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z760,(R Z5634 u56 56),Z760,Z760⟩,⟨(R u30 Z1620 30),(R Z6840 u104 104),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u55 (R u37 Z2714 37) 55),Z7836,(R u55 (R u37 Z2714 37) 55),(R u55 (R u37 Z2714 37) 55)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4738 u8 8),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z973 91),Z6006,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1937 101),Z6996,(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u121 Z2982 121)⟩,⟨⟨Z485,Z4922,Z485,Z485⟩,⟨(R Z1222 u8 8),Z6270,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u101 Z2310 101),(R Z7180 u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3267⟩,⟨⟨(R Z668 u69 69),Z5317,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1402 27),(R (R Z6641 u44 44) u108 108),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2445,Z7429,Z2445,Z2445⟩,Z3469⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3811,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z784,Z5736,Z784,Z784⟩,⟨Z1657,Z6873,Z1657,Z1657⟩,Z2796⟩,⟨⟨Z300,(R Z4772 u8 8),Z300,Z300⟩,⟨(R u116 Z1035 116),(R (R Z6073 u44 44) u108 108),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R (R Z2032 u38 38) u56 56),Z7030,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u27 Z524 27),Z5086,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1250,Z6345,Z1250,Z1250⟩,⟨(R Z2350 u38 38),Z7235,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3308⟩,⟨⟨Z684,Z5400,Z684,Z684⟩,⟨(R u85 Z1493 85),Z6716,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u57 Z2490 57),Z7476,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3548⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3858,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z812,(R Z5858 u56 56),Z812,Z812⟩,⟨(R Z1762 u97 97),Z6905,(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R u116 Z2896 116)⟩,⟨⟨Z384,(R (R Z4809 u8 8) u56 56),Z384,Z384⟩,⟨(R u18 Z1107 18),(R (R Z6142 u44 44) u108 108),(R u18 Z1107 18),(R u18 Z1107 18)⟩,⟨Z2134,Z7072,Z2134,Z2134⟩,Z3172⟩,⟨⟨Z579,Z5125,Z579,Z579⟩,⟨(R u30 (R u18 Z1324 18) 30),(R Z6538 u104 104),(R u30 (R u18 Z1324 18) 30),(R u30 (R u18 Z1324 18) 30)⟩,⟨Z2380,Z7282,Z2380,Z2380⟩,Z3351⟩,⟨⟨Z712,Z5452,Z712,Z712⟩,⟨(R u30 Z1515 30),Z6743,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨(R u116 Z2578 116),(R (R Z7670 u44 44) u108 108),(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3614⟩⟩,⟨⟨⟨Z149,(R Z4023 u8 8),Z149,Z149⟩,⟨(R u18 Z885 18),Z5969,(R u18 Z885 18),(R u18 Z885 18)⟩,⟨(R u116 Z1860 116),Z6934,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u1 Z424 1),(R Z4857 u8 8),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u55 Z1157 55),Z6209,(R u55 Z1157 55),(R u55 Z1157 55)⟩,⟨(R (R Z2194 u35 35) u44 44),Z7136,(R (R Z2194 u35 35) u44 44),(R (R Z2194 u35 35) u44 44)⟩,(R Z3209 u94 94)⟩,⟨⟨(R Z613 u108 108),(R Z5187 u56 56),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u91 Z1383 91),(R (R (R Z6604 u44 44) u104 104) u108 108),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2409,Z7361,Z2409,Z2409⟩,Z3403⟩,⟨⟨Z737,(R Z5517 u56 56),Z737,Z737⟩,⟨(R u27 Z1570 27),(R Z6771 u104 104),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u116 Z2683 116),(R (R (R Z7797 u44 44) u104 104) u108 108),(R u116 Z2683 116),(R u116 Z2683 116)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3758,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z766,(R Z5648 u56 56),Z766,Z766⟩,⟨Z1631,Z6847,Z1631,Z1631⟩,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R Z4751 u8 8),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u18 Z990 18),Z6020,(R u18 Z990 18),(R u18 Z990 18)⟩,⟨(R u101 Z1941 101),(R Z7010 u104 104),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z497,Z4960,Z497,Z497⟩,⟨(R (R Z1227 u8 8) u56 56),Z6291,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u101 Z2317 101),Z7185,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3274⟩,⟨⟨Z672,Z5340,Z672,Z672⟩,⟨(R u91 Z1423 91),(R (R Z6650 u44 44) u108 108),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2455,Z7448,Z2455,Z2455⟩,Z3488⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3817,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R Z798 u8 8),(R Z5749 u56 56),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6884,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,Z2801⟩,⟨⟨Z326,(R Z4784 u8 8),Z326,Z326⟩,⟨(R u85 Z1072 85),Z6077,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R Z7045 u104 104),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u91 Z546 91),Z5093,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1254,(R Z6464 u104 104),Z1254,Z1254⟩,⟨(R Z2355 u38 38),Z7256,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3313⟩,⟨⟨(R u30 Z688 30),Z5415,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u30 Z1503 30),Z6725,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R u121 Z2519 121),Z7487,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3868,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z817,Z5874,Z817,Z817⟩,⟨(R u99 (R Z1814 u97 97) 99),Z6911,(R u99 (R Z1814 u97 97) 99),(R u99 (R Z1814 u97 97) 99)⟩,(R (R Z2909 u104 104) u119 119)⟩,⟨⟨Z391,(R (R Z4822 u8 8) u56 56),Z391,Z391⟩,⟨Z1111,Z6170,Z1111,Z1111⟩,⟨Z2150,Z7077,Z2150,Z2150⟩,Z3179⟩,⟨⟨(R Z588 u44 44),(R Z5134 u56 56),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1357 u82 82),(R (R Z6542 u44 44) u108 108),(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨Z2386,(R (R Z7300 u44 44) u108 108),Z2386,Z2386⟩,Z3372⟩,⟨⟨(R Z720 u94 94),(R Z5469 u56 56),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u30 Z1519 30),Z6749,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R Z2592 u82 82),Z7679,(R Z2592 u82 82),(R Z2592 u82 82)⟩,Z3635⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4127,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u18 Z898 18),Z5990,(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R u37 Z1882 37),Z6941,(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u65 Z443 65),(R (R Z4879 u8 8) u56 56),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u85 Z1175 85),Z6224,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u99 Z2211 99),(R Z7151 u104 104),(R u99 Z2211 99),(R u99 Z2211 99)⟩,(R u55 Z3220 55)⟩,⟨⟨Z618,Z5191,Z618,Z618⟩,⟨(R u91 Z1388 91),(R Z6610 u104 104),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2421,(R Z7376 u104 104),Z2421,Z2421⟩,Z3417⟩,⟨⟨Z744,(R Z5583 u56 56),Z744,Z744⟩,⟨(R u91 Z1585 91),Z6776,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2692 116),(R Z7803 u104 104),(R u116 Z2692 116),(R u116 Z2692 116)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3764,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z772,Z5670,Z772,Z772⟩,⟨Z1649,(R Z6860 u104 104),Z1649,Z1649⟩,(R (R Z2774 u38 38) u56 56)⟩,⟨⟨Z285,(R Z4756 u8 8),Z285,Z285⟩,⟨(R u18 Z1003 18),Z6034,(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨(R u55 (R u37 Z1961 37) 55),(R (R Z7016 u44 44) u108 108),(R u55 (R u37 Z1961 37) 55),(R u55 (R u37 Z1961 37) 55)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z507,(R Z5017 u56 56),Z507,Z507⟩,⟨Z1238,(R Z6317 u104 104),Z1238,Z1238⟩,⟨Z2329,(R (R Z7195 u44 44) u108 108),Z2329,Z2329⟩,(R Z3285 u56 56)⟩,⟨⟨Z676,Z5351,Z676,Z676⟩,⟨(R u91 Z1427 91),Z6663,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2465,(R Z7462 u104 104),Z2465,Z2465⟩,Z3495⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3824,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R Z803 u8 8),Z5805,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R Z1735 u38 38),(R Z6893 u104 104),(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2805⟩,⟨⟨(R Z347 u69 69),(R Z4792 u8 8),(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u85 Z1083 85),Z6106,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u121 Z2093 121),Z7050,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u91 Z555 91),Z5100,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z6468 u44 44) u108 108),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2367,(R Z7269 u104 104),Z2367,Z2367⟩,Z3317⟩,⟨⟨Z698,Z5434,Z698,Z698⟩,⟨(R u30 Z1507 30),Z6731,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2541,Z7647,Z2541,Z2541⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3881,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z826,Z5954,Z826,Z826⟩,⟨Z1831,Z6917,Z1831,Z1831⟩,(R u121 Z2930 121)⟩,⟨⟨(R Z402 u104 104),(R (R Z4834 u8 8) u56 56),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u30 Z1115 30),Z6186,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z2162,(R (R Z7111 u44 44) u108 108),Z2162,Z2162⟩,Z3195⟩,⟨⟨Z592,Z5146,Z592,Z592⟩,⟨(R u27 Z1367 27),Z6549,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2394,(R Z7335 u104 104),Z2394,Z2394⟩,Z3378⟩,⟨⟨Z724,(R Z5484 u56 56),Z724,Z724⟩,⟨(R u30 Z1524 30),(R (R Z6757 u44 44) u108 108),(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R u116 (R u99 Z2630 99) 116),(R Z7747 u104 104),(R u116 (R u99 Z2630 99) 116),(R u116 (R u99 Z2630 99) 116)⟩,Z3652⟩⟩,⟨⟨⟨Z179,Z4363,Z179,Z179⟩,⟨(R u18 Z907 18),(R Z5998 u104 104),(R u18 Z907 18),(R u18 Z907 18)⟩,⟨(R u101 Z1889 101),(R Z6974 u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u121 Z2973 121)⟩,⟨⟨Z459,(R (R Z4899 u8 8) u56 56),Z459,Z459⟩,⟨(R u85 Z1186 85),Z6247,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u37 Z2278 37),(R (R Z7157 u44 44) u108 108),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3247⟩,⟨⟨Z642,(R Z5218 u56 56),Z642,Z642⟩,⟨(R u91 Z1393 91),(R (R Z6629 u44 44) u108 108),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2432,(R (R Z7382 u44 44) u108 108),Z2432,Z2432⟩,Z3437⟩,⟨⟨Z751,(R Z5594 u56 56),Z751,Z751⟩,⟨(R u91 Z1592 91),Z6788,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2697 116),(R Z7811 u104 104),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3746,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z757,Z5619,Z757,Z757⟩,⟨(R u30 Z1608 30),Z6823,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u37 Z2706 37),(R (R Z7826 u44 44) u108 108),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z191,(R Z4733 u8 8),Z191,Z191⟩,⟨(R u91 Z964 91),(R (R Z6003 u44 44) u108 108),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1901 101),(R Z6993 u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2979 121)⟩,⟨⟨Z481,Z4908,Z481,Z481⟩,⟨Z1203,(R (R Z6266 u44 44) u108 108),Z1203,Z1203⟩,⟨Z2299,Z7166,Z2299,Z2299⟩,(R Z3263 u119 119)⟩,⟨⟨Z660,Z5314,Z660,Z660⟩,⟨(R u27 Z1399 27),(R (R Z6634 u44 44) u108 108),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2439,(R Z7426 u104 104),Z2439,Z2439⟩,Z3449⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3791,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z777,Z5719,Z777,Z777⟩,⟨(R Z1654 u94 94),(R (R Z6868 u44 44) u108 108),(R Z1654 u94 94),(R Z1654 u94 94)⟩,Z2781⟩,⟨⟨(R Z296 u69 69),(R Z4767 u8 8),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1032,Z6062,Z1032,Z1032⟩,⟨(R u101 (R u99 Z1995 99) 101),Z7024,(R u101 (R u99 Z1995 99) 101),(R u101 (R u99 Z1995 99) 101)⟩,(R u116 Z3096 116)⟩,⟨⟨(R u27 Z515 27),Z5075,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1247,Z6329,Z1247,Z1247⟩,⟨Z2342,(R Z7230 u104 104),Z2342,Z2342⟩,Z3301⟩,⟨⟨(R u30 Z681 30),Z5372,(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u30 Z1450 30),Z6713,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R Z2485 u104 104),(R (R Z7471 u44 44) u108 108),(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3840,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z809,Z5850,Z809,Z809⟩,⟨(R Z1759 u97 97),Z6900,(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R (R u55 Z2830 55) u56 56)⟩,⟨⟨Z380,(R Z4800 u8 8),Z380,Z380⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z6139 u104 104),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z2117,(R (R Z7061 u44 44) u108 108),Z2117,Z2117⟩,Z3166⟩,⟨⟨Z567,Z5117,Z567,Z567⟩,⟨Z1307,Z6482,Z1307,Z1307⟩,⟨Z2377,(R (R Z7277 u44 44) u108 108),Z2377,Z2377⟩,Z3340⟩,⟨⟨Z706,Z5442,Z706,Z706⟩,⟨(R u30 Z1512 30),(R Z6740 u104 104),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R u116 Z2568 116),(R Z7664 u104 104),(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3603⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3890,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u18 (R u1 Z840 1) 18),Z5963,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,⟨(R u116 (R u99 Z1847 99) 116),Z6926,(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u1 Z408 1),(R Z4847 u8 8),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1147 u82 82) u94 94),(R (R Z6205 u44 44) u108 108),(R (R Z1147 u82 82) u94 94),(R (R Z1147 u82 82) u94 94)⟩,⟨(R Z2167 u108 108),(R (R Z7130 u44 44) u108 108),(R Z2167 u108 108),(R Z2167 u108 108)⟩,(R Z3206 u94 94)⟩,⟨⟨Z605,Z5175,Z605,Z605⟩,⟨(R u91 Z1379 91),(R (R (R Z6601 u44 44) u104 104) u108 108),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2406,(R (R Z7355 u44 44) u108 108),Z2406,Z2406⟩,Z3386⟩,⟨⟨Z732,(R Z5504 u56 56),Z732,Z732⟩,⟨(R u27 Z1560 27),Z6764,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2679 116),Z7754,(R u116 Z2679 116),(R u116 Z2679 116)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3752,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z761,Z5636,Z761,Z761⟩,⟨(R u30 Z1621 30),(R (R Z6841 u44 44) u108 108),(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨(R u101 Z2732 101),Z7841,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4741 u8 8),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z980 91),Z6009,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1938 101),Z6998,(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z486,(R Z4933 u56 56),Z486,Z486⟩,⟨(R (R Z1224 u8 8) u56 56),Z6273,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u101 Z2311 101),(R (R Z7181 u44 44) u108 108),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3268⟩,⟨⟨(R Z669 u69 69),Z5320,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1404 27),(R (R Z6642 u44 44) u108 108),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2449,Z7431,Z2449,Z2449⟩,Z3470⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3813,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z787,Z5737,Z787,Z787⟩,⟨(R Z1658 u94 94),Z6875,(R Z1658 u94 94),(R Z1658 u94 94)⟩,Z2797⟩,⟨⟨(R Z322 u8 8),(R Z4777 u8 8),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R Z1036 u82 82),(R (R Z6074 u44 44) u108 108),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R (R Z2033 u8 8) u38 38),Z7037,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u57 Z3117 57)⟩,⟨⟨(R u27 Z531 27),Z5089,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1251,Z6454,Z1251,Z1251⟩,⟨(R Z2351 u38 38),(R Z7249 u104 104),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3310⟩,⟨⟨(R u30 Z685 30),Z5401,(R u30 Z685 30),(R u30 Z685 30)⟩,⟨(R Z1496 u94 94),Z6721,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u57 Z2499 57),Z7478,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3861,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z814,(R Z5869 u56 56),Z814,Z814⟩,⟨(R Z1763 u97 97),Z6907,(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R u116 Z2898 116)⟩,⟨⟨Z385,(R Z4811 u8 8),Z385,Z385⟩,⟨(R u18 Z1108 18),(R (R Z6144 u44 44) u108 108),(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨Z2135,(R Z7074 u104 104),Z2135,Z2135⟩,(R u30 Z3173 30)⟩,⟨⟨Z582,Z5126,Z582,Z582⟩,⟨(R (R Z1354 u82 82) u94 94),(R Z6539 u104 104),(R (R Z1354 u82 82) u94 94),(R (R Z1354 u82 82) u94 94)⟩,⟨Z2381,Z7284,Z2381,Z2381⟩,Z3352⟩,⟨⟨Z715,Z5457,Z715,Z715⟩,⟨(R u30 Z1516 30),Z6745,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R u116 Z2579 116),(R (R Z7672 u44 44) u108 108),(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3620⟩⟩,⟨⟨⟨Z161,(R (R Z4033 u8 8) u56 56),Z161,Z161⟩,⟨(R u18 Z887 18),Z5970,(R u18 Z887 18),(R u18 Z887 18)⟩,⟨(R u37 Z1879 37),Z6936,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z2941 121)⟩,⟨⟨Z429,(R (R Z4864 u8 8) u56 56),Z429,Z429⟩,⟨(R u55 Z1158 55),Z6210,(R u55 Z1158 55),(R u55 Z1158 55)⟩,⟨(R (R Z2195 u35 35) u44 44),(R (R (R Z7145 u44 44) u104 104) u108 108),(R (R Z2195 u35 35) u44 44),(R (R Z2195 u35 35) u44 44)⟩,(R Z3210 u94 94)⟩,⟨⟨(R Z614 u108 108),(R Z5188 u56 56),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u91 Z1384 91),(R Z6605 u104 104),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2414,(R (R (R Z7370 u44 44) u104 104) u108 108),Z2414,Z2414⟩,Z3412⟩,⟨⟨Z738,Z5535,Z738,Z738⟩,⟨(R u27 Z1572 27),(R (R Z6772 u44 44) u108 108),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u116 Z2686 116),(R (R (R Z7798 u44 44) u104 104) u108 108),(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3760,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z768,(R Z5649 u56 56),Z768,Z768⟩,⟨Z1640,(R (R (R Z6856 u44 44) u104 104) u108 108),Z1640,Z1640⟩,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z4752 u8 8),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u18 Z992 18),Z6025,(R u18 Z992 18),(R u18 Z992 18)⟩,⟨(R Z1957 u104 104),(R Z7011 u104 104),(R Z1957 u104 104),(R Z1957 u104 104)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z498,(R Z4962 u56 56),Z498,Z498⟩,⟨Z1233,Z6301,Z1233,Z1233⟩,⟨(R u101 Z2320 101),Z7190,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3276⟩,⟨⟨Z673,Z5341,Z673,Z673⟩,⟨(R u91 Z1424 91),(R (R Z6651 u44 44) u108 108),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2456 u44 44),Z7450,(R Z2456 u44 44),(R Z2456 u44 44)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3818,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z799 u8 8),(R Z5757 u56 56),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1712,Z6886,Z1712,Z1712⟩,Z2802⟩,⟨⟨Z332,(R Z4786 u8 8),Z332,Z332⟩,⟨(R u85 Z1073 85),Z6078,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u57 Z2067 57),(R (R Z7046 u44 44) u108 108),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u91 Z548 91),Z5095,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z6465 u44 44) u108 108),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2358,(R (R (R Z7265 u44 44) u104 104) u108 108),Z2358,Z2358⟩,Z3314⟩,⟨⟨Z689,Z5417,Z689,Z689⟩,⟨(R u30 Z1504 30),Z6726,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R u121 Z2523 121),(R Z7644 u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3575⟩⟩,⟨⟨⟨(R Z113 u35 35),Z3875,(R Z113 u35 35),(R Z113 u35 35)⟩,⟨Z818,Z5894,Z818,Z818⟩,⟨(R u99 (R Z1815 u97 97) 99),Z6912,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,(R u57 Z2918 57)⟩,⟨⟨Z393,(R Z4826 u8 8),Z393,Z393⟩,⟨(R u30 (R u18 Z1112 18) 30),Z6173,(R u30 (R u18 Z1112 18) 30),(R u30 (R u18 Z1112 18) 30)⟩,⟨Z2152,Z7079,Z2152,Z2152⟩,Z3186⟩,⟨⟨(R Z589 u44 44),Z5136,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R (R Z1358 u82 82) u94 94),(R (R Z6543 u44 44) u108 108),(R (R Z1358 u82 82) u94 94),(R (R Z1358 u82 82) u94 94)⟩,⟨Z2388,Z7301,Z2388,Z2388⟩,Z3373⟩,⟨⟨(R Z721 u94 94),Z5474,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u30 Z1520 30),Z6752,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2594,(R (R (R Z7741 u44 44) u104 104) u108 108),Z2594,Z2594⟩,Z3637⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z4175 u56 56),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u18 Z904 18),Z5991,(R u18 Z904 18),(R u18 Z904 18)⟩,⟨(R u37 Z1883 37),Z6943,(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u65 Z447 65),(R (R Z4885 u8 8) u56 56),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u85 Z1176 85),Z6229,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u99 Z2214 99),(R (R Z7152 u44 44) u108 108),(R u99 Z2214 99),(R u99 Z2214 99)⟩,Z3234⟩,⟨⟨Z634,Z5192,Z634,Z634⟩,⟨(R u91 Z1389 91),(R Z6611 u104 104),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2427,(R (R Z7377 u44 44) u108 108),Z2427,Z2427⟩,Z3420⟩,⟨⟨Z747,Z5587,Z747,Z747⟩,⟨(R u91 Z1586 91),Z6783,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2694 116),(R Z7805 u104 104),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3765,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z773,(R Z5689 u56 56),Z773,Z773⟩,⟨Z1650,(R Z6862 u104 104),Z1650,Z1650⟩,(R (R Z2776 u38 38) u56 56)⟩,⟨⟨Z287,(R Z4757 u8 8),Z287,Z287⟩,⟨(R Z1014 u52 52),Z6038,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u37 Z1962 37),(R (R Z7017 u44 44) u108 108),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R Z3074 u52 52)⟩,⟨⟨Z508,(R Z5038 u56 56),Z508,Z508⟩,⟨Z1241,(R Z6318 u104 104),Z1241,Z1241⟩,⟨Z2332,Z7196,Z2332,Z2332⟩,(R Z3288 u56 56)⟩,⟨⟨(R u30 Z677 30),Z5352,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u91 Z1428 91),Z6669,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2471,(R Z7463 u104 104),Z2471,Z2471⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3825,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z805,(R Z5819 u56 56),Z805,Z805⟩,⟨(R Z1737 u38 38),(R (R Z6894 u44 44) u108 108),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u55 Z2821 55)⟩,⟨⟨(R Z348 u69 69),(R (R Z4795 u8 8) u56 56),(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z6112,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u121 Z2102 121),Z7052,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u91 Z557 91),Z5101,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6469,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2368,(R Z7271 u104 104),Z2368,Z2368⟩,Z3319⟩,⟨⟨Z699,Z5436,Z699,Z699⟩,⟨(R u30 Z1508 30),Z6732,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R u18 Z2548 18),Z7649,(R u18 Z2548 18),(R u18 Z2548 18)⟩,Z3589⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3882,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z827,Z5956,Z827,Z827⟩,⟨(R (R (R Z1839 u35 35) u44 44) u52 52),Z6920,(R (R (R Z1839 u35 35) u44 44) u52 52),(R (R (R Z1839 u35 35) u44 44) u52 52)⟩,(R u121 Z2931 121)⟩,⟨⟨(R Z403 u104 104),(R Z4836 u8 8),(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R u85 Z1124 85),Z6187,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z2163,Z7112,Z2163,Z2163⟩,Z3196⟩,⟨⟨Z593,Z5155,Z593,Z593⟩,⟨(R u27 Z1368 27),Z6550,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2398,(R (R Z7336 u44 44) u108 108),Z2398,Z2398⟩,Z3380⟩,⟨⟨Z726,(R Z5490 u56 56),Z726,Z726⟩,⟨(R u30 Z1525 30),Z6758,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u116 Z2674 116),(R (R Z7748 u44 44) u108 108),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3654⟩⟩,⟨⟨⟨Z181,(R Z4539 u56 56),Z181,Z181⟩,⟨(R u18 Z908 18),(R Z5999 u104 104),(R u18 Z908 18),(R u18 Z908 18)⟩,⟨(R u101 Z1891 101),(R (R Z6975 u44 44) u108 108),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 Z2975 121)⟩,⟨⟨Z463,(R (R Z4900 u8 8) u56 56),Z463,Z463⟩,⟨(R u85 Z1188 85),Z6254,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u37 Z2285 37),Z7158,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R Z3258 u119 119)⟩,⟨⟨Z643,(R Z5243 u56 56),Z643,Z643⟩,⟨Z1394,(R (R Z6630 u44 44) u108 108),Z1394,Z1394⟩,⟨Z2434,Z7383,Z2434,Z2434⟩,Z3439⟩,⟨⟨Z752,Z5601,Z752,Z752⟩,⟨(R u91 Z1596 91),Z6790,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2698 116),(R (R Z7818 u44 44) u108 108),(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3747,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z758,(R Z5621 u56 56),Z758,Z758⟩,⟨Z1615,Z6824,Z1615,Z1615⟩,⟨(R u37 Z2708 37),(R (R Z7831 u44 44) u108 108),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z192,(R Z4734 u8 8),Z192,Z192⟩,⟨(R u91 Z967 91),(R (R Z6004 u44 44) u108 108),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),(R (R Z6994 u44 44) u108 108),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩,(R u121 Z2980 121)⟩,⟨⟨Z482,Z4914,Z482,Z482⟩,⟨Z1206,(R (R Z6267 u44 44) u108 108),Z1206,Z1206⟩,⟨(R u101 Z2304 101),Z7176,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3264⟩,⟨⟨(R Z665 u69 69),Z5315,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1400 27),(R (R Z6635 u44 44) u108 108),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2443,(R (R Z7427 u44 44) u108 108),Z2443,Z2443⟩,Z3462⟩⟩,⟨⟨⟨Z35,Z3792,Z35,Z35⟩,⟨Z780,(R Z5734 u56 56),Z780,Z780⟩,⟨(R Z1655 u94 94),Z6869,(R Z1655 u94 94),(R Z1655 u94 94)⟩,Z2784⟩,⟨⟨(R Z297 u69 69),(R Z4769 u8 8),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u116 Z1033 116),Z6063,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u101 (R u99 Z1997 99) 101),Z7026,(R u101 (R u99 Z1997 99) 101),(R u101 (R u99 Z1997 99) 101)⟩,(R Z3101 u108 108)⟩,⟨⟨(R u27 Z518 27),Z5076,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1248,Z6337,Z1248,Z1248⟩,⟨Z2345,(R (R Z7231 u44 44) u108 108),Z2345,Z2345⟩,Z3303⟩,⟨⟨Z682,(R Z5386 u56 56),Z682,Z682⟩,⟨(R Z1473 u21 21),Z6714,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R (R Z2486 u104 104) u108 108),(R (R Z7473 u44 44) u108 108),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3841,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z810,Z5851,Z810,Z810⟩,⟨(R Z1760 u97 97),Z6901,(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R (R u55 Z2831 55) u56 56)⟩,⟨⟨Z381,(R Z4801 u8 8),Z381,Z381⟩,⟨Z1095,(R Z6140 u104 104),Z1095,Z1095⟩,⟨Z2122,Z7063,Z2122,Z2122⟩,(R u30 Z3167 30)⟩,⟨⟨Z576,Z5118,Z576,Z576⟩,⟨(R u30 (R u18 Z1318 18) 30),Z6483,(R u30 (R u18 Z1318 18) 30),(R u30 (R u18 Z1318 18) 30)⟩,⟨Z2378,Z7278,Z2378,Z2378⟩,Z3341⟩,⟨⟨Z708,Z5443,Z708,Z708⟩,⟨(R u30 Z1513 30),(R (R Z6741 u44 44) u108 108),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R u116 Z2570 116),(R (R Z7667 u44 44) u108 108),(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3604⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3891,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u85 (R u65 Z868 65) 85),Z5965,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u99 Z1848 99),Z6927,(R u99 Z1848 99),(R u99 Z1848 99)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u1 Z411 1),(R Z4853 u8 8),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1148,(R (R Z6206 u44 44) u108 108),Z1148,Z1148⟩,⟨(R Z2169 u108 108),Z7131,(R Z2169 u108 108),(R Z2169 u108 108)⟩,(R Z3207 u94 94)⟩,⟨⟨Z608,Z5176,Z608,Z608⟩,⟨(R u91 Z1380 91),(R (R (R Z6602 u44 44) u104 104) u108 108),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2407,Z7356,Z2407,Z2407⟩,Z3388⟩,⟨⟨Z733,(R Z5505 u56 56),Z733,Z733⟩,⟨(R u27 Z1565 27),Z6767,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2680 116),Z7756,(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3756,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z764,(R Z5639 u56 56),Z764,Z764⟩,⟨(R u30 Z1622 30),Z6842,(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨(R u101 Z2734 101),Z7847,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4744 u8 8),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z985,Z6010,Z985,Z985⟩,⟨(R u101 Z1939 101),Z7000,(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z492,Z4937,Z492,Z492⟩,⟨(R (R Z1225 u8 8) u56 56),Z6282,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u101 Z2313 101),Z7182,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3270⟩,⟨⟨(R Z670 u69 69),(R Z5323 u56 56),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1421 91),(R (R Z6643 u44 44) u108 108),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2450,(R (R Z7446 u44 44) u108 108),Z2450,Z2450⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3814,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z793,(R Z5747 u56 56),Z793,Z793⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6877,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2799⟩,⟨⟨(R Z323 u8 8),(R (R Z4780 u8 8) u56 56),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u85 Z1069 85),(R (R Z6075 u44 44) u108 108),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z7041,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u91 Z541 91),Z5090,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1252,(R Z6461 u104 104),Z1252,Z1252⟩,⟨(R Z2353 u38 38),(R (R Z7250 u44 44) u108 108),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3311⟩,⟨⟨Z686,Z5402,Z686,Z686⟩,⟨(R u30 Z1501 30),(R Z6723 u104 104),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2511,Z7480,Z2511,Z2511⟩,Z3551⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3863,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z815,(R Z5870 u56 56),Z815,Z815⟩,⟨(R u99 (R Z1812 u97 97) 99),(R Z6909 u104 104),(R u99 (R Z1812 u97 97) 99),(R u99 (R Z1812 u97 97) 99)⟩,Z2900⟩,⟨⟨Z387,(R Z4812 u8 8),Z387,Z387⟩,⟨(R u30 Z1109 30),Z6146,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z2137,(R (R Z7075 u44 44) u108 108),Z2137,Z2137⟩,(R u30 Z3174 30)⟩,⟨⟨Z586,Z5127,Z586,Z586⟩,⟨(R (R Z1355 u82 82) u94 94),(R Z6540 u104 104),(R (R Z1355 u82 82) u94 94),(R (R Z1355 u82 82) u94 94)⟩,⟨Z2382,Z7286,Z2382,Z2382⟩,Z3353⟩,⟨⟨(R Z718 u94 94),(R Z5460 u56 56),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u30 Z1517 30),Z6747,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨(R u116 Z2581 116),Z7673,(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3632⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4035 u8 8) u56 56),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u18 Z894 18),Z5981,(R u18 Z894 18),(R u18 Z894 18)⟩,⟨(R u37 Z1880 37),(R (R Z6939 u44 44) u108 108),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z437 65),(R Z4870 u8 8),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u55 Z1167 55),Z6213,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u99 Z2207 99),(R Z7146 u104 104),(R u99 Z2207 99),(R u99 Z2207 99)⟩,Z3211⟩,⟨⟨(R Z616 u108 108),(R Z5189 u56 56),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1385 91),(R Z6606 u104 104),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2415,(R Z7371 u104 104),Z2415,Z2415⟩,Z3413⟩,⟨⟨Z739,(R Z5538 u56 56),Z739,Z739⟩,⟨(R u91 Z1580 91),Z6773,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2688 116),(R (R (R Z7800 u44 44) u104 104) u108 108),(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3762,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z770,Z5656,Z770,Z770⟩,⟨Z1641,(R Z6857 u104 104),Z1641,Z1641⟩,Z2753⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R Z4753 u8 8),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u18 Z1000 18),Z6026,(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨Z1958,(R Z7013 u104 104),Z1958,Z1958⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z501,Z4965,Z501,Z501⟩,⟨Z1235,Z6309,Z1235,Z1235⟩,⟨(R u101 Z2322 101),Z7192,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3277⟩,⟨⟨(R u30 Z674 30),Z5345,(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R u91 Z1425 91),Z6654,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2458 u44 44),Z7452,(R Z2458 u44 44),(R Z2458 u44 44)⟩,Z3491⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3820,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R Z801 u8 8),(R Z5770 u56 56),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1726,Z6889,Z1726,Z1726⟩,Z2803⟩,⟨⟨Z334,(R Z4787 u8 8),Z334,Z334⟩,⟨(R u85 Z1077 85),Z6081,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u57 Z2070 57),Z7047,(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u91 Z550 91),Z5096,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z6466 u44 44) u108 108),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2359,(R Z7266 u104 104),Z2359,Z2359⟩,Z3315⟩,⟨⟨(R u30 Z690 30),Z5431,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u30 Z1505 30),Z6728,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R u121 Z2525 121),(R (R Z7645 u44 44) u108 108),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3876,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z820,(R (R Z5926 u44 44) u108 108),Z820,Z820⟩,⟨(R u99 (R Z1817 u97 97) 99),Z6914,(R u99 (R Z1817 u97 97) 99),(R u99 (R Z1817 u97 97) 99)⟩,(R u57 Z2925 57)⟩,⟨⟨Z396,(R Z4827 u8 8),Z396,Z396⟩,⟨(R u30 (R u18 Z1113 18) 30),Z6176,(R u30 (R u18 Z1113 18) 30),(R u30 (R u18 Z1113 18) 30)⟩,⟨Z2160,Z7108,Z2160,Z2160⟩,Z3187⟩,⟨⟨(R Z590 u44 44),Z5141,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u27 Z1362 27),(R (R Z6544 u44 44) u108 108),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2389,Z7304,Z2389,Z2389⟩,Z3375⟩,⟨⟨(R Z722 u94 94),(R Z5477 u56 56),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u30 Z1521 30),Z6754,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R (R Z2618 u35 35) u52 52),(R Z7742 u104 104),(R (R Z2618 u35 35) u52 52),(R (R Z2618 u35 35) u52 52)⟩,Z3639⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z4353 u56 56),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u18 Z905 18),Z5992,(R u18 Z905 18),(R u18 Z905 18)⟩,⟨(R u37 Z1885 37),Z6945,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u65 Z450 65),(R (R Z4890 u8 8) u56 56),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u85 Z1177 85),Z6233,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R Z2219 u108 108),(R (R Z7153 u44 44) u108 108),(R Z2219 u108 108),(R Z2219 u108 108)⟩,Z3240⟩,⟨⟨Z639,Z5195,Z639,Z639⟩,⟨(R u91 Z1390 91),(R Z6618 u104 104),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2429,(R (R Z7378 u44 44) u108 108),Z2429,Z2429⟩,Z3432⟩,⟨⟨Z749,Z5588,Z749,Z749⟩,⟨(R u91 Z1590 91),(R (R Z6786 u44 44) u108 108),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2695 116),(R Z7807 u104 104),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3773,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z774,Z5691,Z774,Z774⟩,⟨Z1651,(R (R Z6863 u44 44) u108 108),Z1651,Z1651⟩,(R (R Z2777 u38 38) u56 56)⟩,⟨⟨Z290,(R Z4758 u8 8),Z290,Z290⟩,⟨Z1021,Z6041,Z1021,Z1021⟩,⟨(R u55 (R u37 Z1972 37) 55),(R (R Z7019 u44 44) u108 108),(R u55 (R u37 Z1972 37) 55),(R u55 (R u37 Z1972 37) 55)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨Z509,Z5041,Z509,Z509⟩,⟨Z1243,(R (R Z6321 u44 44) u108 108),Z1243,Z1243⟩,⟨Z2335,Z7199,Z2335,Z2335⟩,Z3294⟩,⟨⟨Z678,Z5361,Z678,Z678⟩,⟨(R u91 Z1430 91),Z6671,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2477,(R Z7467 u104 104),Z2477,Z2477⟩,Z3508⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3830,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z806,(R Z5847 u56 56),Z806,Z806⟩,⟨Z1752,Z6895,Z1752,Z1752⟩,(R u55 Z2826 55)⟩,⟨⟨(R Z349 u69 69),(R Z4796 u8 8),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z6130,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u121 Z2106 121),Z7056,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z3150 121)⟩,⟨⟨Z560,Z5102,Z560,Z560⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6473,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2371,(R (R Z7272 u44 44) u108 108),Z2371,Z2371⟩,Z3321⟩,⟨⟨Z701,Z5437,Z701,Z701⟩,⟨(R u30 Z1509 30),Z6733,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u18 Z2559 18),(R (R (R Z7660 u44 44) u104 104) u108 108),(R u18 Z2559 18),(R u18 Z2559 18)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3883,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z828,Z5958,Z828,Z828⟩,⟨(R (R Z1841 u35 35) u52 52),Z6922,(R (R Z1841 u35 35) u52 52),(R (R Z1841 u35 35) u52 52)⟩,(R u121 Z2933 121)⟩,⟨⟨(R Z404 u104 104),(R Z4837 u8 8),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R u85 Z1125 85),Z6194,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R Z2164 u108 108),Z7113,(R Z2164 u108 108),(R Z2164 u108 108)⟩,Z3198⟩,⟨⟨Z596,Z5158,Z596,Z596⟩,⟨(R u27 Z1369 27),Z6558,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2401,Z7338,Z2401,Z2401⟩,Z3382⟩,⟨⟨Z728,Z5492,Z728,Z728⟩,⟨(R u30 Z1526 30),Z6759,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u116 Z2675 116),(R (R Z7749 u44 44) u108 108),(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3656⟩⟩,⟨⟨⟨Z188,(R Z4635 u56 56),Z188,Z188⟩,⟨(R u18 Z909 18),(R Z6000 u104 104),(R u18 Z909 18),(R u18 Z909 18)⟩,⟨(R u101 Z1892 101),Z6976,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u121 Z2976 121)⟩,⟨⟨Z471,(R Z4902 u8 8),Z471,Z471⟩,⟨(R Z1199 u119 119),(R Z6261 u104 104),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u37 Z2290 37),Z7160,(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R Z3259 u119 119)⟩,⟨⟨Z647,Z5261,Z647,Z647⟩,⟨(R u27 Z1395 27),(R (R Z6631 u44 44) u108 108),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2435,Z7385,Z2435,Z2435⟩,Z3441⟩,⟨⟨Z753,(R Z5604 u56 56),Z753,Z753⟩,⟨(R u91 Z1597 91),Z6819,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2699 116),(R (R Z7820 u44 44) u108 108),(R u116 Z2699 116),(R u116 Z2699 116)⟩,Z3741⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34656 ok34656)
