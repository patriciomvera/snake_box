import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s40073 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457321) (lf 8560027918612425900046) (lf 57349)) (node (lf 99517413499043) (lf 138548666662936) (lf 1071986468451106924) (lf 99517413499043)) (node (lf 1581121) (lf 8412499018511429255212) (lf 1581121) (lf 1581121)) (node (lf 57731273498665) (lf 17181892736) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 900812293645844612) (lf 3309933) (lf 8560081968405024210970) (lf 900812293645844612)) (node (lf 59926672416781) (lf 139649654702126) (lf 59926672416781) (lf 59926672416781)) (node (lf 1794243) (lf 8486457139288823463994) (lf 1794243) (lf 1794243)) (node (lf 17114718443) (lf 1153051258992459884) (lf 17114718443) (lf 17114718443))) (node (node (lf 10671546503) (lf 1008889888743620632) (lf 8560289137286418513952) (lf 10671546503)) (node (lf 1532083) (lf 7895981166252251250712) (lf 1532083) (lf 1532083)) (node (lf 8120967255) (lf 1112479277041090568) (lf 8120967255) (lf 8120967255)) (node (lf 974951) (lf 8707655911099364409352) (lf 974951) (lf 974951))) (node (node (lf 88521357615247) (lf 954865384912748602) (lf 140750642741316) (lf 88521357615247)) (node (lf 35738222026797) (lf 9150593952646429409308) (lf 35738222026797) (lf 35738222026797)) (node (lf 9371954918371161129118) (lf 846761396367941658) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70927023841345) (lf 103363488743436) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1335443) (lf 3359035) (lf 8560081961807954444302) (lf 1335443)) (node (lf 8412526040113757855876) (lf 92369580261406) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115557105825) (lf 9298023798844391161900) (lf 106115557105825) (lf 106115557105825)) (node (lf 15638241449) (lf 1112496872717058108) (lf 15638241449) (lf 15638241449))) (node (node (lf 774704907278172292) (lf 3375485) (lf 1062970468674142234) (lf 774704907278172292)) (node (lf 1062952877965025444) (lf 125357211287616) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1695823) (lf 9298167925027583557696) (lf 1695823) (lf 1695823)) (node (lf 17248919785) (lf 9445363544462503018504) (lf 17248919785) (lf 17248919785))) (node (node (lf 50029859676187) (lf 963877533110681628) (lf 140748495257636) (lf 50029859676187)) (node (lf 93696104730989123072213014) (lf 7895918118056491204636) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14832853147) (lf 1153057303420731400) (lf 14832853147) (lf 14832853147)) (node (lf 8523833403) (lf 8560289124092278980616) (lf 8523833403) (lf 8523833403))) (node (node (lf 8191210140627843104910) (lf 126457260564582) (lf 7231970450385677025328) (lf 8191210140627843104910)) (node (lf 68723570810925) (lf 8264916051025648255006) (lf 68723570810925) (lf 68723570810925)) (node (lf 141302345474209) (lf 16577200160) (lf 141302345474209) (lf 141302345474209)) (node (lf 17249067233) (lf 8560136003903971360780) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 11074117765) (lf 3293509) (lf 8560289127390813863950) (lf 11074117765)) (node (lf 26940786647049) (lf 102265856147496) (lf 26940786647049) (lf 26940786647049)) (node (lf 1613893) (lf 9150593961442522431532) (lf 1613893) (lf 1613893)) (node (lf 16040943843) (lf 1062957276212330564) (lf 16040943843) (lf 16040943843))) (node (node (lf 1237139) (lf 11678081070) (lf 990882088712699936) (lf 1237139)) (node (lf 1071961176731410598) (lf 136353669906516) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 15101173961) (lf 1144050658216755320) (lf 15101173961) (lf 15101173961)) (node (lf 2007219) (lf 8191047997842755108872) (lf 2007219) (lf 2007219))) (node (node (lf 33537319477275) (lf 109964250382376) (lf 9445615761434799013924) (lf 33537319477275)) (node (lf 4362543157) (lf 7822194192156302082076) (lf 4362543157) (lf 4362543157)) (node (lf 139103322218701) (lf 1112511163147206668) (lf 139103322218701) (lf 139103322218701)) (node (lf 139105067180253) (lf 8707502790911056789516) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10625756967207516225560) (lf 1117010368419266646) (lf 8781713125362212110384) (lf 10625756967207516225560)) (node (lf 139101174472885) (lf 8412499016312405999656) (lf 139101174472885) (lf 139101174472885)) (node (lf 107598678076773038304280612) (lf 882803944261713956) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3252619) (lf 9445732841830971326476) (lf 3252619) (lf 3252619)))) (node (node (node (lf 747680011046158471) (lf 3342681) (lf 6936714446720102334490) (lf 747680011046158471)) (node (lf 128104447385737) (lf 116559775957036) (lf 128104447385737) (lf 128104447385737)) (node (lf 13490495625) (lf 1026930677881012270) (lf 13490495625) (lf 13490495625)) (node (lf 139104127639725) (lf 1062971565098647603) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14295670937) (lf 16644137080) (lf 8781442900588476366880) (lf 14295670937)) (node (lf 106114751783085) (lf 139653278580836) (lf 106114751783085) (lf 106114751783085)) (node (lf 14832804051) (lf 9371981940512506298464) (lf 14832804051) (lf 14832804051)) (node (lf 8389566549) (lf 8707601867903835865096) (lf 8389566549) (lf 8389566549))) (node (node (lf 14832378013) (lf 1116987274916986924) (lf 127555160834096) (lf 14832378013)) (node (lf 16711622809) (lf 8265006121918684200988) (lf 16711622809) (lf 16711622809)) (node (lf 105785658228184424664186958) (lf 120958292705294) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 9445872510601273245884) (lf 8191075021639542636556) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1008911880453062808) (lf 1144050654123114616) (lf 8707863109667572662340) (lf 1008911880453062808)) (node (lf 8523358271) (lf 7896161319033439420456) (lf 8523358271) (lf 8523358271)) (node (lf 9003074085041039229124) (lf 1802291) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3162383) (lf 6051252710184853962766) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1106053) (lf 3211569) (lf 96766553096206) (lf 1106053)) (node (lf 95119098552453) (lf 94568469331996) (lf 8781695136252470034526) (lf 95119098552453)) (node (lf 35737953509409) (lf 9150395803058917769260) (lf 35737953509409) (lf 35737953509409)) (node (lf 1621353597059760168) (lf 120958090633264) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 106507) (lf 3285391) (lf 990895282449776666) (lf 106507)) (node (lf 59927477723149) (lf 138550545711156) (lf 59927477723149) (lf 59927477723149)) (node (lf 1925259) (lf 9298185936127558189114) (lf 1925259) (lf 1925259)) (node (lf 17114718415) (lf 5239505895649074839560) (lf 17114718415) (lf 17114718415))) (node (node (lf 1253401) (lf 1035935126880305176) (lf 9445777888822361391136) (lf 1253401)) (node (lf 11363464596172608782372) (lf 963880281621315608) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 6510256153) (lf 806241099449761800) (lf 6510256153) (lf 6510256153)) (node (lf 2023655) (lf 8781496930589865377800) (lf 2023655) (lf 2023655))) (node (node (lf 122606352326807) (lf 963875882702389312) (lf 15973711982) (lf 122606352326807)) (node (lf 33539064504349) (lf 9150611967044938924060) (lf 33539064504349) (lf 33539064504349)) (node (lf 8657838175) (lf 999883785980239898) (lf 8657838175) (lf 8657838175)) (node (lf 70926889590881) (lf 127552744914956) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1089541) (lf 3522875) (lf 8560136005003482988558) (lf 1089541)) (node (lf 11342766243) (lf 105563719991326) (lf 11342766243) (lf 11342766243)) (node (lf 141300197695665) (lf 1035937877001551916) (lf 141300197695665) (lf 141300197695665)) (node (lf 16712016041) (lf 999902477677985843) (lf 16712016041) (lf 16712016041))) (node (node (lf 7527046286980775231620) (lf 3539325) (lf 8707863086577828479002) (lf 7527046286980775231620)) (node (lf 8707709976289488437388) (lf 139650862661696) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449862223) (lf 9298276011418640646208) (lf 7449862223) (lf 7449862223)) (node (lf 17248919729) (lf 6936615357632695353352) (lf 17248919729) (lf 17248919729))) (node (node (lf 85232590957988797898440714) (lf 1116978478823964700) (lf 8191147092427720228900) (lf 85232590957988797898440714)) (node (lf 1515671) (lf 6862945485923151052828) (lf 1515671) (lf 1515671)) (node (lf 14698569883) (lf 1112467182681440268) (lf 14698569883) (lf 14698569883)) (node (lf 16980598971) (lf 8781695088973470040072) (lf 16980598971) (lf 16980598971))) (node (node (lf 18144022470681) (lf 138551888470140) (lf 8560172052492199690288) (lf 18144022470681)) (node (lf 95509714816837451367415836) (lf 9150539910550412492830) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 15504023779) (lf 120957016891424) (lf 15504023779) (lf 15504023779)) (node (lf 141304224751841) (lf 8191237151226128269324) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 13221798021) (lf 3227975) (lf 8707908115977032499214) (lf 13221798021)) (node (lf 57727649128457) (lf 117659019165736) (lf 57727649128457) (lf 57727649128457)) (node (lf 1459221260487139332) (lf 9150611975841031946284) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 68726792478821) (lf 1153029268759904324) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 14161240211) (lf 12886040640) (lf 107762877497376) (lf 14161240211)) (node (lf 1071961176664227982) (lf 126458199326806) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 123159128408264) (lf 9150593983432754987092) (lf 123159128408264) (lf 123159128408264)) (node (lf 2023603) (lf 87970057289736) (lf 2023603) (lf 2023603))) (node (node (lf 10805813403) (lf 1008898684836642856) (lf 8560289139485441769508) (lf 10805813403)) (node (lf 8120705081) (lf 9150359765465805717532) (lf 8120705081) (lf 8120705081)) (node (lf 8265136760400524181660) (lf 1112518859728715788) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 141304224719037) (lf 6493947545257412608012) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 123705863954589) (lf 1117015862219309152) (lf 999920076172542012) (lf 123705863954589)) (node (lf 103915996946589) (lf 900825489865179176) (lf 103915996946589) (lf 103915996946589)) (node (lf 130307497681093) (lf 1062939679261089828) (lf 130307497681093) (lf 130307497681093)) (node (lf 3178761) (lf 8781713105571002810380) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1188972292462395396) (lf 3277151) (lf 96767358402586) (lf 1188972292462395396)) (node (lf 6789194545579406164104) (lf 126455380754476) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 876623) (lf 1144024268192858158) (lf 876623) (lf 876623)) (node (lf 16980484301) (lf 1153057309192093790) (lf 16980484301) (lf 16980484301))) (node (node (lf 954862087519273106) (lf 17046790270) (lf 8707709967489032486944) (lf 954862087519273106)) (node (lf 12953460911) (lf 139654620758136) (lf 12953460911) (lf 12953460911)) (node (lf 16443482325) (lf 9150621013826612281444) (lf 16443482325) (lf 16443482325)) (node (lf 16980582645) (lf 103363220307976) (lf 16980582645) (lf 16980582645))) (node (node (lf 12684861581) (lf 109962840858670) (lf 107764756545596) (lf 12684861581)) (node (lf 94905178124558541550665754) (lf 963880281889751068) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 105785658223678075989245982) (lf 1112516660839645198) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 115457138711704186634616894) (lf 9445453618654073847820) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1017911383462019235) (lf 92369177608216) (lf 8781695121958818873412) (lf 1017911383462019235)) (node (lf 4228243487) (lf 8486466136592473571368) (lf 4228243487) (lf 4228243487)) (node (lf 9003074083391570215076) (lf 16577708126) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3293455) (lf 990879888481452046) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1597573) (lf 3391797) (lf 122055320911886) (lf 1597573)) (node (lf 99517413499013) (lf 116558702215196) (lf 9445804944504986124382) (lf 99517413499013)) (node (lf 106115691421873) (lf 7822257251347178405932) (lf 106115691421873) (lf 106115691421873)) (node (lf 128108608659657) (lf 1044933531652653104) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1171595) (lf 3391859) (lf 990899680496353306) (lf 1171595)) (node (lf 103915728511117) (lf 123157785346106) (lf 103915728511117) (lf 103915728511117)) (node (lf 1941709) (lf 1135017070146060352) (lf 1941709) (lf 1941709)) (node (lf 17248936173) (lf 76974940848136) (lf 17248936173) (lf 17248936173))) (node (node (lf 88520954929289) (lf 756690508633669660) (lf 96768029491236) (lf 88520954929289)) (node (lf 103916265447589) (lf 7896161310237346398232) (lf 103916265447589) (lf 103916265447589)) (node (lf 1549291054145634328) (lf 135804451094536) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 1153058410315284712) (lf 8707745983091911983112) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 87421577519247) (lf 1135012668542779456) (lf 130856782774366) (lf 87421577519247)) (node (lf 68723570860061) (lf 9372062967922403770396) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101321437) (lf 1112518860668239898) (lf 15101321437) (lf 15101321437)) (node (lf 14167680482238421270592) (lf 7231916387398939181068) (lf 14167680482238421270592) (lf 14167680482238421270592)))) (node (node (node (lf 2483134469) (lf 3375425) (lf 8707745986390446866446) (lf 2483134469)) (node (lf 11745419427) (lf 123155906297886) (lf 11745419427) (lf 11745419427)) (node (lf 9445602264933595545776) (lf 8265096202707324796972) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1925227) (lf 1112518862949941308) (lf 1925227) (lf 1925227))) (node (node (lf 9961593105863866925062) (lf 3539327) (lf 9445777885523826507802) (lf 9961593105863866925062)) (node (lf 11142112670088899641358) (lf 15436677222) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1958095) (lf 1117010368754810966) (lf 1958095) (lf 1958095)) (node (lf 1908913) (lf 8707502788712033533960) (lf 1908913) (lf 1908913))) (node (node (lf 120409073901723) (lf 963857191004717086) (lf 990895283120865316) (lf 120409073901723)) (node (lf 1466519) (lf 8412471988117571960860) (lf 1466519) (lf 1466519)) (node (lf 139103322218715) (lf 1112479277309526028) (lf 139103322218715) (lf 139103322218715)) (node (lf 16846250171) (lf 9445804897225986129928) (lf 16846250171) (lf 16846250171))) (node (node (lf 53328528793625) (lf 1026937276360065108) (lf 1044956071641022512) (lf 53328528793625)) (node (lf 139101174472891) (lf 8264916056523206393896) (lf 139101174472891) (lf 139101174472891)) (node (lf 15504007331) (lf 1153009474127421472) (lf 15504007331) (lf 15504007331)) (node (lf 141304224555201) (lf 999920072951316492) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 122887) (lf 3162443) (lf 9445804900524521013262) (lf 122887)) (node (lf 92919941079177) (lf 136350717116456) (lf 92919941079177) (lf 92919941079177)) (node (lf 7822338331541218279556) (lf 9298276000423524368428) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1639370194860933164) (lf 135805257089128) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 12147990675) (lf 14228217940) (lf 129753110380576) (lf 12147990675)) (node (lf 35737416622121) (lf 125359358771296) (lf 35737416622121) (lf 35737416622121)) (node (lf 14698602707) (lf 9150593984532266614870) (lf 14698602707) (lf 14698602707)) (node (lf 1859795) (lf 8707583853505326350344) (lf 1859795) (lf 1859795))) (node (node (lf 10537361549) (lf 783720902490964012) (lf 8781695104366632828964) (lf 10537361549)) (node (lf 12416622761) (lf 6862999529118679597084) (lf 12416622761) (lf 12416622761)) (node (lf 9298167940976408625308) (lf 1153057303689166860) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 139104664527037) (lf 8707556834106585333772) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 106113677893785) (lf 1144037459983581280) (lf 8707863105269526151228) (lf 106113677893785)) (node (lf 7084401006900703232156) (lf 9371810772940340330536) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 130307766132901) (lf 1153019921904435236) (lf 130307766132901) (lf 130307766132901)) (node (lf 3293449) (lf 6493947546356924235790) (lf 3293449) (lf 3293449)))) (node (node (node (lf 92919001325703) (lf 3514795) (lf 122056126218266) (lf 92919001325703)) (node (lf 8560118009301034123400) (lf 102266258800686) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1679555) (lf 9371972905825460846638) (lf 1679555) (lf 1679555)) (node (lf 9298226494919463764140) (lf 1112518865902731368) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 2080579607) (lf 774702708119928856) (lf 8707745996286051516448) (lf 2080579607)) (node (lf 12953460905) (lf 6346436649659320827928) (lf 12953460905) (lf 12953460905)) (node (lf 778327) (lf 9372063007504822370404) (lf 778327) (lf 778327)) (node (lf 16980549861) (lf 127552476479496) (lf 16980549861) (lf 16980549861))) (node (node (lf 8117414157133615939724) (lf 1035935128356700206) (lf 129754989428796) (lf 8117414157133615939724)) (node (lf 138001394393243) (lf 1135017067730141212) (lf 138001394393243) (lf 138001394393243)) (node (lf 123710025162911) (lf 1112518859862933518) (lf 123710025162911) (lf 123710025162911)) (node (lf 9445881521099734106334) (lf 7231862344203410636812) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 55528894341157) (lf 102264782405656) (lf 9445804930211334963268) (lf 55528894341157)) (node (lf 12953575583) (lf 9298167911833444024360) (lf 12953575583) (lf 12953575583)) (node (lf 131407277777123) (lf 16577790056) (lf 131407277777123) (lf 131407277777123)) (node (lf 3490077) (lf 8781370833098833657870) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1597575) (lf 3522869) (lf 140747018862606) (lf 1597575)) (node (lf 8412526040113757855906) (lf 126454307012636) (lf 9445804952201567518828) (lf 8412526040113757855906)) (node (lf 141300197744817) (lf 7896071249239915102252) (lf 141300197744817) (lf 141300197744817)) (node (lf 15638257833) (lf 1112518862144634928) (lf 15638257833) (lf 15638257833))) (node (node (lf 1206980094170578948) (lf 3408249) (lf 8781532969282489057306) (lf 1206980094170578948)) (node (lf 130304812884133) (lf 13423345728) (lf 130304812884133) (lf 130304812884133)) (node (lf 13758931085) (lf 8486466149786613104704) (lf 13758931085) (lf 13758931085)) (node (lf 16040927409) (lf 8190984947447971807240) (lf 16040927409) (lf 16040927409))) (node (node (lf 101715631349897) (lf 109964250284060) (lf 122056797306916) (lf 101715631349897)) (node (lf 134702859460773) (lf 9150548914451132366872) (lf 134702859460773) (lf 134702859460773)) (node (lf 6376087579) (lf 1112518859460280328) (lf 6376087579) (lf 6376087579)) (node (lf 1153058410315186360) (lf 1044956068956667912) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 122608365592719) (lf 116561655914580) (lf 140753058660456) (lf 122608365592719)) (node (lf 35738221912093) (lf 7084324430306089467934) (lf 35738221912093) (lf 35738221912093)) (node (lf 15101321377) (lf 1153057304628690970) (lf 15101321377) (lf 15101321377)) (node (lf 141304359002337) (lf 8707655913298387664908) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1122437) (lf 3178821) (lf 1044956069359321102) (lf 1122437)) (node (lf 15503515783) (lf 139648580960286) (lf 15503515783) (lf 15503515783)) (node (lf 9445602263833815416992) (lf 8265105209906579554348) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 8255299691) (lf 135804451586116) (lf 8255299691) (lf 8255299691))) (node (node (lf 927828394254614662) (lf 10470121500) (lf 90170691190816) (lf 927828394254614662)) (node (lf 131403519221903) (lf 117661971955796) (lf 131403519221903) (lf 131403519221903)) (node (lf 16040714383) (lf 1035953272043389028) (lf 16040714383) (lf 16040714383)) (node (lf 2023669) (lf 84671522357256) (lf 2023669) (lf 2023669))) (node (node (lf 8043618171440365453450) (lf 1144001176099864606) (lf 990899681167441956) (lf 8043618171440365453450)) (node (lf 1368215) (lf 6641602571436743295004) (lf 1368215) (lf 1368215)) (node (lf 139103053766813) (lf 846775145632071692) (lf 139103053766813) (lf 139103053766813)) (node (lf 70926889492541) (lf 6493893502061884063756) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 53330676293657) (lf 1008923977362178134) (lf 8707863098672456384560) (lf 53330676293657)) (node (lf 139100906021037) (lf 9297933724652820332584) (lf 139100906021037) (lf 139100906021037)) (node (lf 59930430971973) (lf 806241101328810020) (lf 59930430971973) (lf 59930430971973)) (node (lf 17248821441) (lf 1153042460282191884) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 10134560903) (lf 3342667) (lf 8560009910810986151962) (lf 10134560903)) (node (lf 101716705222821) (lf 98967589650476) (lf 101716705222821) (lf 101716705222821)) (node (lf 179227241136206) (lf 900825490267832366) (lf 179227241136206) (lf 179227241136206)) (node (lf 15906726117) (lf 135805659742318) (lf 15906726117) (lf 15906726117))) (node (node (lf 12147990681) (lf 15033524320) (lf 990888685782564896) (lf 12147990681)) (node (lf 1369129474381430828) (lf 139653010145376) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1744981) (lf 9150612004428334268512) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 6936714436824497684488) (lf 2007157) (lf 2007157))) (node (node (lf 121506572230797) (lf 954857688331354156) (lf 103365904662576) (lf 121506572230797)) (node (lf 12953526425) (lf 900822190524940316) (lf 12953526425) (lf 12953526425)) (node (lf 53332690001951) (lf 9529876494) (lf 53332690001951) (lf 53332690001951)) (node (lf 9445872513900345131196) (lf 87970325725196) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 864779649745649816) (lf 1117019164512288870) (lf 1062970471492714564) (lf 864779649745649816)) (node (lf 9298010295745849426076) (lf 1035937876733116456) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 134706081079493) (lf 12616958003) (lf 134706081079493) (lf 134706081079493)) (node (lf 3244301) (lf 8559982882616152113166) (lf 3244301) (lf 3244301)))) (node (node (node (lf 110511187370117) (lf 3309929) (lf 140747824168986) (lf 110511187370117)) (node (lf 26941055082509) (lf 125356003328046) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695939) (lf 9298023806540972556346) (lf 1695939) (lf 1695939)) (node (lf 13503516619794991923246) (lf 1153049059969204328) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10268893319) (lf 954846693215076376) (lf 1044956070567280672) (lf 10268893319)) (node (lf 483379) (lf 8264898033328603856920) (lf 483379) (lf 483379)) (node (lf 135254830145686) (lf 135800021213210) (lf 135254830145686) (lf 135254830145686)) (node (lf 16443547829) (lf 7231916385199915925512) (lf 16443547829) (lf 16443547829))) (node (node (lf 52229017165839) (lf 954870335466537012) (lf 122058944790596) (lf 52229017165839)) (node (lf 1126003273486450842) (lf 8265105201110486532124) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 140202699579551) (lf 10335182874) (lf 140202699579551) (lf 140202699579551)) (node (lf 9408965512754617893054) (lf 8707601870102859120652) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 88255274414894044227608580) (lf 117657945423896) (lf 1153043565162528862) (lf 88255274414894044227608580)) (node (lf 17114325179) (lf 9298275998224501112872) (lf 17114325179) (lf 17114325179)) (node (lf 1108016365787996326) (lf 15973376110) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3277089) (lf 6936714440123032567822) (lf 3277089) (lf 3277089)))))) (node (node (node (node (node (lf 155655) (lf 3440943) (lf 8707601871202370748430) (lf 155655)) (node (lf 125905692565667) (lf 139648178307096) (lf 1153051261743923308) (lf 125905692565667)) (node (lf 35738221944865) (lf 6862999537914772619308) (lf 35738221944865) (lf 35738221944865)) (node (lf 66527500754985) (lf 846775148047990832) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 7379454317793297612932) (lf 3342701) (lf 8707655920994969059354) (lf 7379454317793297612932)) (node (lf 33538124849165) (lf 102266661453876) (lf 33538124849165) (lf 33538124849165)) (node (lf 1925315) (lf 9150539925943575281722) (lf 1925315) (lf 1925315)) (node (lf 16040943791) (lf 1153057310131617900) (lf 16040943791) (lf 16040943791))) (node (node (lf 14429708439) (lf 1008913529116033048) (lf 8707863089876363362336) (lf 14429708439)) (node (lf 1466531) (lf 8264916047727113371672) (lf 1466531) (lf 1466531)) (node (lf 6510272537) (lf 9127223304) (lf 6510272537) (lf 6510272537)) (node (lf 974935) (lf 8781442887394336833544) (lf 974935) (lf 974935))) (node (node (lf 105014166282395) (lf 954870335869190202) (lf 14899970142) (lf 105014166282395)) (node (lf 35738222026781) (lf 9298167905236374257692) (lf 35738222026781) (lf 35738222026781)) (node (lf 9371954918370892693662) (lf 846775146571595802) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70927023808609) (lf 107761535320076) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1597587) (lf 3391803) (lf 8707655914397899292686) (lf 1597587)) (node (lf 1368103) (lf 94568603549726) (lf 1368103) (lf 1368103)) (node (lf 141300197728433) (lf 9371810775139363586092) (lf 141300197728433) (lf 141300197728433)) (node (lf 136904835899593) (lf 120958896013363) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 918820095354028164) (lf 3391869) (lf 1071977667928899610) (lf 918820095354028164)) (node (lf 1062946280693858444) (lf 126456722931776) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 778319) (lf 9371954901322555981888) (lf 778319) (lf 778319)) (node (lf 1941737) (lf 6051171642093026263048) (lf 1941737) (lf 1941737))) (node (node (lf 85231410240267290920763402) (lf 1008892087766876188) (lf 6936768495413189017636) (lf 85231410240267290920763402)) (node (lf 1515699) (lf 8264852999531353325596) (lf 1515699) (lf 1515699)) (node (lf 14967070931) (lf 639588116323221516) (lf 14967070931) (lf 14967070931)) (node (lf 17114833147) (lf 8707863076682223829000) (lf 17114833147) (lf 17114833147))) (node (node (lf 8191210140627843072142) (lf 136352864755832) (lf 8707709976285125509168) (lf 8191210140627843072142)) (node (lf 68723570810909) (lf 8412490003615593103390) (lf 68723570810909) (lf 68723570810909)) (node (lf 17248821409) (lf 1112485875721568288) (lf 17248821409) (lf 17248821409)) (node (lf 17249067201) (lf 8707709956493916209164) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 13221601413) (lf 3342661) (lf 8707863079980758712334) (lf 13221601413)) (node (lf 57727649128485) (lf 105564391079976) (lf 57727649128485) (lf 57727649128485)) (node (lf 178127595274309) (lf 9298167914032467279916) (lf 178127595274309) (lf 178127595274309)) (node (lf 16846282987) (lf 1112518863486812228) (lf 16846282987) (lf 16846282987))) (node (node (lf 1269907) (lf 13087653934) (lf 8707601881097975398432) (lf 1269907)) (node (lf 1071953480082833550) (lf 138552693194836) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1679561) (lf 8265105231896812109908) (lf 1679561) (lf 1679561)) (node (lf 2056439) (lf 8707556831907562078216) (lf 2056439) (lf 2056439))) (node (node (lf 33537051025421) (lf 954855489308098600) (lf 999920074561929252) (lf 33537051025421)) (node (lf 3825639465) (lf 8264916049926136627228) (lf 3825639465) (lf 3825639465)) (node (lf 139103322218653) (lf 1044933529236733964) (lf 139103322218653) (lf 139103322218653)) (node (lf 139105067180221) (lf 9445372553860781031436) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10625756967207516209176) (lf 1144031962425442390) (lf 990899682778054716) (lf 10625756967207516209176)) (node (lf 106115557073053) (lf 900822191330246696) (lf 106115557073053) (lf 106115557073053)) (node (lf 130307766132963) (lf 120958292885540) (lf 130307766132963) (lf 130307766132963)) (node (lf 3318163) (lf 8707908114877520871436) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122313) (lf 3162463) (lf 8560027925209495666714) (lf 1122313)) (node (lf 101716705222793) (lf 117659287601196) (lf 101716705222793) (lf 101716705222793)) (node (lf 128106595131529) (lf 1035937877135769646) (lf 128106595131529) (lf 128106595131529)) (node (lf 16980484325) (lf 1062971569863491678) (lf 16980484325) (lf 16980484325))) (node (node (lf 14295670941) (lf 16644595832) (lf 7231970441589584003104) (lf 14295670941)) (node (lf 11879702701) (lf 136354877866086) (lf 11879702701) (lf 11879702701)) (node (lf 14295916741) (lf 9298276029010826690656) (lf 14295916741) (lf 14295916741)) (node (lf 8389566517) (lf 8781388844198808289288) (lf 8389566517) (lf 8389566517))) (node (node (lf 103914654638221) (lf 1135001673426501676) (lf 129754184122416) (lf 103914654638221)) (node (lf 9150449853405299277976) (lf 9150449837458353291292) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 105784551419033653416149022) (lf 999897533097164814) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 2089087) (lf 8560009903114404757516) (lf 2089087) (lf 2089087))) (node (node (lf 11208532131) (lf 1144052856904466556) (lf 8781650085962545086532) (lf 11208532131)) (node (lf 4228341807) (lf 8265096200508301541416) (lf 4228341807) (lf 4228341807)) (node (lf 9003074085041039229092) (lf 1802419) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3211535) (lf 87970459942926) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1138821) (lf 3244337) (lf 103363622961166) (lf 1138821)) (node (lf 125905692598437) (lf 95667980976156) (lf 9445777922907221852254) (lf 125905692598437)) (node (lf 70922862469153) (lf 9297969755648862617644) (lf 70922862469153) (lf 70922862469153)) (node (lf 1621361843598311464) (lf 135804451422256) (lf 1621361843598311464) (lf 1621361843598311464))) (node (node (lf 122891) (lf 3309935) (lf 8560136011600552755226) (lf 122891)) (node (lf 103915728511141) (lf 105565599039546) (lf 103915728511141) (lf 103915728511141)) (node (lf 8634058124478226382986) (lf 9298194943326812946490) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 17114718383) (lf 5682227753418909384712) (lf 17114718383) (lf 17114718383))) (node (node (lf 2214797321) (lf 1116976279800709144) (lf 8781713116566119088160) (lf 2214797321)) (node (lf 93091568025198314593337380) (lf 1008916277895102488) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8120868889) (lf 1112485874110955528) (lf 8120868889) (lf 8120868889)) (node (lf 2023639) (lf 990899679288393736) (lf 2023639) (lf 2023639))) (node (node (lf 105014166282383) (lf 1008911878976176192) (lf 17181671552) (lf 105014166282383)) (node (lf 68723570860085) (lf 9298185919634883772444) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510338081) (lf 999897533902471194) (lf 6510338081) (lf 6510338081)) (node (lf 70926889590849) (lf 129751768203276) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 872488965) (lf 3277117) (lf 990899679691046926) (lf 872488965)) (node (lf 11745435815) (lf 13423067166) (lf 11745435815) (lf 11745435815)) (node (lf 141300197695649) (lf 1117002670294368300) (lf 141300197695649) (lf 141300197695649)) (node (lf 15638012073) (lf 1044938479656304700) (lf 15638012073) (lf 15638012073))) (node (node (lf 1171471) (lf 3359103) (lf 8781650062872800903194) (lf 1171471)) (node (lf 1433647) (lf 14362935382) (lf 1433647) (lf 1433647)) (node (lf 6375989263) (lf 1117009269243183188) (lf 6375989263) (lf 6375989263)) (node (lf 1941681) (lf 990869992474001416) (lf 1941681) (lf 1941681))) (node (node (lf 85232590957989897410068490) (lf 1116999920441557020) (lf 8707655926492527198244) (lf 85232590957989897410068490)) (node (lf 2023609) (lf 900812294920142876) (lf 2023609) (lf 2023609)) (node (lf 16846119067) (lf 1112473779751305228) (lf 16846119067) (lf 16846119067)) (node (lf 17114816747) (lf 9445777875628221857800) (lf 17114816747) (lf 17114816747))) (node (node (lf 35736342749213) (lf 963886881576763476) (lf 8707746005082144538672) (lf 35736342749213)) (node (lf 95509714830349899516968988) (lf 9371954882630858309662) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15772459235) (lf 135804451291168) (lf 15772459235) (lf 15772459235)) (node (lf 141304224751809) (lf 8560172032700990390284) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1105927) (lf 3260743) (lf 8781695092272004923406) (lf 1105927)) (node (lf 89464347826477860678582308) (lf 123156577386536) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 125907840344261) (lf 9298185928430976794668) (lf 125907840344261) (lf 125907840344261)) (node (lf 59930565189677) (lf 1153057307447263300) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 10537345171) (lf 13087801408) (lf 14765260832) (lf 10537345171)) (node (lf 1450033) (lf 136353804124246) (lf 1450033) (lf 1450033)) (node (lf 14430150867) (lf 9298194957620464107604) (lf 14430150867) (lf 14430150867)) (node (lf 2056419) (lf 6493974564656153624584) (lf 2056419) (lf 2056419))) (node (node (lf 88521223397517) (lf 1008913530189774888) (lf 8707863092075386617892) (lf 88521223397517)) (node (lf 3825541145) (lf 9297933718055750565916) (lf 3825541145) (lf 3825541145)) (node (lf 9298167940976811344028) (lf 1071955127001006092) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 141304224653533) (lf 990876589812301836) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 106113677910169) (lf 1117015865977405536) (lf 1044956072446328892) (lf 106113677910169)) (node (lf 139100905971885) (lf 8265006128515753967656) (lf 139100905971885) (lf 139100905971885)) (node (lf 130307497681061) (lf 1062947929356861476) (lf 130307497681061) (lf 130307497681061)) (node (lf 3211529) (lf 9445795892225754628108) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9740061028098481635332) (lf 3293535) (lf 103364428267546) (lf 9740061028098481635332)) (node (lf 8560118009301034123428) (lf 136350985551916) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 876635) (lf 8265105211006091182126) (lf 876635) (lf 876635)) (node (lf 16980484269) (lf 1062977062656868403) (lf 16980484269) (lf 16980484269))) (node (node (lf 954862087250788484) (lf 17047249022) (lf 990899680899006496) (lf 954862087250788484)) (node (lf 106114751766697) (lf 139654889193596) (lf 106114751766697) (lf 106114751766697)) (node (lf 16443416773) (lf 9298194966416557129828) (lf 16443416773) (lf 16443416773)) (node (lf 16712114405) (lf 107761266884616) (lf 16712114405) (lf 16712114405))) (node (node (lf 14832345229) (lf 963877534318641198) (lf 14765490236) (lf 14832345229)) (node (lf 11585104751532957909018) (lf 1026930676673052700) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 140202833862875) (lf 1062927584633184270) (lf 140202833862875) (lf 140202833862875)) (node (lf 141304358887647) (lf 90169349013516) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1351717) (lf 94568200896536) (lf 9445777908613570691140) (lf 1351717)) (node (lf 8523341871) (lf 9150548923247225389096) (lf 8523341871) (lf 8523341871)) (node (lf 9003074085041038983332) (lf 15570108467) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3326223) (lf 8191075022739054264334) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1138823) (lf 3424565) (lf 127552879132686) (lf 1138823)) (node (lf 125906229502117) (lf 117658213859356) (lf 8781713156148537688168) (lf 125906229502117)) (node (lf 106115691421857) (lf 9150422824656682041388) (lf 106115691421857) (lf 106115691421857)) (node (lf 128108608659625) (lf 1044931878560006192) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1269899) (lf 3473779) (lf 8191237158922709663770) (lf 1269899)) (node (lf 130304812916909) (lf 125356808634426) (lf 130304812916909) (lf 130304812916909)) (node (lf 1679501) (lf 8265096213702441074752) (lf 1679501) (lf 1679501)) (node (lf 1958125) (lf 6493884492663606050824) (lf 1958125) (lf 1958125))) (node (node (lf 10805780617) (lf 774704907143184412) (lf 103365099356196) (lf 10805780617)) (node (lf 12685090997) (lf 8265096191712208519192) (lf 12685090997) (lf 12685090997)) (node (lf 1549304248956272664) (lf 1044933528968298504) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 9445854497302812360888) (lf 8781532959386884407304) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 105014032031887) (lf 1135014321366990912) (lf 140752387571806) (lf 105014032031887)) (node (lf 35738221977645) (lf 9372080982320913285148) (lf 35738221977645) (lf 35738221977645)) (node (lf 141302345490653) (lf 1071941381091909658) (lf 141302345490653) (lf 141302345490653)) (node (lf 14167680482238152835136) (lf 990888684440387596) (lf 14167680482238152835136) (lf 14167680482238152835136)))) (node (node (node (lf 4630618117) (lf 3408193) (lf 8781532962685419290638) (lf 4630618117)) (node (lf 15503515811) (lf 125354929586206) (lf 15503515811) (lf 15503515811)) (node (lf 9445602264933595545760) (lf 8486457131592242069548) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7449976939) (lf 1071960072789655603) (lf 7449976939) (lf 7449976939))) (node (node (lf 9961593105864873598986) (lf 3309953) (lf 8781713113267584204826) (lf 9961593105864873598986)) (node (lf 11142328850567662002214) (lf 16644636792) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1695887) (lf 1144031966519083094) (lf 1695887) (lf 1695887)) (node (lf 2105521) (lf 8781289765007005958152) (lf 2105521) (lf 2105521))) (node (node (lf 6862900449933387776138) (lf 1008893187278503966) (lf 8560136017098110894116) (lf 6862900449933387776138)) (node (lf 1564839) (lf 8486258964412544385052) (lf 1564839) (lf 1564839)) (node (lf 123709890977949) (lf 12013633548) (lf 123709890977949) (lf 123709890977949)) (node (lf 16846119099) (lf 5682236762817187397644) (lf 16846119099) (lf 16846119099))) (node (node (lf 53330676293663) (lf 1117009265149542484) (lf 1062970470150537264) (lf 53330676293663)) (node (lf 103916399665325) (lf 8412490009113151242280) (lf 103916399665325) (lf 103916399665325)) (node (lf 15772442787) (lf 11006271524) (lf 15772442787) (lf 15772442787)) (node (lf 17249018081) (lf 1044956069225103372) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 188423) (lf 3195211) (lf 87971265249306) (lf 188423)) (node (lf 128104447402149) (lf 138549740404776) (lf 128104447402149) (lf 128104447402149)) (node (lf 8412634141899923931268) (lf 9372062976718496792620) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1639378441399517228) (lf 129757137494124) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 14295474323) (lf 14228676692) (lf 130852622024736) (lf 14295474323)) (node (lf 35737416605737) (lf 126458870415456) (lf 35737416605737) (lf 35737416605737)) (node (lf 14430134419) (lf 9371954913417183887446) (lf 14430134419) (lf 14430134419)) (node (lf 1859763) (lf 9445453616455050592264) (lf 1859763) (lf 1859763))) (node (node (lf 12684861595) (lf 837764098019508268) (lf 9445777891021384646692) (lf 12684861595)) (node (lf 12416622745) (lf 7084360458003596869660) (lf 12416622745) (lf 12416622745)) (node (lf 1826911) (lf 806229005224329230) (lf 1826911) (lf 1826911)) (node (lf 139104664395965) (lf 8781343810401557757964) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 123705863938201) (lf 1144037463741677664) (lf 8781695117560772362300) (lf 123705863938201)) (node (lf 9298023808194401697964) (lf 954873083440300072) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 134705812644037) (lf 11811577904) (lf 134705812644037) (lf 134705812644037)) (node (lf 3326217) (lf 7231817309306648477710) (lf 3326217) (lf 3326217)))) (node (node (node (lf 110511187370119) (lf 3391845) (lf 127553684439066) (lf 110511187370119)) (node (lf 8560118009301034107016) (lf 105564793733166) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1794253) (lf 7084387492795500675124) (lf 1794253) (lf 1794253)) (node (lf 1957999) (lf 1071984266676387944) (lf 1957999) (lf 1957999))) (node (node (lf 5838725143) (lf 878300893584719896) (lf 8781532972581023940640) (lf 5838725143)) (node (lf 864788446912544936) (lf 900812294651707416) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 135254830145746) (lf 9372081021903331885156) (lf 135254830145746) (lf 135254830145746)) (node (lf 16980549845) (lf 129751499767816) (lf 16980549845) (lf 16980549845))) (node (node (lf 1302559) (lf 1116988374428614702) (lf 130854501072956) (lf 1302559)) (node (lf 855787295844221082) (lf 8412670146501176623132) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 140202833862815) (lf 1071955127135223822) (lf 140202833862815) (lf 140202833862815)) (node (lf 9445881521099734106302) (lf 990882087370522636) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 88253503491431971867082756) (lf 105563317338136) (lf 1044957174105440350) (lf 88253503491431971867082756)) (node (lf 17114341567) (lf 9371954888128416448552) (lf 17114341567) (lf 17114341567)) (node (lf 1108016365787996386) (lf 15839158380) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3522845) (lf 9445453619753585475598) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204363) (lf 3359031) (lf 7231916388498450808846) (lf 1204363)) (node (lf 8412490009117514285188) (lf 136349911810076) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 141300197744801) (lf 8265006130714777223212) (lf 141300197744801) (lf 141300197744801)) (node (lf 136904835915977) (lf 1071953475719815216) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1206988890263601156) (lf 3449251) (lf 9445615755937240875034) (lf 1206988890263601156)) (node (lf 130303739076749) (lf 116561118134336) (lf 130303739076749) (lf 130303739076749)) (node (lf 15906611405) (lf 8412724209487914467392) (lf 15906611405) (lf 15906611405)) (node (lf 2105583) (lf 8559919828922833928200) (lf 2105583) (lf 2105583))) (node (node (lf 828750302635278472) (lf 954848892238331932) (lf 127554355527716) (lf 828750302635278472)) (node (lf 16443220149) (lf 8486511163792654336024) (lf 16443220149) (lf 16443220149)) (node (lf 14967087323) (lf 1071955126732570632) (lf 14967087323) (lf 14967087323)) (node (lf 8523849851) (lf 1062970467466182664) (lf 8523849851) (lf 8523849851))) (node (node (lf 7010483411371519295630) (lf 117661167542358) (lf 130857722298476) (lf 7010483411371519295630)) (node (lf 68723839311917) (lf 900814494077648926) (lf 68723839311917) (lf 68723839311917)) (node (lf 141302345490593) (lf 806234503990509600) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304359002305) (lf 8781442889593360089100) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 11074084997) (lf 3195205) (lf 1062970467868835854) (lf 11074084997)) (node (lf 8486285992611741450374) (lf 94569274638376) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1614019) (lf 9150548925446248644652) (lf 1614019) (lf 1614019)) (node (lf 16040960235) (lf 1112511166905303108) (lf 16040960235) (lf 16040960235))) (node (node (lf 927837190347636870) (lf 13087506460) (lf 6493992592248802672672) (lf 927837190347636870)) (node (lf 131403384938639) (lf 123159530176596) (lf 131403384938639) (lf 131403384938639)) (node (lf 15101190345) (lf 1117018065336205412) (lf 15101190345) (lf 15101190345)) (node (lf 2056437) (lf 6493947543058389352456) (lf 2056437) (lf 2056437))) (node (node (lf 8043618172539877081226) (lf 774711504212951080) (lf 8191237164420267802660) (lf 8043618172539877081226)) (node (lf 2023591) (lf 6862963500321660567580) (lf 2023591) (lf 2023591)) (node (lf 123709890928845) (lf 1112492471449255948) (lf 123709890928845) (lf 123709890928845)) (node (lf 114852675792889672658419772) (lf 7231763265011608305676) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10625612834976808796184) (lf 1026938375871692886) (lf 8781650074967428808752) (lf 10625612834976808796184)) (node (lf 139100906021021) (lf 9371720700947792756776) (lf 139100906021021) (lf 139100906021021)) (node (lf 59930430971941) (lf 1112485875990003748) (lf 59930430971941) (lf 59930430971941)) (node (lf 9482770506747171569856) (lf 8560289126291302236172) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 11208302727) (lf 3211609) (lf 8707583863400931000346) (lf 11208302727)) (node (lf 97318121808009) (lf 102266124582956) (lf 97318121808009) (lf 97318121808009)) (node (lf 179226167328774) (lf 8412580084404233699374) (lf 179226167328774) (lf 179226167328774)) (node (lf 16980484331) (lf 140754066047104) (lf 16980484331) (lf 16980484331))) (node (node (lf 14295474329) (lf 15033983072) (lf 8191147090228696973344) (lf 14295474329)) (node (lf 1369129474381430824) (lf 126459138850916) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 5704933445) (lf 9298185957018279116896) (lf 5704933445) (lf 5704933445)) (node (lf 8389599349) (lf 7231862342004387381256) (lf 8389599349) (lf 8389599349))) (node (node (lf 121508719730843) (lf 963864884028997643) (lf 107763951239216) (lf 121508719730843)) (node (lf 16711688377) (lf 8412553052910864777244) (lf 16711688377) (lf 16711688377)) (node (lf 69825498701855) (lf 12013649934) (lf 69825498701855) (lf 69825498701855)) (node (lf 9445872513900345000124) (lf 6493974566855176880140) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1008894837821505688) (lf 1135033563021803622) (lf 1071977670747471940) (lf 1008894837821505688)) (node (lf 9298023808193998979228) (lf 1117002670025932840) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 134706081079461) (lf 12617932860) (lf 134706081079461) (lf 134706081079461)) (node (lf 3260685) (lf 8707556835206096961550) (lf 3260685) (lf 3260685)))) (node (node (node (lf 110512261243017) (lf 3178861) (lf 7231916395095520575514) (lf 110512261243017)) (node (lf 59926672416805) (lf 126455514972206) (lf 59926672416805) (lf 59926672416805)) (node (lf 1794255) (lf 954873084648259642) (lf 1794255) (lf 1794255)) (node (lf 13503584176538449985582) (lf 1153057309863182440) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 14429659287) (lf 954870333587488792) (lf 1062970469076795424) (lf 14429659287)) (node (lf 417827) (lf 7084324427007554584600) (lf 417827) (lf 417827)) (node (lf 6510272597) (lf 806221308240166920) (lf 6510272597) (lf 6510272597)) (node (lf 16443416757) (lf 990888684171952136) (lf 16443416757) (lf 16443416757))) (node (node (lf 52228882915351) (lf 963877534721294388) (lf 127556503011396) (lf 52228882915351)) (node (lf 1126004372998078618) (lf 9150548916650155622428) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9371954918371161194702) (lf 12013748250) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 2105473) (lf 8781388846397831544844) (lf 2105473) (lf 2105473))) (node (node (lf 95119098552483) (lf 123155503644696) (lf 1062977070173093992) (lf 95119098552483)) (node (lf 12819226783) (lf 9372062974519473537064) (lf 12819226783) (lf 12819226783)) (node (lf 1108016365720846502) (lf 16577839214) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3195173) (lf 7231862345302922264590) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 286727) (lf 3457327) (lf 8781388847497343172622) (lf 286727)) (node (lf 125906229436579) (lf 86871887822876) (lf 1153052361255551086) (lf 125906229436579)) (node (lf 70922862567473) (lf 7084360466799689891884) (lf 70922862567473) (lf 70922862567473)) (node (lf 66527500738601) (lf 882803945067020336) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 900812294652502150) (lf 3211631) (lf 8781442897289941483546) (lf 900812294652502150)) (node (lf 59927477723173) (lf 105565196386356) (lf 59927477723173) (lf 59927477723173)) (node (lf 1925339) (lf 8486511182484352008250) (lf 1925339) (lf 1925339)) (node (lf 17114718439) (lf 1153052358504087662) (lf 17114718439) (lf 17114718439))) (node (node (lf 14429642887) (lf 1026927927625547800) (lf 8707908125872637149216) (lf 14429642887)) (node (lf 1466515) (lf 9150359763266782461976) (lf 1466515) (lf 1466515)) (node (lf 8120885273) (lf 12013600776) (lf 8120885273) (lf 8120885273)) (node (lf 2040055) (lf 990895281241817096) (lf 2040055) (lf 2040055))) (node (node (lf 122606352326811) (lf 1135009370007896122) (lf 15571058792) (lf 122606352326811)) (node (lf 68723839311931) (lf 9371954881531346681884) (lf 68723839311931) (lf 68723839311931)) (node (lf 9371950412022486253726) (lf 1112496870435356698) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70927023808577) (lf 14765096972) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1597603) (lf 3440955) (lf 8781442890692871716878) (lf 1597603)) (node (lf 3154452519) (lf 95668115193886) (lf 3154452519) (lf 3154452519)) (node (lf 141300197728417) (lf 954873083708735532) (lf 141300197728417) (lf 141300197728417)) (node (lf 136904835899561) (lf 120958896988220) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 918828891447050372) (lf 3416479) (lf 1153042461221715994) (lf 918828891447050372)) (node (lf 1062952877965025420) (lf 136352327729216) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 909391) (lf 9298185939426093072448) (lf 909391) (lf 909391)) (node (lf 15906709681) (lf 78074452492296) (lf 15906709681) (lf 15906709681))) (node (node (lf 85232590831888008332066826) (lf 1008913529384468508) (lf 7231916400593078714404) (lf 85232590831888008332066826)) (node (lf 1564857) (lf 9371657643955939688476) (lf 1564857) (lf 1564857)) (node (lf 16846151899) (lf 806222408020246540) (lf 16846151899) (lf 16846151899)) (node (lf 16980599019) (lf 8781650052977196253192) (lf 16980599019) (lf 16980599019))) (node (node (lf 8191210140077751713934) (lf 136352865214584) (lf 990899681972748336) (lf 8191210140077751713934)) (node (lf 68723570745373) (lf 9371720695450234617886) (lf 68723570745373) (lf 68723570745373)) (node (lf 1153045214564941984) (lf 846764694902824992) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304358772929) (lf 8781496932788888633356) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1351813) (lf 3162439) (lf 8781650056275731136526) (lf 1351813)) (node (lf 57728185999397) (lf 13423149096) (lf 57728185999397) (lf 57728185999397)) (node (lf 178126521409540) (lf 9371954890327439704108) (lf 178126521409540) (lf 178126521409540)) (node (lf 1126030764565946594) (lf 1071964475467087940) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 1728659) (lf 12080734260) (lf 96767761055776) (lf 1728659)) (node (lf 1071961176731410574) (lf 139652204838996) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1843405) (lf 8486466160781729382484) (lf 1843405) (lf 1843405)) (node (lf 2023651) (lf 8781343808202534502408) (lf 2023651) (lf 2023651))) (node (node (lf 33537319477261) (lf 954870334661230632) (lf 1062970469345230884) (lf 33537319477261)) (node (lf 3825639449) (lf 8412490002516081475612) (lf 3825639449) (lf 3825639449)) (node (lf 139103053717661) (lf 1112516660705427468) (lf 139103053717661) (lf 139103053717661)) (node (lf 139105067049149) (lf 6051225687487578062860) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 88521357631641) (lf 1026943873429831776) (lf 8560172059089269456956) (lf 88521357631641)) (node (lf 139101174472877) (lf 7822257249148155150376) (lf 139101174472877) (lf 139101174472877)) (node (lf 128108474425541) (lf 135804451323940) (lf 128108474425541) (lf 128108474425541)) (node (lf 3547567) (lf 8781695091172493295628) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740061028098481635332) (lf 3211615) (lf 8707601877799440515098) (lf 9740061028098481635332)) (node (lf 128104984289417) (lf 123156845821996) (lf 128104984289417) (lf 128104984289417)) (node (lf 15638012041) (lf 1117002670428586030) (lf 15638012041) (lf 15638012041)) (node (lf 15906676941) (lf 1112518865231642718) (lf 15906676941) (lf 15906676941))) (node (node (lf 810733705035399300) (lf 16912572540) (lf 990895282852429856) (lf 810733705035399300)) (node (lf 106114751783081) (lf 138553901154406) (lf 106114751783081) (lf 106114751783081)) (node (lf 134705007206597) (lf 9372063005305799114848) (lf 134705007206597) (lf 134705007206597)) (node (lf 7852564565) (lf 9445471630853560107016) (lf 7852564565) (lf 7852564565))) (node (node (lf 121506840682637) (lf 1144008872681259052) (lf 130853695766576) (lf 121506840682637)) (node (lf 1531963) (lf 9298023790048298139676) (lf 1531963) (lf 1531963)) (node (lf 105785658228184424664121374) (lf 1112511163281424398) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70927023726687) (lf 8707583855704349605900) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 15235063971) (lf 85772107743256) (lf 9445732872617296904260) (lf 15235063971)) (node (lf 4228341791) (lf 9150539916047970631720) (lf 4228341791) (lf 4228341791)) (node (lf 8707908163813707907236) (lf 2023644) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3244303) (lf 6493974567954688507918) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1204357) (lf 3309873) (lf 107761669537806) (lf 1204357)) (node (lf 125906229469349) (lf 105563585773596) (lf 8781713150650979549278) (lf 125906229469349)) (node (lf 96718788228421268288241712) (lf 9371756731943835041836) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1621361843598295080) (lf 1112511165563125808) (lf 1621361843598295080) (lf 1621361843598295080))) (node (node (lf 221195) (lf 3342703) (lf 8707709964190497603610) (lf 221195)) (node (lf 97318390243469) (lf 13423296570) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679557) (lf 1008916280579457088) (lf 1679557) (lf 1679557)) (node (lf 140203773485231) (lf 5903588682303826657288) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10805780631) (lf 1116999920173121560) (lf 9445795903220870905888) (lf 10805780631)) (node (lf 11363716799950966136882) (lf 1035937875659374616) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 8120967193) (lf 846775145363636232) (lf 8120967193) (lf 8120967193)) (node (lf 8658034793) (lf 8191237149027105013768) (lf 8658034793) (lf 8658034793))) (node (node (lf 122606352326799) (lf 1008913531800387648) (lf 127558247841886) (lf 122606352326799)) (node (lf 33539064438813) (lf 9150620974244193681436) (lf 33539064438813) (lf 33539064438813)) (node (lf 70925010329633) (lf 1112511164086730778) (lf 70925010329633) (lf 70925010329633)) (node (lf 70926889394241) (lf 130851279847436) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 2483101701) (lf 3309885) (lf 8191237152325639897102) (lf 2483101701)) (node (lf 11342766215) (lf 116558836432926) (lf 11342766215) (lf 11342766215)) (node (lf 141300197630113) (lf 1144024268058640428) (lf 141300197630113) (lf 141300197630113)) (node (lf 136904835670185) (lf 1112516663926652988) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 9961448981879698046982) (lf 3383707) (lf 8707908122574102265882) (lf 9961448981879698046982)) (node (lf 61026184060943) (lf 15034024032) (lf 61026184060943) (lf 61026184060943)) (node (lf 7449731087) (lf 1008923977697722454) (lf 7449731087) (lf 7449731087)) (node (lf 2105577) (lf 8190993954647226564616) (lf 2105577) (lf 2105577))) (node (node (lf 102815008792731) (lf 1134992877333479452) (lf 8781442902787499622436) (lf 102815008792731)) (node (lf 1564851) (lf 7822176177757792567324) (lf 1564851) (lf 1564851)) (node (lf 9224371956933029675162) (lf 1112477078286237708) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17114816731) (lf 8781713103371979554824) (lf 17114816731) (lf 17114816731))) (node (node (lf 53328528793629) (lf 1008922874092453972) (lf 8781532981377116962864) (lf 53328528793629)) (node (lf 106115557187765) (lf 900814494748737576) (lf 106115557187765) (lf 106115557187765)) (node (lf 15369789603) (lf 1044933530578911264) (lf 15369789603) (lf 15369789603)) (node (lf 17249050849) (lf 8781532961585907662860) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1006706695) (lf 3293511) (lf 9445777878926756741134) (lf 1006706695)) (node (lf 89464347826474012186542088) (lf 125355600674856) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 125908377215173) (lf 9371972904725949218860) (lf 125908377215173) (lf 125908377215173)) (node (lf 68726792429613) (lf 122060556099678) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 12147957907) (lf 1638539) (lf 122056528871456) (lf 12147957907)) (node (lf 26941189365801) (lf 138552827412566) (lf 26941189365801) (lf 26941189365801)) (node (lf 14698586323) (lf 8412724221582542372950) (lf 14698586323) (lf 14698586323)) (node (lf 2056403) (lf 990879888078798856) (lf 2056403) (lf 2056403))) (node (node (lf 103914654638235) (lf 1116985075893731368) (lf 8781650068370359042084) (lf 103914654638235)) (node (lf 8120639529) (lf 9371720694350722990108) (lf 8120639529) (lf 8120639529)) (node (lf 9298167940976811278492) (lf 1112519959240359948) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 141304224522429) (lf 8191048000041778364428) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 123705863954585) (lf 1135030260728823904) (lf 1062970470955843644) (lf 123705863954585)) (node (lf 139100905971869) (lf 9150449844055423057960) (lf 139100905971869) (lf 139100905971869)) (node (lf 125909316706469) (lf 1112518861339328548) (lf 125909316706469) (lf 125909316706469)) (node (lf 3227913) (lf 9445804899425009385484) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1188972293469052934) (lf 3318163) (lf 107762474844186) (lf 1188972293469052934)) (node (lf 8560081976655523119240) (lf 138550008840236) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1486246157188972554) (lf 8486529190285791756334) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 139104127590605) (lf 1062977067421630568) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 954862087519223940) (lf 711652313336627224) (lf 8191237162221244547104) (lf 954862087519223940)) (node (lf 11879686313) (lf 7084252369413516525592) (lf 11879686313) (lf 11879686313)) (node (lf 1098999269653364932) (lf 9371981942711529554020) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16712114389) (lf 14765064200) (lf 16712114389) (lf 16712114389))) (node (node (lf 14832607389) (lf 1008913530592428078) (lf 122058407919676) (lf 14832607389)) (node (lf 105016045559963) (lf 1035937875927810076) (lf 105016045559963) (lf 105016045559963)) (node (lf 123710025195679) (lf 1062947927880466446) (lf 123710025195679) (lf 123710025195679)) (node (lf 141304358756543) (lf 6493992581253686394892) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 55528357437477) (lf 95667712540696) (lf 8781713136357328388164) (lf 55528357437477)) (node (lf 12953575611) (lf 8486511172588747358248) (lf 12953575611) (lf 12953575611)) (node (lf 7449944167) (lf 15570722920) (lf 7449944167) (lf 7449944167)) (node (lf 3162395) (lf 8560009904213916385294) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1204359) (lf 3473717) (lf 129751902421006) (lf 1204359)) (node (lf 125906229436549) (lf 123155772080156) (lf 9445795942803289505896) (lf 125906229436549)) (node (lf 141300197744829) (lf 9297996777246626889772) (lf 141300197744829) (lf 141300197744829)) (node (lf 16712016103) (lf 1112516663121346608) (lf 16712016103) (lf 16712016103))) (node (node (lf 1155085) (lf 3252619) (lf 8560172040397571784730) (lf 1155085)) (node (lf 130304007577741) (lf 136351925076026) (lf 130304007577741) (lf 130304007577741)) (node (lf 14832738501) (lf 8486457142587358347328) (lf 14832738501) (lf 14832738501)) (node (lf 16040960177) (lf 6936606350433440595976) (lf 16040960177) (lf 16040960177))) (node (node (lf 12416458905) (lf 837755301926486044) (lf 107763145932836) (lf 12416458905)) (node (lf 12416622757) (lf 9150539907251877609496) (lf 12416622757) (lf 12416622757)) (node (lf 1549304248956256280) (lf 1112516660436992008) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 1153058410315284664) (lf 9445615746041636225032) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 122606218076303) (lf 1144019867797536832) (lf 129757942218856) (lf 122606218076303)) (node (lf 35738221977629) (lf 900812295054360606) (lf 35738221977629) (lf 35738221977629)) (node (lf 123710025212065) (lf 1153006175592538138) (lf 123710025212065) (lf 123710025212065)) (node (lf 14167680481138641207360) (lf 8191147079233580695564) (lf 14167680481138641207360) (lf 14167680481138641207360)))) (node (node (node (lf 4630814725) (lf 3522881) (lf 9445615749340171108366) (lf 4630814725)) (node (lf 11745419399) (lf 136350046027806) (lf 11745419399) (lf 11745419399)) (node (lf 9445602264933595480224) (lf 9150539918246993887276) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 8255283307) (lf 1071960077420576828) (lf 8255283307) (lf 8255283307))) (node (node (lf 96217938911367) (lf 10201686040) (lf 9445795899922336022554) (lf 96217938911367)) (node (lf 97318524477583) (lf 16913072252) (lf 97318524477583) (lf 97318524477583)) (node (lf 16040845519) (lf 1035951073020133472) (lf 16040845519) (lf 16040845519)) (node (lf 1153052362330144944) (lf 9445372551661757775880) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 8043492070650799079562) (lf 1116979578335592478) (lf 8707709969688055742500) (lf 8043492070650799079562)) (node (lf 1564823) (lf 9150341751067296202780) (lf 1564823) (lf 1564823)) (node (lf 139103053766869) (lf 16577036300) (lf 139103053766869) (lf 139103053766869)) (node (lf 9372081034554964132026) (lf 6051171644292049518604) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 53328528777241) (lf 1117009268907638868) (lf 1071977669405294640) (lf 53328528777241)) (node (lf 139100906021045) (lf 8486276985408123666472) (lf 139100906021045) (lf 139100906021045)) (node (lf 8634112179769926238370) (lf 12013830180) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 17249018049) (lf 1062970467734618124) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 319495) (lf 3244363) (lf 7231844337501482516506) (lf 319495)) (node (lf 97318121824393) (lf 139649252048936) (lf 97318121824393) (lf 97318121824393)) (node (lf 8412670170696942895236) (lf 9372080991117006307372) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13429788191944845590572) (lf 135805525524588) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 14295670931) (lf 14362435670) (lf 140748226822176) (lf 14295670931)) (node (lf 11215908654132681343016) (lf 136354475212896) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14698569875) (lf 9150621006130030886998) (lf 14698569875) (lf 14698569875)) (node (lf 1728691) (lf 90169080578056) (lf 1728691) (lf 1728691))) (node (node (lf 14832345243) (lf 864785695783780396) (lf 8781713118765142343716) (lf 14832345243)) (node (lf 16711622837) (lf 9297969746852769595420) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701915) (lf 1112477078420455438) (lf 69825498701915) (lf 69825498701915)) (node (lf 139104127525053) (lf 9445426597056309575692) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 123708011454621) (lf 1117018065000661092) (lf 999920076709412932) (lf 123708011454621)) (node (lf 9298023808194401697948) (lf 963880282695057448) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 134705812644005) (lf 12013928496) (lf 134705812644005) (lf 134705812644005)) (node (lf 3178765) (lf 990876589946519566) (lf 3178765) (lf 3178765)))) (node (node (node (lf 110512261111943) (lf 3457381) (lf 129752707727386) (lf 110512261111943)) (node (lf 1417261) (lf 13423198254) (lf 1417261) (lf 1417261)) (node (lf 1925325) (lf 9297996781644673400884) (lf 1925325) (lf 1925325)) (node (lf 69826438291503) (lf 1071984262649856104) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10268893331) (lf 864774700667502616) (lf 9445615759235775758368) (lf 10268893331)) (node (lf 1466419) (lf 7822176175558769311768) (lf 1466419) (lf 1466419)) (node (lf 1108007568553951382) (lf 9298276032309361573990) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980549813) (lf 130851011411976) (lf 16980549813) (lf 16980549813))) (node (node (lf 18144022454287) (lf 1116999921649516590) (lf 140750105870396) (lf 18144022454287)) (node (lf 1126004373065261234) (lf 8486457122796149047324) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 122610245099679) (lf 720660606197432346) (lf 122610245099679) (lf 122610245099679)) (node (lf 9445881521099733975230) (lf 8191093036038052151308) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 88255274378863047984037892) (lf 13423018008) (lf 1062971572614955102) (lf 88255274378863047984037892)) (node (lf 12819325103) (lf 9298194933431208296488) (lf 12819325103) (lf 12819325103)) (node (lf 9076870068535266394278) (lf 16577822828) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3178785) (lf 90169483231246) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1335435) (lf 3408183) (lf 990888684574605326) (lf 1335435)) (node (lf 8412526037914533249156) (lf 138548935098396) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115557171361) (lf 8412580083304722071596) (lf 106115557171361) (lf 106115557171361)) (node (lf 16712016101) (lf 1071955129416925232) (lf 16712016101) (lf 16712016101))) (node (node (lf 1206988891270258698) (lf 3187075) (lf 999920073890840602) (lf 1206988891270258698)) (node (lf 130304812884109) (lf 117660629778496) (lf 130304812884109) (lf 130304812884109)) (node (lf 14832738445) (lf 8486511185782886891584) (lf 14832738445) (lf 14832738445)) (node (lf 17248936113) (lf 8707493781512778776584) (lf 17248936113) (lf 17248936113))) (node (node (lf 1269787) (lf 954870333855924252) (lf 129753378816036) (lf 1269787)) (node (lf 16443154597) (lf 9150593950447406153752) (lf 16443154597) (lf 16443154597)) (node (lf 14832853203) (lf 1112519958971924488) (lf 14832853203) (lf 14832853203)) (node (lf 8389615675) (lf 1071977666720940040) (lf 8389615675) (lf 8389615675))) (node (node (lf 8191075032088930599054) (lf 123158725681248) (lf 140753327095916) (lf 8191075032088930599054)) (node (lf 68723839311901) (lf 7822194193255813709854) (lf 68723839311901) (lf 68723839311901)) (node (lf 17248821469) (lf 10737836064) (lf 17248821469) (lf 17248821469)) (node (lf 17249067257) (lf 7231970430594467725324) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 13221568645) (lf 3227973) (lf 1071977667123593230) (lf 13221568645)) (node (lf 1384489) (lf 95668786282536) (lf 1384489) (lf 1384489)) (node (lf 1728707) (lf 9371909854331165917228) (lf 1728707) (lf 1728707)) (node (lf 15906726115) (lf 1044942877702815812) (lf 15906726115) (lf 15906726115))) (node (node (lf 927837191354310794) (lf 10604339230) (lf 6936714450018637217824) (lf 927837191354310794)) (node (lf 131404458745999) (lf 125358553464916) (lf 131404458745999) (lf 131404458745999)) (node (lf 1695945) (lf 1117019164847833190) (lf 1695945) (lf 1695945)) (node (lf 2007267) (lf 7231817306008113594376) (lf 2007267) (lf 2007267))) (node (node (lf 1286173) (lf 783718703467708456) (lf 8707745998485074772004) (lf 1286173)) (node (lf 2023575) (lf 7084324429206577840156) (lf 2023575) (lf 2023575)) (node (lf 139103322218709) (lf 120958292688908) (lf 139103322218709) (lf 139103322218709)) (node (lf 14020102025499227619388) (lf 8190993956846249820172) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 10625756950164884652056) (lf 1035945575126450262) (lf 8707908134668730171440) (lf 10625756950164884652056)) (node (lf 106115557138605) (lf 6641611585233067819048) (lf 106115557138605) (lf 106115557138605)) (node (lf 57731139018789) (lf 846775147242684452) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162371) (lf 8707863078881247084556) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10134610055) (lf 3227993) (lf 90170288537626) (lf 10134610055)) (node (lf 128104984289445) (lf 105564659515436) (lf 128104984289445) (lf 128104984289445)) (node (lf 179227241070598) (lf 9298023799943902789678) (lf 179227241070598) (lf 179227241070598)) (node (lf 15906726061) (lf 1044957171353976926) (lf 15906726061) (lf 15906726061))) (node (node (lf 12147957893) (lf 15301959780) (lf 8560081971703559094304) (lf 12147957893)) (node (lf 1369129474381414440) (lf 136354743648356) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 7852433477) (lf 9150621011627589025888) (lf 7852433477) (lf 7852433477)) (node (lf 8121131093) (lf 990882087102087176) (lf 8121131093) (lf 8121131093))) (node (node (lf 10805813389) (lf 963864887586111532) (lf 14765391920) (lf 10805813389)) (node (lf 12416524441) (lf 9150422815860589019164) (lf 12416524441) (lf 12416524441)) (node (lf 69825364451359) (lf 1112485874513608718) (lf 69825364451359) (lf 69825364451359)) (node (lf 9445872513899808129212) (lf 6936696424625011425292) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1008911880453079196) (lf 1135043454868357240) (lf 1153042464040288324) (lf 1008911880453079196)) (node (lf 1564735) (lf 1135017068535447592) (lf 1564735) (lf 1564735)) (node (lf 130307497435301) (lf 13154803780) (lf 130307497435301) (lf 130307497435301)) (node (lf 3293453) (lf 8781343811501069385742) (lf 3293453) (lf 3293453)))) (node (node (node (lf 756688309476966532) (lf 3195245) (lf 990888685379911706) (lf 756688309476966532)) (node (lf 33538393350157) (lf 136351119769646) (lf 33538393350157) (lf 33538393350157)) (node (lf 1925327) (lf 963880283903017018) (lf 1925327) (lf 1925327)) (node (lf 13503584176538181550126) (lf 1071986465699643500) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10671546515) (lf 963853892469833752) (lf 1071977668331552800) (lf 10671546515)) (node (lf 417811) (lf 900814493674995736) (lf 417811) (lf 417811)) (node (lf 8120885333) (lf 1112466082901360648) (lf 8120885333) (lf 8120885333)) (node (lf 991351) (lf 8191147077034557440008) (lf 991351) (lf 991351))) (node (node (lf 52228882915343) (lf 1008913530995081268) (lf 129755526299716) (lf 52228882915343)) (node (lf 1548349) (lf 9371909845535072895004) (lf 1548349) (lf 1548349)) (node (lf 8265145767599913156766) (lf 16577151002) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70927023841401) (lf 9445471633052583362572) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 99517145063587) (lf 126454038577176) (lf 1071984269427851368) (lf 99517145063587)) (node (lf 17114325167) (lf 9372080988917983051816) (lf 17114325167) (lf 17114325167)) (node (lf 1908841) (lf 17180917811) (lf 1908841) (lf 1908841)) (node (lf 3309861) (lf 990882087504740366) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 9518673074317735018500) (lf 3178801) (lf 9445471634152094990350) (lf 9518673074317735018500)) (node (lf 99517413531813) (lf 92369446043676) (lf 8707908159957497610334) (lf 99517413531813)) (node (lf 70922862567457) (lf 8264952087519248678956) (lf 70922862567457) (lf 70922862567457)) (node (lf 1621361843598311524) (lf 1112496871911751728) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 900812294652502148) (lf 3244399) (lf 7231970438291049119770) (lf 900812294652502148)) (node (lf 59926403915789) (lf 13423247412) (lf 59926403915789) (lf 59926403915789)) (node (lf 1794187) (lf 8486529196882861523002) (lf 1794187) (lf 1794187)) (node (lf 16040911023) (lf 1153057310265835630) (lf 16040911023) (lf 16040911023))) (node (node (lf 7895918115861830975622) (lf 1035911486507892760) (lf 8781695102167609573408) (lf 7895918115861830975622)) (node (lf 1482805) (lf 8265006119719660945432) (lf 1482805) (lf 1482805)) (node (lf 8120967253) (lf 16577003528) (lf 8120967253) (lf 8120967253)) (node (lf 2089207) (lf 8707709954294892953608) (lf 2089207) (lf 2089207))) (node (node (lf 88521357582479) (lf 109964250579008) (lf 15839494252) (lf 88521357582479)) (node (lf 33539064504365) (lf 8486529180390187106332) (lf 33539064504365) (lf 33539064504365)) (node (lf 1843297) (lf 135804451242010) (lf 1843297) (lf 1843297)) (node (lf 70927023611969) (lf 122055186694156) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 7158066364012550996100) (lf 3473723) (lf 990895281644470286) (lf 7158066364012550996100)) (node (lf 6912548903) (lf 102265185058846) (lf 6912548903) (lf 6912548903)) (node (lf 106115288670369) (lf 963880282963492908) (lf 106115288670369) (lf 106115288670369)) (node (lf 16712016073) (lf 135804451520572) (lf 16712016073) (lf 16712016073))) (node (node (lf 918828892453707914) (lf 3441021) (lf 8560289133987883630618) (lf 918828892453707914)) (node (lf 1062952877763625100) (lf 138551351017536) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 647183) (lf 9150620994035402981440) (lf 647183) (lf 647183)) (node (lf 2105581) (lf 6493893499862860808200) (lf 2105581) (lf 2105581))) (node (node (lf 85232590957989897477251082) (lf 1035913685531148316) (lf 990888686051000356) (lf 85232590957989897477251082)) (node (lf 1515687) (lf 6346436651858344083484) (lf 1515687) (lf 1515687)) (node (lf 14967070875) (lf 639588120886624268) (lf 14967070875) (lf 14967070875)) (node (lf 16980599003) (lf 8707908112678497615880) (lf 16980599003) (lf 16980599003))) (node (node (lf 1318945) (lf 138551888011388) (lf 8191237171017337569328) (lf 1318945)) (node (lf 95507501207548606221221916) (lf 900815593589293086) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 6913040483) (lf 1112496870838009888) (lf 6913040483) (lf 6913040483)) (node (lf 17249050873) (lf 990899679556829196) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1613957) (lf 3211591) (lf 9445732842930482954254) (lf 1613957)) (node (lf 57727112224777) (lf 116559507521576) (lf 57727112224777) (lf 57727112224777)) (node (lf 178127595151364) (lf 8486529189186280128556) (lf 178127595151364) (lf 178127595151364)) (node (lf 1941613) (lf 1112519962998456388) (lf 1941613) (lf 1941613))) (node (node (lf 10403111059) (lf 12483387450) (lf 103364830920736) (lf 10403111059)) (node (lf 8781505959783715618958) (lf 123159664394326) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1843401) (lf 9150548947436481200212) (lf 1843401) (lf 1843401)) (node (lf 2023635) (lf 9445426594857286320136) (lf 2023635) (lf 2023635))) (node (node (lf 1279055281669775386) (lf 963877533915988008) (lf 1071977668599988260) (lf 1279055281669775386)) (node (lf 8120639541) (lf 8486276978811053899804) (lf 8120639541) (lf 8120639541)) (node (lf 9298167940976811344076) (lf 1062947927746248716) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 141304224719069) (lf 84671790792716) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 106113677910173) (lf 1035951072684589152) (lf 8781532987974186729532) (lf 106113677910173)) (node (lf 139101174472861) (lf 9297996775047603634216) (lf 139101174472861) (lf 139101174472861)) (node (lf 128108474425509) (lf 999897534573559844) (lf 128108474425509) (lf 128108474425509)) (node (lf 3383707) (lf 9445777877827245113356) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1188963496369373188) (lf 3244383) (lf 9445471640749164757018) (lf 1188963496369373188)) (node (lf 128105521160329) (lf 125355869110316) (lf 128105521160329) (lf 128105521160329)) (node (lf 127556839309448) (lf 1135017068938100782) (lf 127556839309448) (lf 127556839309448)) (node (lf 15906676909) (lf 1071978769118249054) (lf 15906676909) (lf 15906676909))) (node (node (lf 954848893111255172) (lf 16913031292) (lf 8560136014899087638560) (lf 954848893111255172)) (node (lf 11879702697) (lf 138555109113976) (lf 11879702697) (lf 11879702697)) (node (lf 14832804037) (lf 9372081019704308629600) (lf 14832804037) (lf 14832804037)) (node (lf 7852564533) (lf 96766150443016) (lf 7852564533) (lf 7852564533))) (node (node (lf 121508719763613) (lf 864786795295408174) (lf 140749300564016) (lf 121508719763613)) (node (lf 11585104751533025091634) (lf 9371810766343270563868) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 105785658228184424395685918) (lf 1044933529370951694) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 115457138711704186634747966) (lf 8781370831999322030092) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 15235080355) (lf 86871619387416) (lf 8707908145663846449220) (lf 15235080355)) (node (lf 8523341883) (lf 8265105207707556298792) (lf 8523341883) (lf 8523341883)) (node (lf 9003056068993060733092) (lf 14898937907) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3260687) (lf 7231844330904412749838) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 1335429) (lf 3326257) (lf 14765113358) (lf 1335429)) (node (lf 125905424130181) (lf 13423050780) (lf 9445795937305731367006) (lf 125905424130181)) (node (lf 96718788228421268288241696) (lf 7084387488397454164012) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15638257893) (lf 1044931877552939056) (lf 15638257893) (lf 15638257893))) (node (node (lf 1155211) (lf 3482023) (lf 8781496940485470027802) (lf 1155211)) (node (lf 130304007577765) (lf 116560715481146) (lf 130304007577765) (lf 130304007577765)) (node (lf 1810637) (lf 1117002671636545600) (lf 1810637) (lf 1810637)) (node (lf 9372022478413690945710) (lf 6051162634893771505672) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10268893321) (lf 1134990678310223896) (lf 9445804910420125663264) (lf 10268893321)) (node (lf 11363716797751741530148) (lf 1117002668952191000) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1549304248956272724) (lf 882803942382665736) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 113643749955258445950943288) (lf 8560172030501967134728) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 122608365609119) (lf 1116998270033264704) (lf 129757271130206) (lf 122608365609119)) (node (lf 68723570860077) (lf 9298275991627431346204) (lf 68723570860077) (lf 68723570860077)) (node (lf 8657838113) (lf 1112516661644951578) (lf 8657838113) (lf 8657838113)) (node (lf 70926620958785) (lf 140746884644876) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 4630585349) (lf 3350935) (lf 8560172033800502018062) (lf 4630585349)) (node (lf 15503532199) (lf 117658348077086) (lf 15503532199) (lf 15503532199)) (node (lf 7121298999747529801888) (lf 7896161321232462676012) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 9150634525732254580904) (lf 1062952878165819452) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 9961593097067773902854) (lf 3408255) (lf 8781695098869074690074) (lf 9961593097067773902854)) (node (lf 61026049777679) (lf 15302459492) (lf 61026049777679) (lf 61026049777679)) (node (lf 1827023) (lf 1035945575461994582) (lf 1827023) (lf 1827023)) (node (lf 17248886961) (lf 8559928836122088685576) (lf 17248886961) (lf 17248886961))) (node (node (lf 120407194837147) (lf 864777999202385950) (lf 7231970443788607258660) (lf 120407194837147)) (node (lf 1466535) (lf 8264898035527627112476) (lf 1466535) (lf 1466535)) (node (lf 123709890978005) (lf 806234502648332300) (lf 123709890978005) (lf 123709890978005)) (node (lf 17114816699) (lf 9445795890026731372552) (lf 17114816699) (lf 17114816699))) (node (node (lf 35736342749209) (lf 1008922877850550356) (lf 999920075367235632) (lf 35736342749209)) (node (lf 106115557187757) (lf 7822194198753371848744) (lf 106115557187757) (lf 106115557187757)) (node (lf 15772475619) (lf 1112516662047604768) (lf 15772475619) (lf 15772475619)) (node (lf 17249050817) (lf 9445615748240659480588) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 73735) (lf 3342663) (lf 9445795893325266255886) (lf 73735)) (node (lf 97318121824421) (lf 126455112319016) (lf 97318121824421) (lf 97318121824421)) (node (lf 117111478853765) (lf 9150620983040286703660) (lf 117111478853765) (lf 117111478853765)) (node (lf 1639378441399517284) (lf 135804586000478) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 14295441555) (lf 1638595) (lf 127554087092256) (lf 14295441555)) (node (lf 35737416622125) (lf 139652339056726) (lf 35737416622125) (lf 35737416622125)) (node (lf 14295916691) (lf 8486511197877514797142) (lf 14295916691) (lf 14295916691)) (node (lf 2056371) (lf 8560009900915381501960) (lf 2056371) (lf 2056371))) (node (node (lf 121506840682651) (lf 1135014319756378152) (lf 9445732855025110859812) (lf 121506840682651)) (node (lf 12953526453) (lf 900815593455075356) (lf 12953526453) (lf 12953526453)) (node (lf 9298154428528259072156) (lf 1153019920293822476) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 139104664527069) (lf 8559982881516640485388) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 123708011454623) (lf 1135030264486920288) (lf 1071977670210601020) (lf 123708011454623)) (node (lf 139100905906333) (lf 9298023796645367906344) (lf 139100905906333) (lf 139100905906333)) (node (lf 130307766132933) (lf 1071955128611618852) (lf 130307766132933) (lf 130307766132933)) (node (lf 3260681) (lf 84671925010446) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1188972293469052932) (lf 3342687) (lf 14765211674) (lf 1188972293469052932)) (node (lf 8560118005452542083208) (lf 139649520484396) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1695949) (lf 9150611976940543574062) (lf 1695949) (lf 1695949)) (node (lf 139104127590573) (lf 1062977063395098728) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 954862087519273092) (lf 878294296514854936) (lf 8560172043696106668064) (lf 954862087519273092)) (node (lf 12953460909) (lf 8264843990133075312664) (lf 12953460909) (lf 12953460909)) (node (lf 1761367) (lf 9298276031209849946212) (lf 1761367) (lf 1761367)) (node (lf 16712114357) (lf 122054918258696) (lf 16712114357) (lf 16712114357))) (node (node (lf 121508719730829) (lf 1035923581135798318) (lf 127555966140476) (lf 121508719730829)) (node (lf 138001528627387) (lf 1117002669220626460) (lf 138001528627387) (lf 138001528627387)) (node (lf 140202833862871) (lf 1062927585371848718) (lf 140202833862871) (lf 140202833862871)) (node (lf 140203773386943) (lf 6936714439023520940044) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 55528894308389) (lf 98966247473176) (lf 9445795923012080205892) (lf 55528894308389)) (node (lf 12953575599) (lf 9150593959243499175976) (lf 12953575599) (lf 12953575599)) (node (lf 108203214782563847118798886) (lf 15570231400) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195163) (lf 8707583856803861233678) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1335431) (lf 3506485) (lf 130851414065166) (lf 1335431)) (node (lf 6641602578041397330052) (lf 125354795368476) (lf 9445804950002544263272) (lf 6641602578041397330052)) (node (lf 106115691323553) (lf 900825490133614636) (lf 106115691323553) (lf 106115691323553)) (node (lf 15638257865) (lf 1062947930162167856) (lf 15638257865) (lf 15638257865))) (node (node (lf 24740957888517) (lf 3375481) (lf 8707745992987516633114) (lf 24740957888517)) (node (lf 103915460010125) (lf 138550948364346) (lf 103915460010125) (lf 103915460010125)) (node (lf 15906480325) (lf 8265105220901695832128) (lf 15906480325) (lf 15906480325)) (node (lf 1958121) (lf 990868892962357256) (lf 1958121) (lf 1958121))) (node (node (lf 12416393353) (lf 109961632899100) (lf 14765293604) (lf 12416393353)) (node (lf 12685058213) (lf 8265105198911463276568) (lf 12685058213) (lf 12685058213)) (node (lf 1794139) (lf 1062947927477813256) (lf 1794139) (lf 1794139)) (node (lf 1121531563521933496) (lf 999920072682881032) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 122606218043535) (lf 1144021520621748288) (lf 130857453863016) (lf 122606218043535)) (node (lf 68723839311925) (lf 7822176178857304195102) (lf 68723839311925) (lf 68723839311925)) (node (lf 17248821471) (lf 1153019921233346586) (lf 17248821471) (lf 17248821471)) (node (lf 17249067261) (lf 8560081960708442816524) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 9463472261) (lf 3547567) (lf 999920073085534222) (lf 9463472261)) (node (lf 15503581351) (lf 138549069316126) (lf 15503581351) (lf 15503581351)) (node (lf 9445602264933327044768) (lf 9371900847131911159852) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 7449960547) (lf 1112519962461585468) (lf 7449960547) (lf 7449960547))) (node (node (lf 783713206178758790) (lf 13087473688) (lf 9445804907121590779930) (lf 783713206178758790)) (node (lf 105015240155279) (lf 17047289982) (lf 105015240155279) (lf 105015240155279)) (node (lf 14966972559) (lf 1117015866312949856) (lf 14966972559) (lf 14966972559)) (node (lf 111830139851395718072385586) (lf 6051225685288554807304) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 8043618172539944263818) (lf 1134993976845107230) (lf 8781496945983028166692) (lf 8043618172539944263818)) (node (lf 2023615) (lf 9297915703657241051164) (lf 2023615) (lf 2023615)) (node (lf 121510733455517) (lf 1112485874379390988) (lf 121510733455517) (lf 121510733455517)) (node (lf 2072701) (lf 78074720927756) (lf 2072701) (lf 2072701))) (node (node (lf 53330676293661) (lf 1008923973604081750) (lf 8560289146082511536176) (lf 53330676293661)) (node (lf 103916399599773) (lf 9150359772062875484200) (lf 103916399599773) (lf 103916399599773)) (node (lf 1876069) (lf 16577232932) (lf 1876069) (lf 1876069)) (node (lf 141303956119745) (lf 1071977666989375500) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 9597689991) (lf 3293515) (lf 990879889286758426) (lf 9597689991)) (node (lf 128104447402121) (lf 95669054717996) (lf 128104447402121) (lf 128104447402121)) (node (lf 8412670172895966150788) (lf 900818893197967406) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1639378441399468076) (lf 130856649121902) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 10537345157) (lf 14362894422) (lf 7231916398394055458848) (lf 10537345157)) (node (lf 1369121227842879528) (lf 138553498501216) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 8043744303020015894674) (lf 9298194958719975735382) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9224480056518695862450) (lf 6493992579054663139336) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 103914386186381) (lf 878307491996762156) (lf 9445795905419894161444) (lf 103914386186381)) (node (lf 12953526441) (lf 7084387479601361141788) (lf 12953526441) (lf 12953526441)) (node (lf 69825498701911) (lf 806234502782550030) (lf 69825498701911) (lf 69825498701911)) (node (lf 9445872513900345131228) (lf 6051252709085342334988) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 123708011454617) (lf 1135032463510175844) (lf 1044956072983199812) (lf 123708011454617)) (node (lf 9298023808194401632412) (lf 1026930677478359080) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 128108474179749) (lf 16577331248) (lf 128108474179749) (lf 128108474179749)) (node (lf 3195149) (lf 8191048001141289992206) (lf 3195149) (lf 3195149)))) (node (node (node (lf 92919001325701) (lf 3408231) (lf 130852219371546) (lf 92919001325701)) (node (lf 33538393350181) (lf 123156980039726) (lf 33538393350181) (lf 33538393350181)) (node (lf 1679499) (lf 9298023803242437673012) (lf 1679499) (lf 1679499)) (node (lf 13503584176538450182222) (lf 1112519965414375528) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 10671562903) (lf 109964250251288) (lf 999920074293493792) (lf 10671562903)) (node (lf 434227) (lf 7895963151853741735960) (lf 434227) (lf 434227)) (node (lf 135254360342678) (lf 9372081023002843512934) (lf 135254360342678) (lf 135254360342678)) (node (lf 16443547861) (lf 140746616209416) (lf 16443547861) (lf 16443547861))) (node (node (lf 52229017165851) (lf 109964250480692) (lf 14765555780) (lf 52229017165851)) (node (lf 9224227824150620029082) (lf 9150539909450900865052) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140202699612319) (lf 738675004706947098) (lf 140202699612319) (lf 140202699612319)) (node (lf 9445881518900173848766) (lf 8560027917512914272268) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 88255274414894044026257412) (lf 116558433779736) (lf 1071978771869712478) (lf 88255274414894044026257412)) (node (lf 12819325087) (lf 9371981909726180720680) (lf 12819325087) (lf 12819325087)) (node (lf 1108013067185963174) (lf 15972810803) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3211553) (lf 6493992582353198022670) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1597579) (lf 3424567) (lf 8191147080333092323342) (lf 1597579)) (node (lf 8412526040113556504708) (lf 139648446742556) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197728441) (lf 9150449846254446313516) (lf 141300197728441) (lf 141300197728441)) (node (lf 15638241481) (lf 1112519961656279088) (lf 15638241481) (lf 15638241481))) (node (node (lf 9887652997285959254020) (lf 3219847) (lf 1044956070164627482) (lf 9887652997285959254020)) (node (lf 846773498580074636) (lf 123158187999296) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 15906480269) (lf 9150593972437638709312) (lf 15906480269) (lf 15906480269)) (node (lf 1958065) (lf 8781280757807751200776) (lf 1958065) (lf 1958065))) (node (node (lf 32437673631771) (lf 963856091493089308) (lf 130852890460196) (lf 32437673631771)) (node (lf 9002857885867424759972) (lf 9150620972045170425880) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16846135515) (lf 1153019920025387016) (lf 16846135515) (lf 16846135515)) (node (lf 8523833435) (lf 1153042460013756424) (lf 8523833435) (lf 8523833435))) (node (node (lf 8191210140627843104918) (lf 125357748936804) (lf 140753461313646) (lf 8191210140627843104918)) (node (lf 33538661785629) (lf 7895981169550786134046) (lf 33538661785629) (lf 33538661785629)) (node (lf 15101304993) (lf 12013797408) (lf 15101304993) (lf 15101304993)) (node (lf 141304358969537) (lf 990895281510252556) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 1155205) (lf 3260741) (lf 1153042460416409614) (lf 1155205)) (node (lf 26940786663433) (lf 98967321215016) (lf 26940786663433) (lf 26940786663433)) (node (lf 1859779) (lf 8412724198492798189612) (lf 1859779) (lf 1859779)) (node (lf 16846266603) (lf 1112516664463523908) (lf 16846266603) (lf 16846266603))) (node (node (lf 7600842271574514024582) (lf 13087637548) (lf 7231862355198526914592) (lf 7600842271574514024582)) (node (lf 855780697969049742) (lf 126458065109076) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1843407) (lf 1135043458961997944) (lf 1843407) (lf 1843407)) (node (lf 2007251) (lf 990876589543866376) (lf 2007251) (lf 2007251))) (node (node (lf 18143888236557) (lf 864783496760524840) (lf 8781532974780047196196) (lf 18143888236557)) (node (lf 9076653869361316282518) (lf 900814493943431196) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 123709890928797) (lf 135804451127308) (lf 123709890928797) (lf 123709890928797)) (node (lf 14020088513050675347516) (lf 8559928838321111941132) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10625756967207516225564) (lf 1117010364661170262) (lf 8781695110963702595632) (lf 10625756967207516225564)) (node (lf 106115557138589) (lf 900815594260381736) (lf 106115557138589) (lf 106115557138589)) (node (lf 59930162274341) (lf 1112492473059868708) (lf 59930162274341) (lf 59930162274341)) (node (lf 3227907) (lf 8781650055176219508748) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11208351879) (lf 3277145) (lf 6493992588950267789338) (lf 11208351879)) (node (lf 101716168319113) (lf 13423181868) (lf 101716168319113) (lf 101716168319113)) (node (lf 15638012101) (lf 1008916279371497518) (lf 15638012101) (lf 15638012101)) (node (lf 139104127639781) (lf 1112516666208354398) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 14295441541) (lf 15436636262) (lf 8707655924293503942688) (lf 14295441541)) (node (lf 97318524526761) (lf 138553766936676) (lf 97318524526761) (lf 97318524526761)) (node (lf 121510330785989) (lf 9298194964217533874272) (lf 121510330785989) (lf 121510330785989)) (node (lf 8121131061) (lf 8191093033839028895752) (lf 8121131061) (lf 8121131061))) (node (node (lf 12684894365) (lf 1008900883859898412) (lf 122057602613296) (lf 12684894365)) (node (lf 16711622825) (lf 9297996768450533867548) (lf 16711622825) (lf 16711622825)) (node (lf 69825364418591) (lf 882803942785318926) (lf 69825364418591) (lf 69825364418591)) (node (lf 9335178535360133824700) (lf 990879888347234316) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1008911880453079192) (lf 1135043458626453624) (lf 8560289157077627813956) (lf 1008911880453079192)) (node (lf 4362592287) (lf 1144024267790204968) (lf 4362592287) (lf 4362592287)) (node (lf 134705543946405) (lf 16577495108) (lf 134705543946405) (lf 134705543946405)) (node (lf 3326221) (lf 9445426598155821203470) (lf 3326221) (lf 3326221)))) (node (node (node (lf 900803497552822404) (lf 3244397) (lf 8191147086930162090010) (lf 900803497552822404)) (node (lf 59927477755949) (lf 138550143057966) (lf 59927477755949) (lf 59927477755949)) (node (lf 1695883) (lf 1035937877941076026) (lf 1695883) (lf 1695883)) (node (lf 110621361574202983892762670) (lf 1112519965682810988) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 14429642899) (lf 963877532842246168) (lf 1153042461624369184) (lf 14429642899)) (node (lf 1482931) (lf 7822194189957278826520) (lf 1482931) (lf 1482931)) (node (lf 5839167513) (lf 806234502379896840) (lf 5839167513) (lf 5839167513)) (node (lf 1040503) (lf 8560081958509419560968) (lf 1040503) (lf 1040503))) (node (node (lf 88521357615255) (lf 1135014320561684532) (lf 130855037943876) (lf 88521357615255)) (node (lf 35738222026805) (lf 8486511165991677591580) (lf 35738222026805) (lf 35738222026805)) (node (lf 9371954918371161194654) (lf 792718200235491354) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70927023841377) (lf 96766418878476) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 125905424130211) (lf 136349643374616) (lf 1153049062720667752) (lf 125905424130211)) (node (lf 17114325151) (lf 900815594528817196) (lf 17114325151) (lf 17114325151)) (node (lf 66527500755045) (lf 17181335680) (lf 66527500755045) (lf 66527500755045)) (node (lf 3375401) (lf 8191093037137563779086) (lf 3375401) (lf 3375401)))))))
set_option maxRecDepth 524288 in
private def p40073 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16042c5915e91eb23d499085790f4624ba47ad321090e11fc98e858103661e8c46448eda6424bec47692c125ca1e8c47a88fd8b1e459a47ad32111b123b697d9321034e23b447a8901136e23f44c5930f0f3e14144e448fda64215e497d48f5a5f623b40d39321131223f42bc88f5261e1e7c280890a93134bec0dc858f0a1a140c8b389bf0f3e2622476d321090e11fc2be88eca5f74c840d38487012611fc04892fb0af60674476d31d126224cc28188eca5f74bec99081a7090e11fc98a93338b024c7a98ac09301220fc4081819aa5f74c8439b81a7090e024c005847f00360244972819d265215ec385810325f61eec35687170dda1bbc07552fb8e16459c98a92f58d7e13da972d2e513164bd448052e5a5ca4bec47a52e583724b92998d321034e121c23f9167261e160498e89330efe24e2997c3f30f4610da98fc1a7012602440ce931ea65b121c23b88b90a9a4c9258ac01f003a002c009847f01f62c5246ac50511a94c96049808f264a41f21b4c2f9023e0da2995c2f906d14ca60498091264f0ca4192819aa61f024c048930ea64b04fc7c95323915a22aa990c4c711994c7e45e931d8126024498e907f02ea407a98ec093012205dc0bc8fd0931f4b744c7531b8e0a0d7c38953198a3205f40925317866a10da98ac71513294c4e049809101ee03640cd88c507ee0fc4463840d119120ee44f883aa623211443d530f87e210dc194819aa61b1fb43ea530b80664c0c04c527b8c5a49ea984c103260f132c27b530581364c0e22293018fbe20bc42148f192be258428688f0a5ff212444a87e48af3069c049801f003a002c009847f01224bfc0ce857907fe066c58a88d9037222d297fc8bd0366236297ec8bd035e22d2409c89b102520864568820a5f706cc47652f5835e06e4499490f939a06e44874965a5ea2592977c8b925de22f2979c61925e54be638386190d0a09ca97bc8c911c21e1447452f592aa1e144b052f3845e17da975c81106194b8e38286250e254b1e38292c6a5c31bc43318756a5bf0fc421b52358de24b7a4f0c08f25c126564ca89e08fff092c19092350ffd2656971899490330fe497547c58f8a2062186c2f706194bc638387230ee14bbe0d588c8a58b150c0ea8093011e4b12976c6630eb920064478800a5d7024c180872f06f54ba6335875c932b26543c789d0a5cf1bc43ad52e5836224ba971c7830f0a262a970c66b05494b7e33187589023204444c52dda5ba27343c5898aa5bb1e243c78990a5b703dc1ff819a834303dc1f8819a833b067419a81a0a5b306f496bc7d7113e1fda96ac6f10cc617843658756a5830ffc96052d38dea1d6a41ac7c510694b4684f8fb3027e43e2967c5a90bc14b06049809102064b02966c7050dde0d5438952cb8b5217da419c83310232294408481b8e5e1dd23e3c7c710360c82964c2370d0e17e2963c6e90e254b161e38170a5871b3c19f52c18af2069295fc3010e0e1cbc36b52bd85fe0c7a95dc08f003a002c10e821b07960a9295cd11122c60a1c7bf52b78512456295ac3e30e3a0d9e17c836693bb1e344ee42c58e461dca161c2c306660b12959c16103c14ac6582850715fd4abe0f1823aa55b148409a52ab830605fc09c876186020dd4361833e8ebb1d8435d875ca5531c143758b18a54f1b2c2f1527186020dca4a6c705254d2526379875e928725244a68507128517ae38292708bcb1c2411985b10be910e62f286bd0bd510d621c832508692f365e88bcb0f062f32953c35f0dda1c5a952c16109ce1522951c6f70bc14a863d283f30ee94a7e1ae8270a53b0104912529b823605760ae9296a533036c94bc08f007e028a94ac11b031e0cfa949c3590396046a214c42908320cfa43cc8410c121f0e3e18878a523023c14d849f00820292947d25b251b497c945c87f2513225441e5287866610c2942c49d007e05ac051528386b61c62940cbef0e0a4a0242dc83b113e216a940caf924e62fba90fc043243d49fe382927aa4fb023c0218499014949ee1af871893c327844e48787131d49e61ab835d03bd49de35d86cd09d949d614680a4900b223c4024273845e17e2136c26d064e09ca58cc35f0e2d2c5607b80f50afa121c0134b1396262c5458c84fb163949ce1b08718a4e30d8438b526f962e2fac5f784fb17c92c5e58b8be709fa2f8a58bc5010a0e2f82589cb11162e13f45894b118a02141c588526d812202ea935c5990b0549a611b85a90be9499e3758710a4cb00c413c809b24c70b5c930c7d7113e2022912c08f2449497e2dc802f088d497604d87c18fb21f0441e8446a4b716e432852598b7e00d422352578de21b5a92ac02d048e01a2929c63b0915494608980e4a49f21043fec86d0ff9493629186d6a4970144924c2ad0161491e293848a8137022404d5245806a0904921c04f00d1490637487148163022c058523f806a090c2de81f4a47b005c007923b84ca020291cc08100fe0d74135523786b210da422c89d108948d6456881aa467096c040523180a202c2917c5ed185148b63ea922b913a1f82914c111067d1fb644e87eca44f220443687dca44b124c0525223896602ea910c6e10e79035e06580d7004d083e0ff820f004d487e24c8452a43b08dc2fd4cd581f613d2381c7010e063352206c34106fe103290dc5a70bdd08260fd8209004d) (ReplayFast.packedGroup 6 0x32da9f1c2872225021e1328085810a002404353e18de21d629efc04f2481088602793988433088400782188177024402f82bb01754f76266852ca7b7064419f53d98a3a1b5a9ebc03324b94dd60b88a0884cf099c19f47ef913e1fba3fcd3750ff14f5601080eaa7a70d5c21753d1854a08829e7c43b091a11429d7c0910a4e06549d753cd9f3e4f2e872813f21114f261408f80a78f092403653c58f961f5e44f87d6a787102c54c53c19c4a389c19f53bf841609b29dec40b22e94eee21e848aa7730a048b853b7a6de2a7a9dac43b0092114a9d9c02b27014bd604992f4a763146c2a453af826a005405c53ad9f62050c84e53ab8e5a1dd29d4c02b0492026c9d3d26105b92fe65fc8bf10f062ff29d2c35926ce046a9d1c057274300e403e539fa67a15329cec70d1f754e561f8939503450dde18083f706ed4e6e3eb889f0f964e660858066a0af415c0a281411e95415e7af814320ad4d065548a9f0f062a9205ec091017202f400c9340a72f0c041bb5395865210ba9c9c739207d4e4636b9351087e122a27bc70b087a13da9c7d32103754e360aa854ca717100c16c480f905e203a9c4c1dd03b60d642185387862a085a9c2c00926f54e0e12f811700f94e0612492429123224435b537f807e054406180eca6fb005c10d537b802e085a406c7dd0fae21b444f880d0fee0b640df9379855605cc9a753778b6e19429bac8890f9d4dce01985b924b94dc6205936f898e2a629b6c24926d7042c036536982ee162c08581bca6bb006424547cd892a4d72037c8950f9a01b6037800100d94d9e19a842ea6cb0b743e6889510154d7621d935d0a8d4d8e27284df26a14d7e21d935ea52703dc94953618fb64c840e1535f808e115a9aec4e509be4d4a984c70b26114d6e2bd870b020613da9acc22b05810dd6180837491d3146c474535780ae4d5601b8080a50b023c9425353a6a2122a983c70b260d4d4632186410dad4d3e04880bca69b100c0df534b843a0c5419f534982c215229a3c48f0b3e13229a2c10901cd4d0e3b78580a6831a0c245533f8b2a4a9624a92a4a67b1ca41ba533b887e1b5a99cc58b0216070a1b9c4e906e54cde1ac842ea66b124c0ae5333822601fa998c43b08c22622415c88910551f7e41787dea65b0424072532580ae49b2990c8890ff14c7e2c0931d8afe148c98ac70b09ed4c4e28d8580a61f146c3b585930b014bf63798758a5f7024c06192aca5ef024402b80b8a5eb030c2938134a5df1274048816501454b76015809aa5b71c2c3838584a58b11cc23792c18e161c1c2bd527b865e1b4c2fa487990f2111a932c16703c149060158068a437090c93249dd931e026a4e6c28b05e510ae20d842b067d26461828303004d263e9138652931721b44064989808e1254273845092a7061c0c5833e926f089c90d4935a44e1942440c86d11011e8624c80a88b070d7408d457f8b0611ec2bf468988fa12142be456b8e5a1c1c3d0856b0ee11a0634486810915245607f84f490371c1c1fc881a8eeb1c1c3ba43738e521d6218fc30107660c7c1b980450402030c01348c586022312487c0670fc31f8444e87c891fb263c96e89dd139123d61948325034923a62ca854c91ab0134464c09b118f1f5c44f87cb00cd216642c846c918b0fdc1b948bd87e610c238ac7050e2922e6382927a916b1f6403488ad912a1f32455c8e10f12236238cc70506b6189c38c487d8e1a2382419c31704d920c638287188f531ea448a838f12251ea61c883a512a50eee005801306b20d5c03e41a1834223943d483bb034e0f1c41984348f531ea41dd81a710fa20c4419c8330776069c3cd8797263d21f69968833834223943d483bb034e1ec4418d30f11791ea61dd81a1034e002c00d931d0f5222e40d6932511ca23642c9853d086a0f0407647a9a63a0eec0d087a9034e1e5c47283c70f3610d23d4c3bb03424b144724797890e11fc2c093150af50eee0d083bb11c915e63f183df913e21f21ddc579034e0eec99483df0f2e069c0498091090e067423f857b0206066c1fb83dd0aa6236446488e9118e06dc0dc86ff0e4222e445a8769116220d498947978ef610344ca43df834223941ef83bb0126069c048819d0ae24ca42bc879722ce1ea447088d511691e5e3bd92f7081b1c1492043df8af223a41dd81a70126024407b819b07ee231c39086ff034223941ee8337033a154c1ef91670ed2164c4559325115a22e4418931287bf1dec47692f6877715e41dd88c922ce0684243847f07be4c742c288e90f0a1c2c97e88e111da23921efc939126e1e1449a870511da4bf21ddc579090e11fc99988c925fa1dec0d081a70126023c98f88bd25de23942c983df02e20eec3d480db01b20df446388e111a223141a486dd081a20cc18645798342069c04980910af21e5c3d08991139a06cc48792db126d15e699091670b1e15e44c548ed86c249020d0d32111ea06844c5857911ea4c840d0898b034e23b439b8487012611fc04889d125821e040ce932901ee066c8b3857b066e26220d0c1a711da024c04888fd0f460684960c8f52642121c23f89330b024c7247ec8ed06b2069c21b83f3266123d647e88ed26421cdc0d38487012611fc04888f5033a4ca407b819b066e1db41f8857b13131eec35692f50e2d24be2d492a291eb4c84243847f11ea)) (q (ReplayFast.packedGroup 6 0x530607286fb01cd4bde0c684b725ed52fe2d0854ca97b0d4495e54178972505a22cc4a50bda1162a5dc03304f249762de925ca9731f8c3eb809aa96f18fc31e86d6a96b039407394b38df64af2a58c113283d52be278845aa95b4f6436b863f091552ae19a82c4a953173ca0c54a790a22192a52c43b092e122aa2fc4a528bd528e2559342a94308f4034549f808e114aa4ac49729295276a1b87e100c951fe255947ea9370d5438a5499818a135aa4bc021043552562ee93b483e752049ef40ef805609e412092dd0fba1f643fe88ad251249040368445000a042426c81f3060e03a6077800d01d1524e13c824125ba4f1492054918056091ca3194052481523e24b85c90bb211349ec854f0cbe122aa46c5290dad217e9e2809a8b8321dc42f85c0a9171d3c9ddc74127b24eec36b5489830250d2a43c04504360084073548587ea21c2a41d4812765491613c924529034f1496e54618fc61f943eb883b115a518496e547f82fa02baa3ec5dd283151ee2788aaaa8f3015c0e2818b030e51de12a807ca8eb1f8c3eb809ca8e70a5493e54718092177422b546f87f21cbc3bc48738b5217d235bc5c110e61adaa36c95301724d3c02e82b7067d51ae05c805d067d51a626584f48d4b1a942f35437895a50da914c1192451519e22d94650889517e2de945ea8cb211441c54638b7a111aa30c03327be07b4223545f888e17b441c884508b951762b1945b90d2212aa2cc8450f910a36020828d0141515e9448444a8ab1dac2bd43778e660ddaa29c0fd0202009aa28d22b015d513e24c815ca89b145c2a4944b89b21112a24c7370ca9511e37b85e8a88b005403f5247896a491aa21c45128831bdc2f1543f8f92211422d543da7d601f2a1dc81d10721112a1cc4990086028aa1bc04d2491171e0f285c6a86b0524a0e54338d9a4c52a18c2b706e950be27186d6916320a4458542d82924cf2a15c5cd0bbe1b5aa14c11104a9501e0229406a84f17b422e54258cf2508e445884ca83f00eca0f5421809a019aa0fc25b00f950760618134a7eb105c9fa541b805602629d0c1132741506624a804709ce115aa0bc2b924d950560198444a82713c449b5411809a02ba9d7c28125b917c60868115067d171e2e385f10b694e7e25c934ea6870134058533d8186039a98cc51d0a3e173436b530f800604aa985c58125571cbc1fc8374a52b0ab4918489382fa224c93ac003015d49ae01080e4962318cc156867a84ab0954131833e926f014422d48b3809a1f5491580b0869700ac1a548a586024e7a451c0932555227e07b9294913b09fc9e440bd897202f244dc0892615225625a93429127023498c48918e0224da447c4af24d52226047927490eb143458845ef8e0217ba1b5c2f906d51c3e37e870e8ed31bfc3b447678dfe1d9a095c08d0255048e0468122825302340944127811a049a092c08d024902ce04580b286130bdc184430b85ee0c2a187c2f7061d02b604580ac815f022c05740998112026204ec0890139027e044809e90e30c0499e4837896e4eba417c4b5261d20a641b88288fe720dc3f9432191360c823f5c82f0fd5214644f88508ff7227c3fd47f190e21fc2439c88f10e921b6452889090c72294451485f914a21ca411c8a51045217643688b2905b21b441648579112217a003c895000d215644a885c90932254424481d913a20723dec89d0f79214e44e88628d6f224c35b446d90aa11b2428c85308d9207e42b846c903b21442364321903e0c823dfc81d0641001e3df80068f7b1ef4003540f8296028c2398134a463129c0459230a80300f422948ed8e0a23b23d0c08f0f411c663da8718a5e71c24979491589a62452162c70705894b8e1af92e2a5931c2496452cb8e124b2a950c70725414ab604992aca4e71c1493952678e0a499a941c70525052c663828b18a4d31c2493442738e1209ca09bc093026d04ce04981328273024c09c413b812604ea05bc091016d02fe04880be8ee31c1c3b8437b86020dea1bcc30106f11de638387788ee71c1c3b94135812604d226bc43d09ad029e04780a68153023c05440a1811e028238bc7050e2d1c4e38287128e231c143884451887611423bbc7070eed17de38485f6a43b1c2490e45fb8e1217ea2f9c7090be517d638485f48bf31c242fc45b5887e16d222bc43b08ad115621d845488a710ec22941e9860607a205cc0910171488e0489222814b023c05240a3811e028a66ac70b19a913ce38584f289eb1c2c27a44f98e1613e293dc43b280102ee25c80ba8d931b2493d52a989664bda312c62525511c0e37e8702a43f10ec90f540d8a2e502e26c854890d3222443454098e1a1832a03c33f022a0c54072540590761f2aa01c25d04355006024849509ca177c22b53d98a3e4f6241ec83d112a1f9442a80af024211b2172c1132746098c12a895305ca07629ffc46f08f615229fec2b5067d222e436888aa7f717142e986d6a7f31d9433d42e592a6024420b82e5067e017405b53f782c2044c0f047ff82261ffa9fac42727d54fce022821aa7e300cc14385bf24b94fbe04587cb0fc6019c057810902e6076a9f5c05900b60cfa3ffd3eb01cd0d2e920806706961ffa9f6c5ed0c0d4fae00a807ca7d3111c945865082cb023c24e8165006e028a9f3c4ff00cd262621d89888fa720bc3e953e58e1a) (q (ReplayFast.packedGroup 6 0x1d5a800c3ff0eed30166028ffb200216e48014c05980a16f42df9048980b40c42dd902e980712740b780a881bf037c0678026967b13d45894b39a8560e7e024845687330e641cf838d18e50e26601838316720dfc59e438398060e0c1c48c04982b0a2460a562f809a5674034562da32a58ae144916e981f3d1c144907498072cec6018395181d58a613e92b722c5585618082ff2c29584eb148b0fac262c3ab14d629256e3dfab14cf771f31589e78381431d8558960b383d6982b0a0c88e4c0bac4a3084605837f18295896b128c0f07163012b12c385072e300ab11c249048e36eab10c42503b903d607c80f5004d587e3018ab0ac3b00bc033561b8066026a487c04d121e02c2b0cc1672c2f1d342a5561582ce10943a683d4ac270a047bb48938fda48ac2558892ac1b16e422354e38066538a8d1c0ff004d448e3018ab29f470a2414391229eef3ddc8d1828322553dde13e827922692c3eb068fa304ee3de2585ca6514c6140453548af9eee16fc7e140ad809a02b2207c71b081e1cf443188ae96132c24b098b0b0a022c3ab09c5050a0632da584ccad16121434658561184fa4c12b07c24904863b82b06c28104f609fc7b755598dbe5562b05c82111414c160199304ac130134034560782860272b02c04501c9580e06080e4ac03408479c9373203557fe2408487066201844c84cc98b7216ec6e04cc785b255fc9184b13962621d4661ccc30a0613fc6644cc3998e142466848758a1621d42828cc2abfb13c47ca5451a8a21f52afdc2810ca557e60b9857ca4eb49d40924551a6864b722a5c54b08e61542afbc3fb058157d624980a2abe70b6440488070fae48ac04d8001015957c609f8281013957be08080f700fd57b601b9550abd712cc26445658eca15924c7c98f013d57a60a792acaa73128c2789538abcf045421381e0abcb044c01c84170842109ca5a93eb018251daaf1c1912a7d57860c080b8abbf060495455dd893e4a5a9a1c02b009a4d0c057924100ce0fa407882cd044a0d2aaedc1172bb30c4c07255d78fba1fa404d8001015d5756027845aaba700cc04c5551893e5542ae8c2170436187496655cf8eee1dc419286bb0e292c663168b188adf15bc95086cd19a91c9e013899104620cfa392c7250e4e122aae6c6650c3e572e22585e0ab93002400b821eab8f0af4ae2c18b269d570e21d84950915561601885bb2b095706390932a881f1c6c3b343e18f020f8420755bf8d021dca65dc48d280132e665c8bdb17b217fc5eb4cb9997618143018cb8997732f43008cbaab7b1c8c3ba55bb8a3612d424555b9806256de143809aab6b17b4ad9c6092b631f0c42655af87fe1de2ad6c7370a8d56ae2a485510a2e1cdcad4c81d10f6194a444c0411111205623e86890af60ffc3b9480190022052aa9d5532839569e0a785210a91569601f816b015150be275942eab47149cad0c1512839567e39b854ca8ab12d4a2a559da8a21f22acdc149030a5072accc28722e1565e00387d8ab2b12dc0c680b8ab271b44322559185564d3aac7c63f0c7a139426f86d6ab1b509c319846cab171d2c2a35589896e15f2ac3c02b2b0b1944ac1d227013556060d582d8aaff48ac403557d8b261532abdc5b927d155e69159564aaef149c0d1555f8df2557aabac00500d155ce0169520a49f493c0fa55718fa601a2ab7d3fd2adb065c05c556b802a03aaab4c5250a465532ab3c0350b7e1122ab2c051094e02ba236c84908d94d16017844500ce13649a255638b1605e4255805109e2158c43795618fd653e2aafc2132579534e23194d281670ab4059555d827253b409a5249895a4922aadc49d02b2028aaacc3470e1d555e19c82c0aaab15342a486f30e4a1b5a397c72f07f21dcaaa9c3f70271554614a80a4aa9f215c425554d8b92176436b554b894e55260ba9410aa8f16fca79545789b2515aa9fc05727fa0954a9f55458fbe027aaa1c19103260954aa0c33f2a7f045c9d1553d820613e242dc44510b61442133c25704cd54ee37885e2aa57015ca959530aa7304fc28c81770ac6219443387ef10920494001845aa7fb02e49fe926caa6f1f0404f553585760af419f553389c252daa98c057283d54be27f81bcaa5b065c0cc833eaa5702e49368117021e4ff61fd93fcaa5300ec02b923289a7134c98a552782aa54960618138aa47546c1105521844250fe02784a309e250faa8fc48b02721cc41ba551d8a36151aa8dc7cb0fae506aa8cc5d72831545e1028026aa2b0c940cf551382ee1464092551180ba017c19f550f809211cc29585292856115aa13c4a5284d4f6e0c993daaa1b52dc245550ba5561612a84c04d2735541e08b93eaaa0b005c10e5503a6a2491aa80d3c5044153fe99087e6a9fb1f2491594f8a67b055499e54fb821e0cfaa7cc4ab02f202baa7bc051094e05d409f94f5815e48b404c54f38c661942a78c49b0e9e13a42a752478126491aa77c54f027253b61fb8870a9d7091c92154e986a6046aa73c10b2841539601985b929c71f0404c54e1806e028aa6fc49f02b9537624f829b008202a2a6dc2790135526e377949aa9b31484a6bd2ad027253562a6818310e1534e24b85cf280152e6a5c9230a9a313c422c54cf89e253362f68caea99700e403f54c986ae09aaa63c4ab02fa02caa62c09301860394a61c1fd004d) (ReplayFast.packedGroup 6 0x4b8e37592e2aef30bec6e98deb247e36ca6bbc6ab00661a4c6bb5767862e08626bbcdf700a25d9c6e94cf985ea35dc67c967e83ef00cc0fb577795d22aa43c58aeaaeeb03dc0d1530da61a048abb9c13f02863692bb8c521029e1532bb7c7370a9d536e3aa975883ef536c13c87dd0ffa07dabb6c26101095dae3988644aecf022c17e82fb2ecd5da600387e4aecf001c3f29248aeb709f4bad43a980724ccc089814928524fd41d457658072044ca16559785fa0bec01995972ba55c1601d9704aec7060c20b81dcaec317c4aec575f8a365d762ca8548ad130114b4441f785f60bdc01881f6a8175054a0595d28f43010c3d052fb82aa4bea65dc46119755d6e17c82f7028a100c1d3561d809e5872aa3c27b2a8d5d66290815b0a9d50a6bac807f28520202bacc05b00b248a412a8084aeaf0a7405248a5891e164445257558bda19e2b6ac58b09e2128c2b1533380724cca925c051094e5b549255233807648caafbd2a92bee5a32ba9c5ed10f15d4601e846324755d3e09a847b01715d369f3845aae9701349f75749819a009a298c53109155d1e26c9304ae8b0134a7c574385024dcab59c48b267710f499d55a1ad661f62a7ec04d29fa4e62ab8c2492ae2497aa77c49d02d6030c29094ef2b415d06376871080cb019400281f4a6a710ec26f852f26a55cfe2db94f28baf117c2eb573d854e297a2ebc5d727695cee2f68ab0ae7300ac9d993c52cdd50c6295934f28625c7aacdc5272b355cde24b935eae6b013ca575733892e117c2e78452a8e3013c3ea8845295d0dde24b9470826304c41bb524fa49e111ab98c0c302755cbe25580aeae5b1364a0a5571aae2210ab95c45f13115ca604580512b195c9e26584f2ae4b015ca0b5723808e1142b88c279013d5ac625796b0adbf015c95496df2d1922c60e584328ecf0f9c390836711621d9a408d71110225562b90c49f01515c7e0618132a95f128ca57571d8bce125c2f1571b8eee206c1f983d6ae331c7439e57178126023c9e6d05727995c56243847f0f2e072c2c0470f869a1c3a453c317043d204e39e8813114d2c663768b18861b1b8c18657138c5249fab88c6df06155c3e1a7970d8dea4af2b85c7ab06b61032994d3292e1303dc08d55998e1a3f0a889d1132b323e02b83c1672ded5c1612d821aae071ba43885701811e0a9412d82a69027204c18656ff87fa1dda3b4c71b0ed15bf61ea96fb87ea0deab4fc6eb0bd51f1638d87c511521cf2adbc4ad2d3d249e3018926a60300ccadb93012acd5be61fe95bcadef1d342a656f58e421da2a8dc02b009a546c03456f38d260a92b78c6ef06aa1c5ab77c3550dde4af2b76c3cb0a9d20ae41587daadd71b2c2f056e9890e11dcb73c59f0a915b963ae88fcadc71b343b949318aae156c49848d9887a594a45ec8db11b2009a3cfc35b0f3e22f2a07c1810296503c051801508de02e2b70ca9f0e322b52b6fc3fb00fe0204af7811704560cfab6ec13d28395b6e56a850313fd498616e926101395b6637685eaadaf0144b6ad2ff284d5b4e55996d1a4e649fc042486f8fd621bab67c8b924e601f2b66c3c308695b2e01894daad931d4c36b56c38a3612bcb6156c7827e0262b42c74d2d095b162a6854909161d4c3a284e126755b0e2c88580ad83054494b56bfa86e0ab4b5e563d895658f216dc24905b55af6abf82d6ad77010414b80a4ad73064c061951ead6f229409c56b586ae10dab59c8ad26d55ac62cc84c8ad5f1ebc0f056ad8bfe2942b4fd69f01615aae0289426ad53187c21c56a789e22b1ab52c5ed17b15676ace8066ad47044c0424529818650d429492ad2d43530427680e6a6fb00249be569f8fd2222c33d54eb805a53aab4ec4a508b95096252942508b95a6e653878719b95a665599697898e2b52b4ac5a90be55a4e3868ab2ad235164035568f898e2ac2b46c05724455a2e01b9224a487013c9219459284d5386931809ca4cb108493243a9830607620acc49d02b253820bfc3a70f1a0ea2063c0c702fe04d2b44c317042d5a1e0a98836ad0b057c21283daad0709440f18216ad03030408780eaacff176c2e586d6acfb011418b821d00420c0c0f19406acf705e4b174937894e24da9dac48d276918e631986390d6d0c6610d821903ca0c6436b5679893e0a740535561a8260144ab0884e9113124c4445677809e13c4a2e845aabf3051404f4937908a48ac0288937015e13bcafc5491809a5242b3ac49b090a196c2a7445d809e1172b39c24100d159c62c884c8acdf0a0404d430f88160c3aa05c13d281559b608589f4acd702e40ef805d00be10aa27ac4cb020613d2934c60f24d159a69868098ab17146c2c9958aaccf124ca70566589321142b31c143112559860218456acbf013c033565d8042003c07553d5808a4f5410f4c319882142c618565b805e539ab2cc58f0b12440a187c58f0385092e1258801061d595e1ba8138acab04fcae9443386b210cab29c0fb2629594619a83250235284e50d8a1109fa284aa82c0092a092326026802b1191593e50d85071429593624a8456ac970114075964980420872b23d50500f955ae01c956b00f959161c08a84ac87125401e8456ac8313bcb1fc4a7126d58f60be941096d313f45b4563b847a01b2b1cc283013d58de2ff8ab0ac6b12cc05c563382da03a2b18c53d0de6)))) (q (q (ReplayFast.packedGroup 6 0x52e004800d0302052cba757eb81720054072834f03b15fa698a8584afcf46c42f691b4afcb0c541b157e38e161c1c2bf57e184ce48a404257df8a32214444257dd8e5a1dca3cdc79b05895f6e37a854aafb308ac13557d787de10c2beac5192b195f4e1f782c0afa3111c9458654af9f2114b9a57cd82e64beabe5c4cb19aa03923c8c7390f21544e3f79512af930084b0257c78c66129440e55758c661294428524f805e49642df827b0482210c92787d32ae95f163dc8434af870fcc3bb57c189165efe3988378af7b030c0cf57bb82d61522bdcc8430fa64daabdbc1e50b695ed60b981c0aafb146cabe57b38c66194abd8c6331de9549610e802101d922460768021043d17be0a895248b83169c2e085ee90ef0c54b25486d90da21dc44857af84923f0abd6c63327d15eae04697aaad27045cb4957ab8a32529c4115557866a555abd4c8411102195abd3c3f1078610babd2c5bf2add4fa601a85bf04f64fa2bd1c2ff06060872bcfc30505fe03aabcec6310ca55e6e0b480a0af270bfc18186c10da6178410e578b8072043c06080e6aef30ccc0cf577384be094419f575ba5f63d22ab6c4e90dad4e0e0a98138832f065c9c1956cae6313c4411572981ee0cfab76c4f11f0d5a4e18a9604a71709fc9c55675908a509a083c10f0182041ab1dc177295956a60b68548ab2f4f6c97d556f8c664fa2ab6d783033d53be26c844287eb0fd416041978076015c0cb94eea70700ec02b938327b54e1e01d825f270d549e0108216aa2f0c5cb1954efa7060cfaa56c1412699528631995a8a92f1ff4032c8ad00c94dfe9bf8151093a1484ad296ed29dd51b6205858d037d4ff6290854e904705dc28c85628f7f208c3df53d58186054cb0253cb8a4204da415c08d10554e8e2939730a61b16fc13d8650a607555424552ad87e210ba8e4c1512e3d38ce20582dc9c5305140df4e238a42549a704c05708cd37f610a95169bcf0034a4b4de185fe0c0c10f4dd984b20c5410c4dd3809652849be4db380ba55b26d8c015027536a618b815f1b4b10841ed4d9d808a367410c95c9043e093c12c8d77060651aa6cec2ff062a51b419c8d9580be4ff26c9c2b7269d36260c081369b03126cb3a86709aff04f40a293cb106e47226bcd303013d35d66ba911e9aef0adc0c580b69aeb0a0c8b94d5982264e8a681c49b295933e625295d49057146440e47bd862e4f5410c81092c751e4e10c95c905ce49b21d3c04f284d0bde12c979083ef12dc02b956e82ff0bfc18083d882630c141808138825303f407b9604800f35dc6ac979d0066022417d82fd000e09d404d87d50f7a012c3f687dd105a1ff42598de109360be417b83a703ee167c09180b90cd61a9c98284d90a96151c09e8517026204a45488d8102fe36520fbc00704ea00cc04d87dd0ffa5e740fb83a784ea0a6416586a32ef107de6ce81f71bb10b6e25b8195017107de0199792800f35dc0038d588257027c41583a68247053c0c092ad002a02e2003c12309661a4c35386ab0256374c17e82f90066001caca80b902e606040c5877703ee0b6c13e8143261a026a16dc6ab1c52388c719972922e907de6c08d951b26362413e9728800f04ac17e82fb0066022402580070fb25e6a095c123092212cc35582fd05f20bec01980891bc2167c3aa81670a96153426c84cd090a145c290851f088a4c1433888390fda1ef402580b902e604ac6bf827919f1048ebce812305f20bdc01986a703ee02643ee882d1bb209f4bad83a7080a36c20fbc6ab024607dc35384352f3a1244259977305b635d46d28db10a4209f420289571c110b6e091978a83ef048c3558da882471aac09185b71bc2374ca7181f71af204fc6ce41f78b6e07dc3aa84910066056c29097590a9a13642c3859d0b221124420885d1b6617446f58d9d1bfa379c386840b0f261d943498df682471244259803301125e746f087550ce25e7c35186a7090a36746fe840b2d2635e409f81230132565c0b987dd00964aa405f898b1a060aac16d569382b65d642a684c72e825a4abd0c0c302a6011418b80ecaf3f1a8c6f5548d8a565232bcec6ab1ba55e6e35580331c46026abccc19525f55e5e26c80e8af2b11ccb5cc4850ce1388e6e9827d1bb1382604892fb02aa5ae26d4c0331c4638246d4979384fa5d6c415809a8a2b1c3428a5669896e06349a754258bda5092091c2fd05f200cc09f966902455e461888218af1f11bc23e8670af1b1be495e546b92a651aabc5c1451bb15e263858103067d5e1e1e9812d07b55e1624d875502ce23a29fcc4a927f15e0e08793a2ae531d94537524f806a493ab8dc4a52e5114a60a485288f8b1dfc3e254c5808a5312b3dd2f12e3559de2519676aac3129cab04399895659ea1c1c399070556161439584a8bf00d4a2f5781805e4e6291dc465247520461a38810a827129ca0955f9805657e2b03c2892c0d58a61be96289f470a047d152b785024ada43ac10910e9576e01c95daa7c70a249f155ff865e57faa31c03528c55dfe0169462a47b119491e576b8b665daababc49f2ead22c61f888b0ad0300e4b40568380765a0ab7ac3e72de958662d09618aefb124c05355c187ce5702ae3c4b92b8d22463008890ab4b1274ad2570f87825c3ab32c0432cc9598624c9660aef703ec98345c78c82171a48ac70b1229) (q (ReplayFast.packedGroup 6 0x5f726cec77b015e56ac17b82df2cd212cc9a7818b0eee488c02f8009006655bc2dc85b70d6211049be8de104b251ac72f876508ce30b216fc0332ade16e42db80af09661ac416f82e31b7e367405c4dbf85ce4df26cec2ab011206046ce86331cbe363c9fc85192aea221216fc2b7056a12ccaca818d0b320024bf18dbf04b20b7c6f0946aafbb00ccab785b923950bde14482752b5602bc25986b100660bdc8cb85b9088e210441c8881108a5f74784d223269e017c6fd8df922e63c244a957dd89661dec15a82b71bf637e477a917328d6108418897d10c9e11a4aea84ef2fba5cd48c857dd896606342cc888f2fba15f2be8c73707b6059c8c442f7ab5602bc019863305ee16e422388411072222c42297df2fa2488abefc2ab27f25f7c1d38eeeafbf5654be8c04b284d0bde14480af09661ac417b9223269e017c0c58ded1be245bca358f0984b2273217bc28904ea02bc25986b1056a0adc6f68df122de51ac21082f7062216dc784873707b6059c8c2576189525f7c9fc55abab561ac43238441087202bc25980332fa234542238841108622043ef8657013e1ce409e914924464d3c00a800900be01740c58dfb1bf245ccbb0833ea2931ce43bd917308424522be8c033226655babd4c737303545261719840a0c700cc319956f0b7e16e48a490633022026aad5c2870066560c2dc84471072454442283a71da9560e14386b12235515ec03911aa8771ce4bd953f585160bda8a8c287223d3c260198447251661126f5c5bf2fa136fe2599595031a1664b348db30012005c02f937d056e5e8c10e833f05c20d4c0ef49cd8842273266dccdb19de1e3c6524da5ab06194268ac5bf0b72454249ad2dd0c6616fc49a4d138d9a1d5a324cd151a260cfa057cdbf0d621acc0578da526e61a7c32447ff84b64df4a584649a7ae37ac8cc803301121ffc39b86490e72474c8e584ad02c2167cc2498050a2e1364a1d47ff80661ffc09e809f0fba2204bd991968fff00cc02291972f663c2443f825b28ae1ffa784c4ad2f66220c3ef92dd1e3237be2cf848f2b5537ae34f80332fe207ac16598251bde37ac8cb825b305a3bc26d2c0af0d6600cc6d28df70b72111c42088811e1240629bdc73730913c2632b8739201537de35890129b4b02bc6df86b100660a2c0af83171b4a1cdc80982af8b725ea422340af9b7e1ac413a8289308e37dcb15869f015d04869fa941e815f0abcc1f8427082e00cc2dc8447107201140578f291c6a38dc784811304b650f2057c0330b72111c41d8839011253948b9804d245618cc256881d27de02bc28b81cf0b3e0484a1a9088855f00cc2dc844710861f4c41c983f24560abc7948f090226096c9a1c1e1098e0212794c8452d5537dec238dbf1bee1a7c2dc8275062e057c6d287370066111c4208881308a210c3e98839245610841578ef51ceb0114089825b26f6507a6fbc69f00661acc3588dbf308e612c2238841110220ec210827502be0c5c6d2873703d6193c23486331cea37dc9a18f28b097108413a815f062e0f441808da50e52011432385b70432087c1278df10042581407685f12c620fdc0ee58478512611c80558498b3e123c2a6584780661ac46df90130b72111c420888104ea057c18b8da50e6e611434f9016b08b18cc32758438e1a162466c58418e6e30746d2878b259a3122c1fc13d29c90abe02694212482042411e81d9055e0bcaacec04d2b3936fe35986b1304636fc89bd13327ad3ca6794811303c2167c8fe51338b7e60fa6dfc647088210e41438289308244cc2dc8033088e210c3e9883b1b7a36fca718aaf027a131c34f9843226e5794256974b1db161060199841088e210c3e9815f08420a1c32384410872610c32384410872131c5575843954207845688109022650849398ee50f1e2b72c20c287307f16e488d5837862e60dac1ec021001e03b29a1c7cb0fc64d0ac19c039306560ee17f830107a156ae01980890c66194c4c7887f027a4a24a2595aab0731194b515837af925a22c1ac51b126d60ce0b087feb0630a2480540878226021a451c52111464bea647c7810efa323ac17d825201560b607892dcb0571ce40a1898eb053111426c942cb04f1b142f0582585165d9a078c4ad009a1f543ec922b115a02bc05880f100cd560e0199582b0474fc47fa5821a7e23b522eac7e51092504a1f4c17303b90d2e2ea86f504310abe0b982ab015903c607883e9055e0d2ac0fd7cf107160763eb883b281551b609f817728d9606e01985470a9a136409e8d78b03314840ad854cb02f00e4b6f53d5862e4f52ba6c04f2e994ff60aa93fcaa3b123c2c8951cb02b027c2db87c0b0271f54c0987d8acfb057cb3e5813908a22b49f35811afde1f52c07c10709e61afc265978b2d02057c95e53e799f2013c9f3580d8b165cc2a97c4fb2a5d602e31b97eead0b0c5cb425809828604fc874561782da585a92dc63324b5601e2dc9806ac1b00ccb06580780665d4a9e5c14f27955ef606097bcb00b05842a55803894620aac00c24924855ffe3ef966eaffb10fc0f28026aff708dc2fc57f98a4204eabfbc31106c5498e931966e8c73059c2a546378c6e18e2bfac5b70f795fce1a7833eafe316dc9eb540f84f244720a5c14b281d5fbe254882aafdb031427648958b2a146c44a540782c2501aba7c6330cf1) (ReplayFast.packedGroup 6 0x24544ff84ff159561566db9029036a3bcc0da94912239614e12d9406b0a316dc26c8d80b09f000ca5742358e4e08d419f5841864e6102c26ca5f05de2a62c25d14f282560d625785913069611e476970b03c1610619282c8b07f044c0b0859f02420782baec51b02c25d72c19c15f08420782c17c4f10b121d94669582d890a153a090c11302425792c15c1610b3e60cc17881e0b04f55847915509aa120262c11c4ab2b394ec62c893b0b02b04fc85058118186601e0a480e4a90f20eca4357f384625a229a1c11308424d0abe8c4c703c140a635586b1205158ae1da80ecabc713fcb1f55ab836a45c2831c0332fa208f4b045029836a465271bc755093619c26fbc6c709d936de0da90148acb12b428c817d0ac936763aa8d80836b00cc0da8db71b3a37dcb92968d255212cc15b902920c616e46df844710861f7c04f813f028a423c71a8e372bc5418e8148df7036a5a3415b82b5255236743588db7015e00cc01c916f028a027c3ec9289088e49642db911b04b65e8c6f88196a05306d46fb8033015e367435890629bef36749b995ab1b3a1ac46db80332052051404f87d5245637dca7b956502e641cc97d9184a05300cc81494f70136422c3ea922b2aca05cc97d91ca9b3b1ac46db81b50c8e00cc144962b2e4a5a34155962d22e616e43198d9cac5736dc0578289218e58ac80580330b72111c41c922b0512539409f916b273641aab15cdb70d6258aaa83c0390102541c04257dda6e6433aa43c447088a16dc26c9486ab07141c532514984b64522831d68d20c636fc867545780ae00e491d41f783ee12dc19483252a7d452614580330882501cc12813d302936dea2b81b504b636dc8a454578d6236dc89b523d82a650726e9c517303536de0da8647088209d46e98db72a5212cc232803b04b63c24c1296892a5616b4bee4f0985fe0c0c10b4db7836a374c143968d09660adc3589725223e36d46db953f28ae08f4bc14dd384ea06d432384411ba617f4784825b24794176087943c9e13374c01985b9088e20e491582871e123fd4a72813f222e41749cdd2fb02e6559291ed83f280d374e1438275036a02bc32380330882374cac1825b2d1260942d6923d2546404cbd094f720e5374e85c825b2d1248f486741b5a7364dcc6e981b52fe30a2477457d58252046a6e9cdd300664e6c2dc844710821f0c0da84412faa3bb2befc69f1de95f7635c85e0afab0a2c2fe864702da1acca03823d28123bdaa0bc447088a16dc26c9416ab2f1364a8e5417808a0a2c18b816d11214e6e0da86b11de1374ec1081b58c8e00cc220939b0bfa497c42187d32faa12cc0da941729ca4dcc09e8145027e09d4acb934f2446002400b804b00be01746e99241047a0bcc10b83f12e121be4c13559784ea17f4323844105720ad45508dfb20ee37e48c49173280e0964acb5417a73602bc550932d8d3e434a550d25f107207e642283a6836b4e6cbea925f10861f4c2dc85fd0c8e00cc220843903f2539455784c715a206d40db80671542012c174922283f300cc9cd925f10861f7cbea97dd013e04f46df87d310821ff42dc80af2172434c123941703f20054004804b060e4cb403557dd815e0a1c85c57d5a4be210c3e985fd0c8e1104a729373027a09d414497d52fbe596cbee900aafbf497c42187d326e60a24bea80af1fc6431c92f88430fa60134920823d26e609d4a72813d0bfa191c2209406afbb501c11e936aafab4fc405790b92cb6608aabdc40d0e2a1bb42a7534b808a5e8c00b805d269553b697d8e2329da4ff29cdc6b12736013c019809b0fb222b4bc0957aae130bfcbf9539b815e191c019844104ea56ac9cd86b12c5a5c24bea809929c6226c3ec85b709b222b43de57d5827a04fc839918527aa4bec0c88583280d5c26323939b0d6258b4ad58275015e404cb8497d5047a546ab84c13d027e5f44839918504b24f54b8492faafab538c2db803301321f6445682892cb660babe8c033304a0c5cb4485b70042111cb02884302125d563e99420a73756ac9f880332736548c09e813f20ba20dca909118a73756ac9f880331fea0134baa939b01315d562539117027e417497d81730066577e085959cab5702bc35890ce8f7b0a2c3de557b815e433aa03c045062e6094b44802103ca4a8c0765153827e41ca8a7c8450fa94526bf89824a0c70ae48694f09a7e202bc85c4def8efa204217bc76326821e143c38ad485bf05340ec40af8d3e1acc05782df233d02be05780331b7e1ac416f82f69b7f18ccabd49cd8a5a122a057c0af05be1acc8cf40af85120a1c16f80af011236fcb3486b10966488c9a7804b030237bc3599175139a08f4c0382f69bdf1acc8a9914f20ce12a4bea4dbf8c660b7c01982ab0d620bdc2dc8d9d888e210468ac88b094a5d5217bc6b323310b7e05782df00ae52c405782df2d1a0aacaef972525ee1ac43238033088210e417b90631a2a111c420884311021f7c04f813d2292195a17bc089050e454488c905d0c665d8216fc69f015e12cc01995ab05ee0b7c6ce85b9088e210444086570e723c2439c82b5056e37ec6fc917328d6108414583112fa13676358919685bf0bdcad580af09661ac401986332ade16e416f9223269e005402f805d0302062c6ce828b1b7e1ce4c15909f094a37ba6dfc0332ade16e47168e2b280e))) (q (ReplayFast.packedGroup 6 0x5632ad9c24724855516aa2888288db11b4b9a41f7805a07daa95c5ed048e16ecad9969caa53013c1239691284d4c46a1393110ca135deb9a8fc083ef0884143885e832f07dca9484611aee065c0fb80572961065e0cb88238122015c411419783ee096c01d81970bfa12cca9594579e120a3cbc948239ab25d4a0cbc1f704b6208ca2b8e3d2d1a4aa415a82b7032d51e63e1860a83ef51e402b975103ee1b1435c8cbb0d56178aa3cc1f71aef208c6ef41f79046015cb92809103ee35dc6ac8e449aef5d4c6bb523b82a250e26bbc1f710465c948bf41f79046015c04881f71bba356621d803d13210b9625287650b1213c42b34263a87200e403f80db2cc907de91d81f70072015c6bb8d5905ca09541319479301d5d8e0bb9762ac7300c4b1c523baea648eaaa1d27319b954fe2c597f4a47700e441180572d1a4aa4259923b056a0adc0b9953f2a8636cc8bd917921925d8c83657f589e2333abeac5ed09e22b22be8c46d29a15e6e43d8650af0716ac32286bb0bc527f628289fcaec7146427896d528b61162ba9c03d08c25b7ab13d115050e3e0aa98c5bb28154d263668758980f301c5d881ef187d4c9607d84f8a25f0a24143912ea4bb45a414191149047208ca98810f269212cc44493249a2b0a44bcd482390465a34171968a90475c949a48f8d1046015c01c923b2d1a0ad415b82ab269234546988d2f05ce497268ac63324b2210468a8f8890475c9402b803924765a3415a85f90d56110421c93491ef2589c7e1412589e205dc41185190282219443387ef1092613c0924887910a221c41d8849088e0004a135705898e333ab64c5bd23f5589e2f685bd15b536ce25b8db2aa8334d4699833eaa7300ec78454878b7a5d4a992d325056e34d4699953ea83f1b140f454179f4205047b1540b988e2ecc3018c48a7df162ca9c53498d565a3415b84b3036a37cc6fa953f05ce5e0a9a2ce7d1cfe0cfa16fc18105bd4d0e21685a103c14b0e3b28ad8a4bb5e0caa051d180661f5c41d8099088e111409e9850a39b222c33b514981ee067a874c7553031430e3a69818a11b1d14b6450638d864b0a82dc6bd0c892dd69f18b749b6f057c18b83d0981f138406280e68f7b0c5c3de489189364d223dec04511210e6681483991b6e1ef482d803301361f5442281b5181e00cc04d87d5036a615c91594f730b9416e019809b0faa211498284d9036a416c607c69f181d416e089982a9c5f163c0df47bd9b6e1ef41cc9345036a38bc7798033036a235408590d09e0f6024846814520b538be247930509b206d401981610b3e5d7435985490a96148428e851f0eb21ba437a80e90212335446a9627142536a62228c1589b25d723dec399205217f460a91491c5e305414590290bfa1ef47178c1520520a2c6d44e2f982a0e6481485fd229206d41cc8c1505163ac4019809b260a1f6426c88ad25125fd42234c15873240a40198c15268649747174e75aaee04e2717c1b51c5e4512718c3c901d538be01981b52186026cc2a87d4982b40a41cc81b5006649748014b75982a45c2596cb2d16ea180c5bb4c0fad564802452c05128bd1ffe24798350b221f5441c940a84b30964127833e87331ffc717804504ea40a42fe81b50732096c45294e30b6e5c149be821903ca078c03e85f701b22866503860114312296022827504b63c24220813d30a6602473a88a51c62423471192fb07ee0dd435d86cb0bc23764b82937d03c60cfc087941e87331ffc6db8399036a3bcc01980990fb222b40da804d273243421ccd0290bfa09d46db8e2f0ffe1ef40da8c0f073239d68e6814521f5303e76881451e0d0e660da87ff301204f47178db704ea00cc1cc88a5828a43421ccc04d21d24234711852125f60fdc45291d103460e64a7c80f7047a521c3f147bd836a00cc6078e7529c6026444d85b70fb2136445687bd1e3539d618b8045036a00cc09e8f1b20c61f2c41d8891888e11142db84d91121303e18b81b5006611040b69417280e210c11e82590fbe1f4cb0480991da204fc76192fb2faa4f523ffce2f008a09d481485fd0882303c089825b0ffe39d478480850b6e0c74a7185e1027a1b1409097d0981f303c9a2c1b5230d303e8148db71c5e09d40da81611de6303c02680450066538c04c951b0b6e1f6411e88ad2512379c9a24c0f82c209d46d481b50066013460785b7088e20ec2cf869f27de12b48cd4c0f82c209d42fe80951bb2167c359883122e20e940a1919d181e1c34711976310e22b9a6d4c5fd0882057c2108da9062e614ca0383d1049e1ca4c1f804530c2008410f86f130bd618607686f330bf1acc3ab583f82be108418b83d1307606d4019941710861f4c8318d190b3e077493283f70be138be0da90291b6e38bcc1f94630b7a20e4a7191872456615c09f985da7365584c1a90a8b0af2114a099835220560fe0da8db71c5e00cc861983f01321f548a29855aac260d48a5583f836a38bc8618db7027e4514832852125f605cc24795612aca452c3f191358b226072717cdb720524d0c89a81b530aa0a0c7188e2f307e4732c2acdcd1b9660fc8a25135836a44d4a4882831e0d44d60da8c1522694d0e6db902930aa00cc0da842102be044c0ec8173306600e42fe93430b32168c93f985730b755e441c58598e1a2b72c2bc44528c613648ab80e70e1a) (q (ReplayFast.packedGroup 6 0x10ec2e48d02a8f351e442658b184826276124911aac5358a4c835883891a63ba650c785194152fe24d94beaf4f1254c6156c584f262c2661c1c72f4d21d643a8cc2962312b4588480186b62002aa9c0c32aa5360e0a28d82ace30124c4e43e78092620a1b3c3e706cd51a62479670912b063c44a410780b2041a269c10328d103fe07f84d2a6a705b4b62453b8a764d4aa8fc0932a3d0c66bd18318aaab1214aaa591d8e56122ac8dc7e30fae5b2ac8cc7c30fa10d2e152834ab22f030caa98b56ada71c34b695915a5ae574aa94c02d2a51644e27193fab223148402384e725f64a940e6942cb21f00cca7b590d8b121464ba8590b897202ecae3946ab213138c9a858c5891a6312c83d2b722e159ce0169672b20b1b442f141f584f607d2c81d4f30af24a52c80c5ed149d63fe0219732b1fb211c42787d70fa61facb658550b1f709d498255fb8c6657ea90dc2ad243563e635985a4b1ef499cba0935eb1eb50dcc79c7e1278d02ce25680b2b1e31aac1cc58ef88c213229c7d38f0fcd49a629f96648d0f1a1c93457cdaf9a5672c76c6632a7553563869174829f053ca6a58eb8966048aa6ac48f0a42167c97d94d51c4552f60fe94bca8d315c4a345445801a5112a07c281281d30966128c2b09fa309ac74c3d107b6639e394837ab1cb044c0af81d88c53131431458e3ad56508ea1198e18bda18cc2528678b1bf05f4a2e58dda5461bdc36884ecb1b71a2c1fe87729f470d0c1264f779f463ddac6cc017001e0202314c1130c51635613c828122894bdec5482c08c53130c042822b05ce6354c6c86290d2e0b1c97b92a9030e13e458458d989866354c6c98dd065213e497b98db0109637638580852fb200ec03f805927d61b5498a58db8456635417382beb1b3130c04298d90d365c4c58458d9b1aa130c042935985ce4d62c6ac3ef07f6077a650c77d0f063282457d8d5115d635e143828122493dc6c6a917d0b763dc2c6ac5b90b7a3de2b5ed6bd01615f6617397d8b1a700e4294537f89ce4dfabfad7f50fc96346290981cadab14840aa8548a70714ac9c1545ba95e516cb6a562bac565d62c67c4d927f952fe3a594beb19b00f4a0084510dee632e2d585e2a67f146c99f58c9a4564922ad4c5912b51631e36b84e309ad631623096b0b1871184b3840f18faa48aca1b80f0b18305a494b58bf85b60654b92805f07ea4d3ab38c4af2ce11bb63768716b17b06542c058ab8b1e29da9b1d363315544d628d913489ef164428d8db301225a3434586830af613dcadd58bb8b22146c3aa98b982da1532be0c3790e665f02c5bc02b013d562e24d958ab16b08cc2d885f6b16705d4ab2562b82da030cb158e22a8bb12ac278945d2c7d20063da861d0e2503ee07d811b09a617dc03980790466009a185c7b70e2909361858801049917d630a871110621af419385f4acaf1874933486d8e02169c4364b5781865a4c0498df716ae49dc01d93eb2cae0384087833f2ee6078c10e80270dee4ceab2bc0c324ee53049ea84ed099a595a6fbc6b91bed2d5e36a86c109d90e262ee8cba87070e241c18b5716a20e045a94b5787260e1c5ab58b185064562453c045114d03e607b80f9017162be3be8aa6b15b0bdc56c54558c7a16d2417c51b28aa4c2441758ab88761254add58a9a4da0fec05c43678e420d9ab97c04d2e5d601e01c9806b14f0c041828181029204cac03c2ff060a044cc0358a58d821b5417f830509da03b2928c03924a118e63aa8638a47f001491f58a386060bfc022821c9a13091c1218d08acf30c0c17f80410536085a0b1c1632cf161c60a79870b14318ec24d95bab13f13c446b588980c26222c4ec30305fe177410e589b9baa09e46da4d5981223562c4cc6e30f8a0c2ac4bcdf9055a356a712c07700e2009a6c1c301027e38947118d82b12b620413e8ddab127012414c9882b12300dc36986c106060bfc14b821f042e09842f0588f8806232ababc03f2ead61d6191833105fe0c14c3a588d84ee376a4abc40312ad2bb608589e883532bb40d881a916c12bb658381ad15d92a1618082ff07172a14545838b154d55feabf938ab11716fc5575889811e10ec0218990b10f0a1c6f957f986020c14bfc579f808e139cbcf5577865a0cc41808305026655dc09858859c4635eaabcd5790fa9620e18182ff0bba087aa9cc25b2a716206197832d06460cc4aa0587f82ee61f628c96769ab3015c6ac587b96ca0e2c5ab587982b661c2c3bc3230662046ac3ac11b01c961ce14e9720b0e31484098586f850e56e4c36d22729e561aeb788b3ca89316dca248546a707030c1b89382b0d31cdc4ee586789b25e82c32c2892875564e3669592b0c751a42a745af8b5e17d2c30c16d0a9d53be2db94eeaceb36fc92d80012cea21eac2fd52d1b260cfac2ec2732d2a179410d5857827e4242c28c0450516097418b9850b0ab1d948e6d1cd1099523e24b843b02da1d544c484e72832523cc29c47b0a9d614607680212d1149ae9359688b09f0d6408d4d15807e3452c1fd3c52ba560ae012976b0915603e784825d1a8560263ec97f5915a5e02ac4c527032a5622ad6c49524f60124b2685b70b9a193c9ec95aca1d3126c8745753aa02027a6d8cdb1017d5d4625284f12e6a1d9442588690ac15c960ca93a2ad3b00b4ad9569181864e0aac6c04f094a) (ReplayFast.packedGroup 6 0x250c005801d137f0bbc10d494381c25c3c591847701b2121c2a783532f1a237495e86bf2dde0bc406c80e1168a5c5c0eb89430c0a27244d984fb262a26fa5a2c9290c0a2442591c353257a1af435c80d92e1e5bbcbc685fd0a560bfc5a2970908520fcc59182f10bee2d6c5be8c87170e33a46758ced071a2e363be917496fb2ed456e4b5b96ba45d45ad86012d592d6e571860517ea1df45fb4b2385e2036406683f102660d4c95e86bd01ba5c3cb77978d0bfa17dc20b85fd05de0284a058b23168e1aac8b885bb217a3dbc09f9060968f2d242ff8b46968b0d4c95e86bd0d72036406680dd2e1e5bbcbc6852b05fe0ccc5be873b0ec20bbc0508b5b27d6017c3558b45171a502a5a2d11316ba2d125c6c2ef02122c8c6444b5b81ba03641a9978d2dde033417f80e10a565c3c95e86b90d7a2df439d876105de028419986bb16b62e345fd8b23982617fc3028b22982731445a4839118252fee174810917f6072caf280b719133224355917099172ec43028c40991316ec7b78ed911923fe25fdc4330f721aa42a591710b7644c25c6cb5d22261a545c686a908652e3608481d7300a10b48ba8773171a2fe4302860119e92e368ba85fd171a1c34940877f17f52e360f69130966b2e343008b3496bb32241c783a5165218145ae4c8999120e3459b8605171d32266458601178d2d6e1778b5b03ae10b4a058cab168b2d141d2838d191132aea05917522261a543b98bbf176a2b6a5dfccf119de1dfc66c4bb58c0629325adc2ef08661ee4354854b0236065c5c58b5b2226299a5c5ce7502652d6e82b8b4597162d6c1c78b448ec308cc3b04b7d85e2009400c8b7d05d208ea5bec5fd0d3e17ca295c35307da14acca592bc8ec308e4b05452b87da0d4c17f80d90a560dd4361876127d64a4a591cb33176a0e945fa440f96462ac43018b6f18ca33046558c2b197e0fac33a86e1081d2c8e5288a4f177e2cac5ee8bdf175a0fac33a86db081f0e94207476196fa0d4c1f6837520c62c8c21782ff0d860964219876104761a7617786af0d3a5a549f94b7d86a60fb459182e9085d2c9669f8e27028a36aa591c1cb03a214ae1f6852b283a49c2295c47b090214aa590cb2116462de42af8b849647156c2ac8b7c96432c8c5908557164958d602f9634856b017c15a80b6b29f033406e80e12c1622f446988d9329b13ec46b594b8d760dd2c9dd93b04fa0a248dc593b9f2a09fc7de476183c61d82ba4cdfd2f19582e06e97488e7708b4c9d47218e4209ec39d8367ac160d9a961c58925856526281963eb1a7044cc69468d8d160b02344c4850b0a1a2434683fd0b2e1dcabf4c4850d9a1cacbf459478c86122aa2dc5970d69126624c945ab28b13ac59c452b88e614aaca1c1732e5d608e0bc9822b2831a9c8b857bb89ce5eeac9fd8350f911ffe28d87fe8f8300bc3e092dc93a300dc0524207840e2742c9ec4c7141d64ee1148026b27316b401359378e561dc2c9ac16d1b394cae24d851b0e96562c2a684d92655551618b96828a1f13c42c4850ea4b700ccaa2925aa4a7024425c92528edb1db41fd8580b13b02e402e84f8ae63206c1ff819d03464eac07e8138aa27544c893989d1db9544ea8991b104823c62a89c243048e3bea68ac5bf0b76475a0dccd150372544c94287390d66462aa32d41328ca4962a89c03f2aa24a148c3412589460492a2dd2992cc9345668a928522d5000e2c5851902ee128cb98945b10ca000ca8950bda1ce16ec85e57c18876119a953c6bb254d4d762d681e88ae315c4a9e4deb8da21b2c2964c9d806a37aa64cc6bb0d9617a24e6c02503d21b4436585b31399325636886bd09d92b9664e8c9509f6326256fc4b326ba488a0dcc03f250a3454aa881b90d661d72566c915004e041427c424b80c6046a0dccab504962b9c47384932d82345404784bd03725f0454b424b84962ad2316c1ef2235092e4448d152dde2a24165862d0c46092c3738ade8c5b222468a803f09264894aa8862d05da294a316c62d159a2b7c3008ae50d661a7c2fa4acd88721accc7b462dadde2a2488d81ef15be10e4375844d0bd62b0c0758a0101fe13fc566424b8bfa18b4311861b14a62b7c572834303de089c12559338d661ac441841b9807e48941778aa70d66124c0518d15266a2ad42638ad70f1e45d486a837f03722a2406c8a008a5749c41ba80c30a56547ac98c333064a09a2c97c2a1244955c60179570ad674cd486a47418e82196c3a796b2a65704f444d52eb895e16640c68db3269e4bac9959314a94b18ec25a94a4aa1b125c023843b095e118465d93cf0dee55a4271950cb25b125428d941909ce10ec25795a92a3a570c37887250cbe1d62c95c0472a9a114a449c13f112564a6b2891489127224c3ea9654b24f05dc09f92d92ca96496ba299238fca2124b9a592180565482c8fc82106cd641e1f88430b0ff162cc3f56d7adae62caaacc4cf099a04e2a4fc48d293d4cae366852331b61602975c57d0afe1494c6d4cd78e3a1cec63ad60b265527461a8970c93870bfc1a8833e936f0fc40e781a29273335c67b855719bd0e861d0838f18e51b7e36f92eb2ab124c649889d1136e157c49949319262270c2ac8938974b2e9461c8ba10abe31125d2cc75173e155c5d24c758ab2156c61e438187020e6c1c98c74b1df0c9c19c811ab187))))) (q (q (q (ReplayFast.packedGroup 6 0x526c207830b1435103e06c838d01c22842185c50706160e3406c8a148617131c14642e18f720b841a980e1071a036418e830b051a10b408d80730832025c214960b03c61abc20744299236141c49142e1851a03741a9842d023601ec03982e101c20e3406c87b90d390b8617f87052de2188c214861b03c60b844d3469d86a60c7418582ff16ee24a45c0960b09f6078c5bd870b08510c2e48e88d9124213f427d892b06162492170c2e104750e3634e813d0a560334b8f8e230272072c239838c8d3b0bbc09e89bf012e1ac439a81d7085a04f414680e10d3a1be43d1843388663eca34ec2f1012e1ac439a81d701ba105c177813d051a0384261935f0d3a40a46a297091f66269cb87854a886710cc8b74a27828a050c82a49bf81ba02824d3c1e30435250e69f8e270d53050c6c343a588e212042a4438d827a14ac1a982ff019a4a5c3548b25074a5c22146c52b01b20a342008a0f309a0e3454648b194460e3451346bd94ca0e3454844558f6a4b32219c143213d103e6f89708851b103c06c809701c210cc14681d70d622da48e5428d86a6103c29592bd01b20a3404b82ef0d621aac3598fa1116258b4b8f8735141110ce1a9840f05de4af4178809727e6078cc6c8433157e5c22219c7050e1218bc716440f8866025c20786b12395103e35c86f50866037417780d901420334295835305fe0e3c3549709074a1ac420743a5ae3e04e40e583a501f5103e37a86f9012e14ac06c80e101ba115417780a1071e1a7406e80d90142103a219c6f901c21bbc37a86bd05e20bbc04b852b01b20c7471192851b02152c0eb87b908660ccc4a187350d3217ec317498588ea60b24b1c2550235250e1c79113167d095612a9506927340a48bd492d95b22b1c2af8a308f6f103c8bd47a98e2a5c2c3db854a8e6b1cd4a0b8f4e8e6b1cd4845814520b11cd60a1813f21cd1a7684a91c502863eaa303d1c30e7247622f2c28922f9103e8148f88812f17f4b788096874b11ec6ca438f96e22d641c78b3e81f70fc44df40978d56038407d86f901b21794207869d0f46025c39a8943051a0d4c29582e905de0bc417f86070eba1c343d491750d520e94b8486030e162c5a3d1c54b246a1b2c28f95cd0a91181e458971f051a0bbc2fe833b06664abc009801927d6181c23384c30d3e12f42e6870d0eba45d43d1848b0f520e943018b1709a24c521d2c92d0a0e30cc1d28cca925b337c1c88c848f532cb42838b7f0c062cba3d1c6450d9a1cacbf49653164e180c3d18b2d0a0e2dfa3d1d3ad174a0e9449c47358df2036417785fd0a56038438485a92b9a1cd420b81132e125f043b084870a921c348ba92ed0f52258c4c2838d12591cd62d48433066617da34ec94301f60814178869d01b2179407087af0a961e8c2168419081e250c1468353019a0ba4178852b0236065c0398b8b255e4f340cd97090e165f8c5908e4e881f036429582e905de025c17880e115261d8c4d387350ef61ebc2074b699312152c3d792350cc65baa55fc4172ca1269e4a180e10bfa179407d85a9157e48cc1a986f9019a036410a82ef012e14ac4d34a938bca250c07d86f901b20d4c06682150a560bbc04b82f10bfa038454985a9157e48cc4d3c11b085a269c6fe843b30ba1a542f049a78bfa11dc24384510a921c3496a91750f52269a55fc2390bed2a4e55b87a30e6b2a4c55f873516bb2cac3018b6c957f31fc3018bc295272eb43018c288e6b0e34a6a45e5928603ec37c80d906a60854295809705e20384549873500e6179239ac7b903ae10cc19985fd25961cd498a86d10d564f3c2f047358f720bbc39a8b5d157e180c5e94b5d89fa31f43869175071a309239acb691659135e26b87350dad2a4e0eb83531286046c263923281f714ac4a182ef012e0bc407d80e105fe4df406e80d904360a340f18b4715c22a4c0eb87b90866131c919965095272b44549878316ba141c5b94b5d85de2d748ba838d14cd2d7621684290f5e152c5924b478e0e0fccb844b378f061e246794b2380e601849cf85f894330fbc38482372e11025e2958a9505de025c53549bf9716066a354c3f1082e5c7c9e6409786a603ec56e80cd0d52025c0398ab28d5323844719748812f036404b8a1a8c0f152c9ff87af246a198c39286cb2b9517960eb811a812f0d4c4a180fb01b22b74066828d02120e347c08ee9012e238447197490096019c3e887c30c0e17b434f917281f70bc42db89430bfa03ec02485e5316a26fa2f2c0d905de2cdc07085b7128603ecb3080492c9a14ac1cf84731bce04e450c40fb85de250c0228b7d098e250c2db821b03c62df459b8b230a561aa44588433066e0fcc1f780d90b6e4df405b8de72ffa086c070835305fe0a3409980fb14325f6c5a340fb804a17f42f280fb0d2a2d745da8f830b7245c47a881411ec92ed62bf83991e0e2ed45d2828922d12ed68b6814521d92d762bf8b2116ba0e648bc4b5d9f5216e47de4b4794322d169ec848f0a9128669e68a188d532cdc4a1852b01c20bfc214870901b21aa43d7828d0a962c945a38b5d1a7656ac7104b3796fa130c4a184170b6e03841cf82ef16892ca63be8bf2964f2ed45948b37071e2c9a5dac57f275a2e941d2838d178d2df6559860514892d6e595860516dd2d162fe80dd0226086c23381e32e121c2465c4b238b6e) (q (ReplayFast.packedGroup 6 0x335a348ce931f2e091c7b6438f81c20d4c199838f0d22044c21b46af8d5e1c3c08f8a150f122872387ca970f122a42357ca310f1228da350ca1b152a047c51a4559940e285c0f68a08871f01dc1e083bd06a60ccc1df80970d460e3c3538436891311dc244867088530ccc19d84288a5743dc7d8813f21390e3e6ce833308565e3c0e5842504a612443388489090a18fcadf8581071e40dc8f991af249647da215c471090619c2214c0910e4e49b21d2c49708ad094e02f80b8845b5e3c30d96b90b0107f60708077077a0efc1178d9d03fa095c03d8455230a2accb1b8aae83fb1a8c03b82f11065025e0eb87b9086d01de04b835300ee0ccc21781d703fa0384114822d01ba033412983a5004e106e45e88e10a0e23421d2c01f329d094eb7782532de107f61a9809700ee07f419987af08610e3e2a993250aad0b8628388e283fb0d4c04b8077066610c43da82e103fa14ac54a8353012e01dc199842f03ae14ac2838a9083fb0b841a9809700ee0ccc21781d703fa10c43bd81cb071e1b841c8836b11521fcc1d2436987ca0da21d2c1a7028e047c2ac8a30871f0d4c04b8077066610bc0eb8ad70eb60b860708ac306a6025c03b8333085e07440eb80e10a9607f41a9809700ee0ccc21781d1039614ac07082e11752320c08f83912e3e4222170c1fd06a6025c03b833308621dec21781cb0a56038436d82e1071e180c1d2839122b209240898f04874b03844c189810ec232021c7c77b0db61c3c44c8863151e0dae1c8971885c32e5c5e283e5023e0e4438e8c752e3107f60fe809700ee0d4c199842f03a2075c070842b142907f61a9809700ee0ccc3da843080ef0dac2fe96f106d6036406683a5012e0d4c03b841b08ee11c40fe9749124107f617083a5019a03641b5809700ee17f41f8842903fa1abc59188b083fb0d4c29583a5019a03641b586a1012e01dc20d84292abe130c595838f169e2cfc166915880ef17f41a9826b253e01dc038807b03fa1da648b8919004d106e1b580d9074a106c49046af8d5e2cd45c446af8d5e2cc42ff8b328d5f180c3028b8688370364350836b0bfa0e9417083f1066e10a45a3852b08364b2c3b486af00e612f49a780608d5f0d4cbc6820501c21aba3b4c929124e244220dc3530df25e3410a80970f6e0dac2fe80d9074a03842288925259e21cc34884350226106a350c0970d410dae1a9836b0dea1da43d58714816f015c05b4769812e0dac350c7690d4203641d280e1142a141c508476983ae1ec421a46a1874a036450d442b925628421b5c52b168e0b841d2842b145e0dac04b841b0d42044c15486a708691a8608986a10869106e06c80e1074a0b841a9811b083624b2350c20101b203842a583f10f8e1da42bf91f30d420a923b4c33701c24c94b8a87690d5d1f1e2a9932516411da60398a0e86d7025c3db417b8e3a0be437e8225069a1c3c44b882126461f1c3b4817b06d528be06c8097145e1edc070854b22b928be29583a50856036404b8b47145e0384546827d0f6e152c7c24a8d874a03645044a2f81c228bc5468b4b16822d3459d8b490e3a1df4c8f88a124412a3655f8a9315192afe8ac93c922e12a4e350916e951b45d451cca1d143e1df450d4a2f86a61bbc3da8714945b188cb78494397761814626442b874a025c070842b086a075c0e8892d9422526cb27492b8a0e286a48ec7890efe2e42215c3a501b210acaee8097019a037494b80a108e20364150891d141d10ae1a982ff05c20cdc215811a924b2d745b74921942e286c3028a06923b01040478073004e0804050491b8bfa17dc65c48b196b62daa1d2c097074a1ede0eb97c48d3b11bcc2943a5827a0b841f8852b074a5c7c34e87b7116205040a18f5891633d1c0a290528f6f3e04835813f218d1af60f286d68d5f0c7406680dd05fe582cbfe84810906236426b469d827a0e941a996670235156e84f870d21490e962958097168e10a4170833707e2106c1d2949b027a5c7c070855b0afe1abc34e86bd0f6e50cc96947b795861d6e2838ae68d7b1af41c88a8f0a0e2a5235ed17521121e2408f8a948d5f526c5488ad515b212bc2c0852525a62b5c1c88b8c8c3711bc23985808ab704f4b8f855b266a186a2adc55719aa1afc366875b0ab62a445188ad7023e0e44844455b8d3a156c574850715891a7651685598a0e28d22abc92d0ab228e42ab8a2e8c374eb48b643a5827a03841a982ff0a961bd4b8683a503ca2d121d2c13d01c24ffc989854b269e1bd4942949b0226186c1d28891054a1d6445886cd0d7a33542ac993b161515662ac855b159d0e9609e80e1074a121c030960a8c3745d48b6858901c2152c34e86cd0c351a7637a80e10eb2224428e861b99aa24b2170c353012e10bcb84852b03960744b8f81d70e0a1c2c2188b4701c20b8434e861b250a152c3a58d3b054a58a4585469d9afa5f8c0a1869d1bca1c2c942854b0e96352469b82a504fe2e9234ecd41250a393a170d7e30e160b82214cb47012e14ac070835307de5f5c217970903ae072c0e8870b2fc65c7c21482e10c374cd44a144298f5e152a20cc1cb07e2067a146c19708cd025e04b84c305190b865908de881f7072c07d40978d620d4c17080e12f1a4d7c06c9297012e1eda207c42912510e363c18b9286172e045c1877d17090b861c680d905c2) (ReplayFast.packedGroup 6 0x15641f2851b2b86153c96d96a90bd2541c368931508dd0f9626284c708a210e464c86b111321b7495c8f8f059a1abc3be8c6887c71194230843886d31df452a434d8d4a17a2159c4c7148902de05b841514a102de07080710df201dc05b85a90c1e037418b971d0bce131c22840b7898e0d3407987b901c210540388077075a0f041be8369062e0f945608a7d15c62b9c54a86e1044a1c741f192b5104e20a440288a905661cfc33986750c8e02dc574898907e632643b94369869a0da407987b903ae105403b83bd077e0eb41a982ff01ba033421480a108321044b84870f0d423d1a20cc3e5086e0fc43508f4887cb0b3453e436b8f425d5c21c436986a61ee40eb8337086e1c1c3628709069a038420a80710df2131c1b48a7d15c62ba433a8dfa86d31a5434c85e10bc601249e7434d86a61ee40eb822285f301dc1df993c81e701dc1de83bf01e62822111c3ef05d210da079c077077a0f04536841500ee0ef45358077077a0eb452d85b100ee0ef451d871d05f21bf43708077077a0df41a6841907ca0da4412882911520dac3be87bf168e15bc111832101e6131c61347bf80ee0ef42638c2c88331b8403b83bd06fa106445087bf14dd228641488a906d620863be8a6e88331ee403b83bd0832288a3dfc71d0efa488445093231222131c5cd45b181c2105403b83bd075a2ebc61a8c11069a1c743df8c370efa16c23dfc0e100ee0eb41de8c1105f2105461a86fd0f720df45a3856f0832088c6178b9d07ca0da407987be8b63075c0708077075a0ef4608871d082a30d436d87b9077e0df41a9836b114220841b4811b173a03342d885592d0e03ea20cc3f30ae61dd49c1841892235704b7a811d0aa61062470c5e72e3a114220ac071145a1052468cf8522ba09e488b48b18aa622645d247a98f523e1244cc3f30ee9225e140915c90e71cb49264863896e094a419cfc10502483a038c0e100e111be239846f07e20fcc2c247f38822258a214d71f2d2203ec9ed847b090210a23dbcfb51f4e16fc7b947a5a57209ec7b5464d806e028226bd81521f502de1439116812f0fc41f780b680e3135c557807707820ef426b8a5f00e2193455a407180e2025c8c346ef96862d2c5a6877f23f11056377870500ee0d4c17f96f10e2a109420a811b2e121c8612b950689af1c6426b470f81f6067c25b838e8d1f0a048c344d789ae01dc1de868e89af1c3c26b8071012e01dc1de83bf0782131c3d2807b00f21c8405087b71f723e4c7da84210c9a3d7c18b858f1ee607b45f847b780e2025c03b83170f53445c14391868f4b01c404b8077077a0efc1a9811b01ba0c5c21080a1224e46cc1438f928e431c3c038915d00ee0efc04b84c700f6108420880cd062e0eb40cb80fb17160f043908ad10a0e2af23b0c7890efe314a387c071012e01dc1de83bf01ba0c5c050862f0d1d1abe52982cd14fd18bec6a862e8d1f131c24444d780e2025c03b83bd077e108c06e83170f72135c24480a10dba18be7da827b1ee5135e1de83bf01420c5c95c848994ca29ac2838a6084cb121c240802680e308b43dc8353045a075c07084d700ee0efc18d87a9062e1c3c290851b0832147c950851d19aa01c41de84890782025c1d6837d08ca18bc1328c252572503c55a8ab71f1e1df4559462f88ca17f431786b1143210dc1ee817b2572503c347872082f7295c5368a5b14d6288c5378a3b0db61df40bd468f8d1e2a0453f877d0d5d15661f8855903351d6eb13917c8e432b9c5288add0d4219340f690648e1f01dc1e080e1077e123c2a746af950229fc53c8a7114fa1b6c390864d1ef11a3e95c82cd148901c606680708b630fc44db8559832e10da038c22d00ee0efc1e080710b22123c66a84d130c501c603b83bd09ae12241e0822d01c20d4c03883372c86075c2ce848f086e5d640cb8559098e1c1438482f1197115666d78e3f1a8a363cc878d6880e308b40708077077e0f0403883f30f4a164424793ab0a9d01c603b831b00e1122601b8c0280e301dc1e083bf045a075c070813709ae590c34e89850b0e025c1de83ad06a6042417f8489087e01c406e8e232b4a15641f883ef082a1044357851b0b624aa4039868f14be1b747b88aae8dbb503c95c468f9f121c3c36e911a8b6310fc01385b10d1e1ad236ed3f10db91c3e87791df2ac240ba36ed0ad240e649c88246af891e122a2acc43f05fe5c249f581e7004d04de23b855880e31b2c21f86d100760c6409b80710ab3121c2a744d7845a075ca744489a7b2135a22ad7e308a908b603b83bf078203842a5413788e211dc038c03b00e2530a04bc077077a0efc04b80e11b39025e03b83c1077a025c09b978f0d5e122421584910ce2132431e8073062e07a4b05413785fe0d4c03b83c1075a0efc1de8097168e1abc09b97950f72526cbab83172d221a4c24886ab0d46131c13586710b5e32e488d92d10ab104debca81d70396104c9148425026e08b422a46af812e2d1c03b83c1077a5e541df83ad29d2075c0e58413084a04dc116970908ab1c1438585571b1a39a435786a0871f0cec6ca40978d56025a0fed85721d5025e0fe807707820ef4215978f077e0eb41be83530d4611541c780e11b3a03740668317012e03ec214c05f0851025e19980970c8e544c5038a53148e29445258a4114421b743c483e5023e))) (q (ReplayFast.packedGroup 6 0x1d403d87170c1e22f453e850d13d90826104832f0c32103c19682c70852183ec4b8dd488530c8c197826b081e183c36084290d6a19945ff8c6518c6082c326466586fa07ac17f87b50f4e1e743d98c5718b231a46338c5f06826262214c6a726361992104c40f0c1e0cbc30c823d065a0b1c36082090d4e4c6c21486991baa625c332cc6317fe3194333864d8bfe3182214c32304121a9c30c86c12636103c197826b0c1e09c401d823d098e01d46ea8323065a10c43678773065e0b1cc4b84290c9a17b47428e35080a4d02326c96f12e22642104c40f06460cbc30c827104d600ec19682c70da61b0436a8331060a1934263846100ea178438b93151bc25c041048665312e25d44b6850112d519963328e108c9b18642078323065e09ac19682c70c9a3754105840f312e295a326c40f047a1864191832f04e21a6465d864d0ccb387470296751c2d193665d86a10cca59d432646a199760cbc196832306624d1472285b9155d1a76b3a8d5e8d333844214ce730852359a116c22d1c691a5624996ba8c37101439c8c5c8c33103c30786210c561ab4351861904c20cbc19682c706620c140308dd5312e230c460820914ad1866197832304d232ec19686cf0ee608f416383310c3618649a28dcf3116391230cc6190c9a19942df84291aad19962148d5e8c9b10a46b6461b9c3a36e47028e170b7e186656d8a790cea2b82307c6190d9117a601d97a28b870144c6445b182ea2e9a2d4c2ff060a49422b7d7c70fa915663198df88853014420cc4a7055a5af21b3c3670e790d1e1a386de881f1a4c2078df2882b1c34528440f8d3e106434b84150d36103c2498323065e09c436986c108521564b5d85e31b7234242dd8a4c8ab3459c36786c1065a0c8c18082ff08621d64701873905662a12214c3230d821c4c249832f04e21b3c19682ff0ab25aec2188759085209245288a3f1486294c1cb878b22e9156636986c1065e0eb42f185f7082110a668f822d1a19106620a86970da61b0419184290d3e1a4c34d84191c2e384438991670bc238142dc98588a57332456d8a6715ba0bb43018410893333246f6442985961b4c34b832f082a17dc36083230d261a6cb3387130832178424c826b085205bc29584111bd914ae6f682431b8510a61658323065e09ac36087130d9e0cb4218875908521044121852b045a36f224cc6c105961b3c1968323312210c43ac8ddb045a37fa214c2cb06460cb42188e79045a38aa20cd68b0da61b0465d84610bc6082c24c8084882b1a7c6ea84190d361a4c6f98429082a08f4c4083011bfe367c2058de305ba20243eb95f13109105634b86930832105401d979308c24f3c2738de2882b36d434b8693083237cc36086d30bc632ec34f8ded04861052295ce7904863742214c2ff060a00e408980e502c2378a20cc69b0d261a7c34b84191be60c8c19782710852341419186c10e2637b41248dff1a664ebc9d487dd081622046cf86570f161e346f1859f17dd12262db832f065a0c8c19886490b7616e467f84231a1d10a62148dec88df164422ac51b317110a62db85bb0b7236d46ee842380925e8a20cc69f1ba9105666482a3176510465288a4f0bfe2932207c6971bd90f76b33988308c249a21d6d8b1065e0cb419183310c92090c67f436b8da61b04b3c866724fa179a17cc0412f450ace544837f152d08b62028a848447326c3c58cd8815302a41a980770235037656a8ad70efa2b6205bc13f214901de03b83bd077e26fc03b8421044602dc20a83bd01c20c5c06e4223816e08b2054c113015105ee02d8080815301dc18b80a8826f456c1408f8281e725644af850712c102a607080b700ee01c4b0b80a9084610541de80dd91a21222054c077077a0efc326407180ee0c5c0384097832e025c21b407180e21be407080dd015203cc2f3846111c103ce03b83ad077a01c41a9822301520efc1b580cd01ba038407980b7082a0f0417f86c50da210fc36585a90b5a10a42ac813707e610440bd80732ca615fc15989250f8e4632159c54b11a20aca0bdc077077e0f0405b854b082a009c207879719aa24c4295413785fe5c249f5823a81f71964c6540a985fe0d4c03b83ad077e01c406680dd07820ef420a80b701e6038430f822301f610dc1f883dd265e04dc30d80a90bfa0f041de83ad05f205ea09bc2ff06a601dc1d683bf00e2033406e83c1077a02dc070861f01f610dc19b842907e24cbc2a5813701424c9417c8ba50a550be61df83c10a962342159c54b116214aa09bc0e10a9602843e388d10ddd03ee208819712c603ec5c5811f8e0e1152079c07106a603ca05bc07106a6075c3dc80b701e708341788621086e0ccc13540b780ee0efc1d6835305fe03740668419098e10a41a9807707820efc07087b901ba04dcbab8317075a01c433282b3016e0be407986f908a211bc08f86a30bcd047e0eb843707e2199436885a90b8623442a7851b19aa587c88d856f1456047c63d84fd18f915be7a3827920d111be0eb841906a601dc17f87f288330d4c03b81d701c21ee406e831700e204dc33286f9066e1b1421b84c708a20d3209bc13701e601dc1de83bf01ba0c5c05087a887cb149cb48413786a6075c3dc80b7056603cc07080710df201dc1de83bf075a0f0417f80dd062e5694711811b026e1a744c281d70446) (q (ReplayFast.packedGroup 6 0x1e4c13786c10d661c4c20786c9015a18cc32387650efa1e0c14b8489075a32e42638c8a875b0c0417f911b1a8639740168c07131e5c942cc859125a10a5e19186c10e261b3ca058c4b187e39742c88756844702b403a840f0da61b3c360832d06460a5c35886ab0d661b243b98713044654e4b4585e319760eb42fd8499188e313462486750f0a30041748c1c844701d43558df300ea0a5c35886c10d5602b4369852b0bc632ec24c82230e6e195c43d88451bda5aac34e422380ea1ac429582970d561b0436985e31976126405686b3081e17ec17682ef06461c4c19686cf0ee60cbc11184c7123637b2111ccdb05f2088a2fdce792cea3922295c07505da0a5c35886c10d661aac367803b0516515c3ac84611bfe376c39c8ab486d70c8c36087131782316c6378c7118da1e143018e78869b22cc96e4297852e62046828075069a0dac11685b7015a02c41a6836b009201d435883230d821acc38986ab1cda3a0421d832f0662018443e899088471e1455b436b80ea1aac14b836b075b45f41cc8d4686d701d4358829706d638f40da8d4286d702b4319836b251e37721b5c0750d560a5c687839919f50d3603a86b10d560a5c056834d06d6108c8be83ad1b9635b4a488d46884701d43588323081e1b2436086b30e261aac36985e3015a0a5c1a6852b06d70cbc1968323066239b471e86491a8624d488d434d80ea1ac435586b3065a1b3c2078773008e123421d86c10da6178c197832d0662114c22b84c7097a4c1c03095ff0af6264404988dd034a24c472e8e630b76371a14bc32f0662622403a86b1052301d420786d30d9e1b04197832d06461b2414b8d0f1c7a1aac35988890bc239043b987131c9209bc6e095311972091c1778291098e1d642f4429780ea1b4c360836b03d60d34355832f06460dac0f5826f006a1b0414b8713065a1b3c20787730d9202b403a84230b7a32e4a058dbf098e0bbc14883ad1d021d6412385e8884700d4bd28e6c86d701d4355842306d6222488d44239112372a1d6c6ab1a2d0dae05680750c664a3c4448cfe852f1acc03a422d8092108c1768de0815b103c6fc4075865a103c03a84b3065e1994196840f00ea0cbc14b8323065a08b4353861b086e1a8c36087130d9e103c3b986c91baa0cbc13880ad075a0dac263864d08220c8c36087131b5a39e42058bcc86d7375411686a306460cbc13880ad075a1a9c360871306d617ec3338bac8bf71b4c197832d06460cc448d864903e6350a1b5c22d0d460c8c36086a70e261b4c197836b123617ea30dc22d00ea12cc207832f065a186c34c86a185824d3a34cc4910966132417f830503920734072832f065a199600482c124d9186e03a840f065e0cb414b822d0d460c8c6ea832f04e2119cb3883ad0c361936191832f045a1a8c13884c70d821a9c389832d0d9e103c3b986670cc62ec45dc87611bfd186e11686a308ce375411686a306460cbc1389671075a1b043538713081e1b2420885fb85ea08b2056c0ad2f4517a65e68bf90f021e2c3c68ce48aeb00acc00422d845a37ca2acc0331b7d0e0e0bb87650b1a2eaa116cde300ea0cb4207832f05821b3c36986450122123c56f85211af608b403a832d081e0cbc16084b3269e1b3c36986450122123c56f85750a420cc428d819f268e488c004968d1baa0bfc1828383039603921c1c55906060bfc1c1961530761ad4151861f0c5608721c1c30105fe0a941c18d0d1a7245b49d798030fa915d619685210662146c0b0819e845b01d42598091081e1b4c367832f065a0cc424985e905821914911934f15be0024afa812f0aea4bbc116457580ea12cc196840f065e0b049a79223001257d409786cf0daa14b40c685750ada15dc6cf8d05092601d4af5832d081e0cbc1609223001257d4259934f0646029466186d30bf6375430d82711bda092451e8a43149e29542018675318238d230dc4930d820c8c36a833108be189c276929b162517a6197832d052d0be659b8bbe852f0b04b46422d8a36067a03ac0751ba902b63338f0880eb103c0568075312e0cbc19682c71bf217b453d42098c66194443d888324561f7c9248001013502c6c3692dc815b103c19786d30bf501d603a86ad1bd901d61048075065e0cb420782c7064617a417a86b5052e187c22f84310c3602b468d82ad016102b636086cf0eb202b41168e8485eb1a8c6f642978bd2131c1048075065e0cb420782c70daa0cc435a861f08be189c98a87030c360a5c68b80ad1cf90a5e197832d058e341419886d5262a02b47228b0b05ea493c14b8dce85eb391401784a705ea352c98298fd2bc62352056c04d055a106405682d904820be230dcd731ada357c31993e93146355a17cd4370fc61fa43eb83df11164b7417c8dd11b96102c5888d9b1b861e1c2cf8a7685f3186c3198b110c9a353c9bb82f88c9b1e04bd9461b9d02351c202804122e20a5c7844619855a29d2058cd171a3e1b3c360832d0646343421887590c3502b6026832d0d9e1dcc403922b286e02b405881730956399cb618e568bd3103c196832f058e183c53a4209841237b4207860f065a1a8c19782c714ae0a8c150842982d2599a104c0750bd200ec78486670b6e356c2078df9320637ca03ac40f047a186434c840f06460cbc30c827104d600ec19682c70d820c0c1828209098e) (ReplayFast.packedGroup 6 0x4340544975a64e4ab24b8c497325517dec5a85f7087e009a4b7c4e109d24e424b6d1d91a2a44e24b5c403028a49824acc2791f05250eb46822b2bed24d6156917e925b09d4b4586dd8f4a1b747c5492b957e58a413f8f7e8f4b1b743d247cd807a4f3a3e3c7cd0f8d249e23d84730991156e2ad8ab2924b08ac1f34921a8324a9493d9318923700ccb374919a8321a74a15454f8a3e1c942a746bd8e861d441bb85dd09c61af439f45a18b425bda48bcad715aa1e2c54f491189e232c2470c63310392356b4a8cae918b508ca6848c38a2e6122460c243290d143e386850e916717e49648239244522c62f691cd074d228626f887da7b24c0a42cc70d0b12144a414c7550e9a1ad2413d405278d209602794af094617b4c2a480784ea4742402cce519ce1e2c65147f3a7b2137c9a895c28cdb0ca419281a28cbf197c336848a8fc30f4c60591588f9b1f34610877d183d1f363c2878118a11f1e62a8c230f16314a3dfce3101cd1ea6023849509ce58aa3d0d56929491e5e1a7835704391e4e31080808ec31c7414c842a8e7f0a64453471d8e861d4499d470fb2624f4a384c241005a183a381c72525f91bf6199832504e11bbe28d97068dc30a54b90415d893a057236fc0090dab0b8c93646d38a4e04d2367c6332b09082614082088d93055429092fb2aa6068a357d4890302052423d94308d4b124cc60461985021864868469d818a01140b6831709c203b232bc4af0a46122a30cc65704f242e434985d1219e16dc2ee90c90066111c42088390f86211430c8ec90492183438686a721a918662e890d31b42367c165803b0d3a5b7c7f182c30c311a7686790d30b6e5a542f6845927da14042638ad28caf09f413a865721951a6634c8b910f0e2e0234cc7850f1e2e1232bd0c702da38dc6d08d9f0cae3672332c15b2eb2195e24294f12a6519362c9932a8c9362a40cf462d809a55c230dc4df3185150625c85408c1f0134b0487e1249117ee02397328a8314fc29b85450f9914ee31993108a630a1c96e452b89ca14ea24cc88b27f11226246845f08a5118e2a08530881f0d6c38943fb862e0114a9243e787f65ca21e6c5250af50dae1e692d2865b0f04218412d825a2312180c10523450bfe07380eb062e05c212bc25700b60164bf0425780fe020412b922885eb1624ba842978c6612b442c42918bfa40a2116c22d02f205dc6b097f91aa508b66b18e4d02ea5fe46c54223a45a5cba0f8c13f02ea28120f6cae313fa2b220bfc70d09e2091c5f5408788c6021a056c32f064609c4bc94075845a05fc17a80ad00ea37cc13d8db4815b02b435181ec815b01d40f8826f015a01d413a832f065a0c8c181833105fe0a443108223043d0a4603a8275065e0cb4191830306620bfc10b822380825502056c22300ea09d4197832304e202b2137c07504ea00ec784826103db37b40bfc223065e0cb4137822d0d260b046fc817f2d1a492c6ad417f80ea09d4137822303da626c1f3822d1bba0254c4a85fd065e0c8c17f8271043216dc33194e3027a05fa137c2231baa07b403a81f1850237ca0f6c5fd065e0cb4191833103da07c4aa08075044609d419783232d1609c40568db4845b088c6ea41f183da36d49488d3283db07b41118075311a37520f6c22d3102058c2fe8323045a1a9c19686cf0d261dcc111807504ea0cbc16086c903d609ac18082ff086e0f4c33181ed04de183a0f6c2ff06d607b40f88bbc84df17f411686930d92088c191832f03d609ac36086a70e260cb4160968d1a121042116cdf3044601d413d8dd4844706e469980750d56621c3558df30d661aac36786c1045a1d5c11686ab0d6201d413a8db5015a0bc4111807504ea0c0417f816d07a108b60dc86ab0d6201d413a830105fe36d405682f107a634cc1448dda815b1b4c360830305fe085c10c80490bc101d603a80ad0d5637ca111c6cf0d821aac3598758815b01d43588647044602440568075081e1b4c367826f05c60bb4359922300120a441168e791a86022414b828b28ae1914715848d15be619428b97c710f50a5e191832f06620cb403a8223032e0a4411686491a8600ac0568297093255bc71e42978c8e09bc148822d22361b0436985e31a86088c03a82e30d6639e4191832f06620cb40cb864924460024367840f0ee602b4246845708a64c1c26381f71b5a59a4c178e5c852306e403a422d80ea09bc17182232446012c19186c10d661c4c17682ef081e1b2405686330c8e065c36984a50bda08b42f18cb9098e509c426888b0cee17b414885bb2a5633a43868d1e85233744386969a845b02b42f684a500ea09bc17182232446002435982ed0c66191c0cb8091081e1b4c3679457045a191424685b715be145c6ff852b074e211c42683df11161f0c32b86770efa4fb2137c0750446065c137927d052109be11184b3081e02b4319864700ea065c04886d30d9e1b0413785b70bc6178421d848d00923c2411e86450916145c29582970912603a295c63319f6122604497c72f350a5eada83a684df0c8c36080750d661c4c11184b3081e1b240cb832f05fe1e4c1378489052e39e4a988dd0891331245db8c09189e0eb6300862c852f01d41118197065e0c8c25982ff0f2609bc19686cf081e1acc3b98297189a30345dd89430c590a5e03a8223032e0cbc19184b305fe)))) (q (q (ReplayFast.packedGroup 6 0x19c08487be85270a54149821f032e06d479745578056243a14ac55722ce0a5413a843f08761ac434f85f311be1b548f585ed23e11b5634f86ab0d62028cc788fc71f9659d47e64557a2ea028c00f82cb086a155cc478f688aaf007c165843522ea10ec2ab988f21e9155e00f82cb086a45d413a80332c361f743ea87d9131648ac42288ad25124c1422388cb0806155c4679175003e0b2c21a88cb080609d4051843f0032488c15582d72de6443c90e88df0c02442423293e71da5155e00f843b1fc64a54887869313da44321e6c0a31f1d0a5600c84790da9028e00f83cd052a232c2388011014a028caa896cc852b0f342ab8295053a1d822abc471002202921e6c1b9079a007c2388011014a028cb6688ca879b0f3423885572d7645d22abc8890aad1d868ba8557a2ce100cb5943cd8372459c1e6821f233a44849278ef6879b0f348ba847131810f36b33801f2d1606e4b669167311e5aca1e0c01f21a9087e21d918083a7092430741658bda237a00fc1d3003e059421d80250022087c1e089991176119ca4d88b90c4625e44a2821d079a26c21e0c43b043e05940e9801f0022008c1e084670aae1d84284850b1396526c07547618876009400889030a0e2434a4d88b90c4623cc10e88ef079a24122abc43b02ca074c10f83c108ce10f4b29855709f613f431389ca8aaf10ec01280111372141c4e0949b1172188c4bd821d128e26ec1e6c1ef2281087e0e98165079a087cbe083c1933a13ec284899b11b223da10fc3cd266a087c1e0802f0d461ac434b9167009e007c00880230aae2a3c07392030212231c9d74557827a058404c98132409087e00f821f1f71120e284850b17dd0f3621d8165003e266423381d30c4e22ea1e0c165003e3c7c10fc161151d074e2cf8599087a13ccc4f91f88273348479787611dc9007e10f8161043e167c99a81d302ca120c2408471087e10ec00f8479309213a41e08e491e2a392c015935327764cec8ba91ef0e4604e4144809f14f61f54be791e48783120410f9849266a074c26c83c10e8a45d409c889a8783136499a81d30066111442187df1082220410f84e9090261241e091750eb204e43558a37013d0f0639b8165087611e43aa934708ce01d434b86b12676459c74195fb1d0d087e99a81d309b210ec008843d004649dc27686f70de61bec1e094c1079a087c2ab81d71369155e0b28033088a210c3ef843d2ca611c421d84790992119c35886970d46459c4da841303961dcc447809b0aae20ca4dad8fb07b5087e8ba8139043d0f3621d91dc878310ec09e815f23ba087e8ba8025002200cc22288430fbe58e404f82750512087c215911c83a7074c7dc843b1f5e0594750802f1aa2353c26c8483090211c421f801f08f2167cc2484e926a64eec3ac8723088a20e442283cd1aed074e0b08fb882cb05942cf8a9103a62a4a0b2c1d308760f0499a8164917726bc45d89b49213004400c96ce917710f4286850111f6594c4d5416582ca074c7dc4165917611c423c84c908ca074c21f843d02ca3f1c54a974113aa1a4c7e685f30bda271c4ec850d0a022424b2989bc93ab3f1c21f843b087a3f2c95185b9138a27542868501120a594c4dd4a959f8e354403a848108e210fc21d801f08f2151c3a08fcb0b7226c437885e09177074c26c8a93151e22ea549c16111774cd47dc43c1a66a3eba0e9c8bb087647741e0815f07822a4c0e985990022006403e807f117210f427988b711c6141446b4a9388e211e42648033078204f4008843d0032044c03e88b9152602e4aca8197030e28dc04f87d92512505426c8b3c952700cc01280110032008cc788a37013e1f64944941505c30b8445e48bb82c20f062408011004622ec8ba8a913092167c08980e507824fda548c43b002210f401181132d412a3e24084712dcd22ee45d813986fa120421d802302862a4c5478a95026a05cc09c91dd00a2129c5489167015e1aac9014a91806609f4a28809a8273008c240814315260df454a8139026211c421d98490b3e1ca42a484d90de64cec3ac8e4b0d562a4254ac483090211c421f843b003e11e484d8d99214a365c01998490b3e152426c84e9282a4eec1cc8843216a5ffc8b34a9382861204238843b003e006423c95e1213636648528d973092167c3a08549216a13640578a91ac22459a547c48108e2008c81f8fdf0b3e554cb5b4a8d896e0244292994684230804108802683d3009c5178dfd03d12a2602c9314950b0ca498b4511aa9e14421bfd87b06fe0e5c5af4a7f88ea633253ec6bf26910f36b6183cd03124c1a53dc5912d864c241e64a798b2a4fda1dbc023026a0edc09d41258b16049253bc54701c61532538c0e92fda0392533c045062e0a640af926a94b71eac2074a418a4a59fa51bd17504fa459a51ad021205240ba517c43f32712266b9a9755109d155e0ee8557084a2262516c28108320ab40009262924b0d744924a1d85d25f5a50dd2b10a12143461a4a19a70e0084b494a178a4e12dcc5e46118c225a52508c4cd09d90fbe1f883ef269d150e2a187ad25d1281e2a28948840f0f2c10342eb86ae0bac21849fd83a24cda217c34f077a10ba400c6eb100127b634d869721ea16e488449bf8a3615324dbd91d2b7d2616a8880be8dcf006c00580e4849b1b9c0f7824c93070d3c1de84309303) (q (ReplayFast.packedGroup 6 0x4fc21ed475316510ee86c813f20f90c86b3a9124848b091419043e7b16246dc1dbc249048e44a2186c34106190eb604882c2868700ac45a98b685c30ca49b3429586560cdc218415782ae61ca126c28103df0ab4051c033297100961a1824c803f559c945930c8023233c2638011003e028c3d38934802300440f788cb004a236a0f7c0a30dd207ba149c3cf25d107be46d80111196028c3c3872911d500963c788e28023028c3d780a300ea0044379829305c223aa011c7af116d004600888d280330d641f34011804a004400c802303de0edc45e80a30e461c1c21f843d00ea1b5c374829483df23ac0f782e185c20edc46d42e1803e028c3c188e310661f320f7c0a3004a004400c80230f621eac17041659aea3e32051c8e7075a05940088019014601f4040806311b2188c2ff87b30f6a10ec31396f10bd61b643dc994d129627144be898d044e18040f7879c8f7305940088019014601f404085ff0c4e5b64469479d872e3e8a2ffc5ff11c5188e0b280110032028c04083ad11be10fc30b869b0be517fe2ff8165014600940118011003222f403e88d90a02235a2ffc1650022006405184c7010112062de85bf2379028e47380a30d5a5f0446741d783ae48da238c0332a6d10ee37580110032020403e86230bd5059647385ff047a10f405186a708e2131c2cb84f302c90c361cb830c82cb028c3d9848111ee238c05187b90f661dec21f843b120a261c4cd84fd13320384951897702ca0e5c1a34481934a14144cd447986520ce41384471814611c423c84c9121e23ec3ce848091f7240c58c890d11fe250447d490d921a250428189ae921b26e428489aa9207240c4a189b90a1a2702481c903121a140447f4481890210f423c84f3128f4c540818580921f11c423c84c90bfe243a4a2c06308cd250e28285031395250627f84fb12051e763ce8935804a004400c8023052a22f2487c07b2f8120562428814824316a40904909834e35fa346c3fd0d1921ce0cb89428b43059c2d04657887a195a116c17304591bbe2c986ee80e301dc03843a18e0e21ca1cdc39b074123ce251980c8857146c21548ef8066111a2a1c3cf0a8522fe25995e09177123c9d847cd8dd2296a3cdc4610f990fce1f9879a81471cdc05144f7896613da078c02b01e120be08a97ea8f7f017c9a5461588ea5552215c48f2b510f362c9882e8753601c1d443ad91ce028e00f80a3076e009400880190046238c3c488bc8147028c38c88ce843f05f482940a39196007c20080a30ec61e0447784c71351028e00f8401043e028c10f801f098e10aa10fc21f075a26a431188f2875b087c45d821f13c60f344ed92cd135222e44bf89d7004a00444a7821d07590f3630a83cc8bcf189cba0421f8bce007c3c683b70f7e5c4c4878909138a22fc10f490f8c4e2672484c5b71296009400892cd079a08744be83ad138d087e971861d043d22fe33388be920b10fc4d092f31281179e2f3801e91e72424be048ef8f7e265c4c9877f13191ca6383872300ea4cea1dac6f50e520ed43ac48bf887e10ec375861d0bc122ee31389a8916f0bbc21a488f8e4648d22b9c57310350f3621f83cc8bcb3e0c2f29168911304dc8be48338c4e233a3dfc7bf13c61e1c4e747bf8f1a1e044e9442b8856277c3c789ce858b0ffc162471da01a24d48ad46858d0a468420590e28d0b101420390d68bff18ac46745e78f16238a215c78b0f1a272a1e6c6850be50f06193928685271c1c391933a843f10fc21d80250022574437585e682cb267c2ff89a4827349747c140a3930e26943c589a8803f10ec8c080a30d621efc09c83cd0526007c8868f2f0146087c0129167078249148ab88a70c425a2209cc6a301471efc05181391f960594355916682cb0a4c05181391d4200bc7e387bf1f9660043498fcc82730a4c3df848108e205948b39199085604e479793b3076e1f2cc0e92028857087c51b88be82730a4ca5d80750f7e087c419842b02721c742ba86931d0d20ce01985b7088e210c3e993811ded05963df81650d5648520b2c7bf0d3e1aacc7888b302ca48623dfc43b230220cc0da87be90671efc10f80a3087600940088faf106616dc2dc85bf1f8e500c7be48338876028c7d782931d4200bc22388430fa610ec0518faf05263a84017801f04423da23dfc0a31f1e459c140821f117d1d86140919c8dab58fc277950a878328dc8b3821f003e0f048ba4293876e0a4a1e0c43512ad0ede26388ce85270a4c2388479099211944848295887a238c2868501116e594c46b4293804a004400c80231179087e10f80a31f720a540b680a3043e0a5421f843d1aa2353c8468471090215342c884f301461644c4f8fc0843f0a54149821f09b2120400880232d22054c1d980ec843f63ec10f429387820edc10f829504ea4c1446784d90daa3b1c149846522ce42c4ba194bb216a0a6483346d584ea087cb0d87d9115a00cc14a801100461b521e0c275043e586c3ec92892e5a09d410f961b0fb24a24a0a821f006609d4b0d87d9115a004401182950f7e0424b2f83c1027e1204238843f087a20cc6908f1f1a3e1d82419c01100460a543df83b7078209d410f961b0fb64c8421e9653255205cca9788d68ec34234c3043b7a0320f0413a821f2c361f549158033052a53dcab2817320f212041db46d5809e) (ReplayFast.packedGroup 6 0x2d765a692710126122a5add74106ed29ee0af8113306d234e23d88d2939761e44e548b1894a22c24ccca7b21f9239693388e4903312dc4cc4671b12619c21c7c32f071d1e7640c879c80470f1401145f78b9617da46bc08f09261a0434d84b90d16235c9a74b558936522a495c6471255238604588e085ff011417f474180ea1d023d2c6470f4925ae13e896a8a8302442a0429781160a5a17cc58705f10e3e19c838e8d1311f43444b03921a06924b3c0d113412546195833b04e1108e65b8423191924fe06a89a0927b2684b02493b988a306c3c08c4280e300ec19c832704a25a0c038943c904329ac4108a6c859f0c441e942cd8e1a32a210fc21f059a24ec167893c859b0b4c1688950843f255449f82cd12cd05de6188b028223044481690ed02ea424a088c21f1fce05dc7e94077822201dcb4192289483148c5204b2386ae2c8a472d2cd24fe0862455c8ab11c92ba69a082f7315a1e3c5744b5381a20036006952696a3142c5304b2996ce2d943be8b6286ff0dfc5a88b55070a2d4a4e4d7770f7262bc55249ad83b6641c0f0436994a60da45284901935a27242858900955f2fe45948bee923b0ffc391438d806635e2185c30b123a0e345c74a8b96fa2aba1c9c2b307252a0e55a8ab30efa2ada402c8051942338c3c08c9e872745d41c5c2f72eed0e1e1c583872c890e2e541839315150ace1c582b3070a0e5c5414b59808a5e8c10e802103c60394b4994fa873745d47dc814321490e061c08c0b073631dc1c38c78870310041c08c0a969f030c022991701d909de13b9168969b1ccc1ba4b4ba2ce1c348d84b3f967e2f2a5a4d8b121b92d1601f81512e41201e40392dc96870ffcade4b418be203a259fcbf10f022fca59dc7d9115a582259bd12904fa45b259ac10b1eb12cce02692548c93192405c47ef8fee1fd43f7922b24e92cc601c8ade939b00744e64b2f886a2e62596c4031c51041e01c95ef020d2cae12194089197011418b815f021a580a063c161022600ec29080c3018e554cb4988ca959b2b3474d4b278b7a11c2592c73b04d52c8e14c97908a5300ec0899765029214a40c18b56964300e482e421f82f2087a577c05115dd2c660c0883284cf099ca834b1781860524a5a4aef8baa51fa573c03129ed2b861368a3a959b2b341218e8e95bf024c06180268f331e64ade4add848e44aa569c01502652b463869698959f00fc9124acdb1621a424e8c49f13a12b26144916a958b024c061807500920a2c18b8a8d2ffa1734ae44ac385023b9a55fcee704fa3ba21b7d08d0dae0cfc1b783d8957b139ca7649c589ce271254bc28b280d2a5618b815f2c092a4ea5b848a938b0a2c4e24a91873245f2547c13f20e92a369c1942f2f4119c61bb84eb09c652dc24b85dd0ce129ee0a291ce94b74bdc936473f82be1cfc18b81132f911a6634c8b60946f09f48b449ed84fa45ca4f1c27d22d5277e08993d493b71f5c41d87bd13b304f4ae949d7a5f63d1a4eac0ff1625274e2749532939f55847dd425d82da09724e5c69d2f424e0cab649c789ce1ea4a7649c5ad1205b418b983c9233139c2a7891887db1d540b68299062e0f641ed83ed06f52706aae978e937b057c1fd49bb8a0a2aca4dcc4df06ed268600696488c7f18fc4d045f78c7a5eda11cc2390bed134626884f2936f147c24549b59dbe534c8a549b1921a068a4d7c161297d22f6a2c8cf88b27164c45e49ab819204ea4d4c51b096a4b049b144d5a6a2122a132c4d504c926164c29082934b504c8fa48c1896a23024d0c5250915267e21a89911531267614c97669337065c80748c18a4a190c245425d84ba23024ccc1950a4e5c94b43950a932f0cf419b819b25b516d62da93d8932705bc94b49919296459c2039158931b146c25b848a930f55847c3498581861b4c8dc497f89c64e0c9fd497d82a225ee061955311bd25e697f956492ef1604bc4857a92af4a54156957e929f55848bc4943928647da4a5c4032779250e0b981752b46428a4a0c0e104390846392852c8023004410841e9802207a249ac0111519197e008865e8a9f00442a7487d802221f2487c011136d1c0e008870288c70044231490d8022514a11ac01104690c060088300920b0044712473b80221cea07ac01101e9240e008960a91ff004492948fb80222b3247bc011314123ae0088d0281bf004406f48e780222642392c0110e49238e00895ba8e4f004439348df8022547a46dc0112a05236600892468d7b0044a62468180221a02107c011041d122e008848a81af004406b40278022009a338c2990d7a19c246bc3ff11a715dc39148cf85024312465d77328792306c1294ef30a122f61e68548916f1464c6f43798e660de2450c035118114ae008927b092a12e4048845308a217342a0852b1141127624e97ba916b40a486446fbaa5a261210dc21b0432079437d86d690670524b8f461387965c320d9c22f0c264b2a0d7d443280106ae30c961a835306a40d981af03562bba2f7c16b2b4a023c290831f8022030c01f85ef026a554c0d1866d01ee0404a60831f01c9204e668878519a51ee63c0878515cd1ed629f853d07b51ec61e596328f57126ca6d94ec8f3b004439798a110351ca61a8820d2f191b8e3718812847300441198239004d1c8e00893ab323a1dd2311c58928b917fe2cf854a887f))) (q (ReplayFast.packedGroup 6 0x517c43c867710060fac1128053048931d63588c7498f316444df4c77aac23ea263ad33100a23e0c7b5945f1f1131c67c185ed0ce65e9cb7682b098df50dc08598f280df01bc3f24c67a7da56c4b554a8b8242432c99a8a8a98931c247854a8b9f0a04860908c488a7f164445d8703137d0576b32853f287104860ae8120918712b4045863324b2327441c873711862072090cf37024231745458e9098cb5cd4577884f2eb61facca14c5598aa15f2545c6b10d46167c0b0867318de31942ea8a8a98cb123c6328c670bae3ea2545c67302c231bc256859f2bfa5754425886915161ab48b34a8b9f2a16241728a8b158d31be28d86ad0d460b1462645d58baa4a52636c633055a014494a8c69ab6e1f943b188492c8215ea633cf9504e63ef2632cf950e123dd2162c59f30920b141f981dc98c70234630c5190c6611b262fc4f119653176232859f124e058401c811327ee6124bb694452e1e039262bcfaf18ae3e42090c12121964cd40908f8498b732ec2309695156104860908c4898a31c5c3dd4121a66a048214bcf270e124122090c1211f1109ce01794370fc620eca268296824309cc2cf812118a1315e2028f9c98a33dfc9258d251a523a24c00969d005e315a090c12124963cda139c0750596316c1398e891a523cfc2cf8c511e825a745508c579e6a248479d4c4b8b72315a139cc5b04e6167c3598fc71896119ca348aad0b123eea625d33f32223eec5778f4e84e7316c0b0859f2bce0b2c3398c510d6664cc625846704e65cea625c6b302c2167c24786731312139c99f941917e212f4b74854f10de4f842108ae91aa224846254c5b859604822b2c5890ac92a2e0b98f95122a05f4af48f4884e75a5413985f5151507d62c48aac800b106416b800503ea202262bc63318ae497a62cc63324b2315e420883911022074c22851726f50eee353859f091e146c257978511d226b41dd874098ab0b142bd4c5388d60bd2628d2850d563dfa623c161188d313e3868c4e8243167c9428f7f27ee05849428d350241312e9428c4b1f152356bd382b109e23cf2158c79b08c232ecb9388d480ab221cc7084a50bda18cc33b83eb28be014402a82b0910f16e44434c4f848e16ec03599190c1931362c8848f095e146cb61857b03124c1c98a8c2114fa5472625ce912a563daa624d2851eb1311e09093f6988b0584089819727ee076c20b81a49887012c9994c3784ea1ef25c1c09317052f1e8ac8bc722cd2fe60a98bf898170584b494bbda4b23dca0fac7fb03e92d3e0a98b4e952f05b454b491982da24625abc25b2d4529ee1458a7a95c3011c06d84508b030ff42bfc5810afe148c570455da4561572570c52518152a062e193ae905f149c245471fa0260ab48cb470185961b7415198b115c11bfe9c58f048d6f59540ba8bbc8cfb02e4004882e8cf704fc75c46798eca2a0231bc75513d9169e33e863710a219ec33c871f0b4e1ada33ec6ff0e0219f2419cb57106525ee290815512f530ce8ac92b7028a437a618d5570c9130b60a1889a814300fc04781512d820284239831e98530adcae24c25848e5ee2127c24f134d308e09e87bd2799246624a89189843059cbaf4c1dab3a05d48374c1bb00621ea288d73509e21442609c3392ef106160c293ca938b08f44e24c118a2e4a92606c4e72da9302e9838b3892fb149c25a897c8e67610411a47318e621cca5aec3d106a607821bac3750e622d72604d48d2869301e2f8966a98070a248b94c01866e0dea5ffc23d306d2fee293897c96af0db42f847338e66122a3a8c31705325e840a98b4f16ae3254a46836d0ea20f622bcd5470af202ca5a7c317169d2fe618b8a19247a554cb418129067d28ce899843914652fde0b3851b11d2165425a92c121192eb60af8bac97eb034c0134bf3a0fa2e048d74b97972e02725f8c4e730092f3601d977300f92f1e39c91b2978b09f49dc4bad82262eb25e1c4cb0a8d033606689a097834e4c8134bbf8502170c04d4bbda45a02ca209c41307aa0fdcc724bbb855a3e3244ec89d2c523e2a508d4c11422039a3d6c7ad2d5d15962b294c68b87170c3ea4bb58e1a46125d9d273293649fc9339646975f5d1ca8b4bad862e24f25d5c2ad23112ea620e8413067d26be28d89ae974f1254a24964c829b05340ee4b9d8b7211c25ccc033055d2e5e156827d0fc61fa41ef898b2bf60e7416c4b9380625c425c8c839245602ca5c7c17331a52e368e1814321212e2eabc809c97134bec8414b7782aa2dda5c3c02f29f92e16c0888f4944f04fc51390869707030cbfe89ca936326c497d4b81acc61f54b034b7f82da0fea5bec58b0fdd056e290815b25f6554cbba93d493631484049804502aa554c4d84b7b8b1658ea3f7c4ab0a3205043f794ac803f18cc00f4b21867a2c825bbd41d2aa65e2c0d1446d894611b214bc297286d2dce14b929491c300ac775455d8aba2382588c14903b51576588855d016507d612185bb03e92dc6a9e989c959b62c45664b6f922a5f2c0764b6d8d7e64125b5c10b11912da6ada94d0836755d442394d082f74b2c0d9817a96cf51c49d7494982ea52b243ec4e909c221f214bc7eb052d1d7e3af89490bbe115a5b2c11315292d8e2ee978c96c312b4aa44b5fa8da4b5cb2a486fb26e1dc4396848a8447088c96e456590de15920bbca1b02ed) (q (ReplayFast.packedGroup 6 0x22d485c8c99218922d6b9590c884e70974b9585fd116a048212ec6a302421ac463d859f02c25cac2fe8273190e1c2412e9162971351843ff9411237205cc5778b88990f1c248ad42738056123c256808b190e4444156943704e61f8c3f48dc91076222c47785a7a82a136c26e85a698f73174b958ed518f6322464cc27903dd322662e8ee698f73be4461d91b2529097614388c280030484000825d219e31ec85c90c92976431263dd33118f600ac64290dd2d3a42ea63dcecf24963b2a638d105177e437214bd0f1177e435a12ec25d219e5a7485c425d8242097463890b9114a432412ed3311d910006090825d052e00040158c45190a31ec8b04c83a36e1bc463fc321282531eea48915a988b00ac642911086431484c0e884680030a5c0008321188a3b9c77894bb1dd531162cf81610ce600e408993f7181e076c353840102e6322c2dd84f32f862c4c26c8c4518b3459c64494151072211442996ab05ca46da2ddc59f0a3612bc96083ba8643446c76a859f02c200e408993f7181e492c353859f0ce636ec8b383bb09e65f0cc17912880030a5c0b08321006216ec62c8001177e3c9a000d4bb00023c4262cc4ad01163bfc77c8f010b7a31622ddc59f02c219cc08993f703b610040b98b170b76311615682792be516ee2dd91b7237a51948d445bb8b7631ea58bc48f11d21eb435a4321852e0c8476d803319010c8614b859f0ce64fdc19084250d690a5ec88933f052e00ac64286232d3a1bc68db8aef2101188e82f8aef22510a5e2cf8bf12832198c9988623283216dc99f99111906082492582968c47446c9258ed684bb167c0b08121095a097435586230de200ac1cc974b18fe45f2378c02b07325d2c89e87d7013644bc210983303ba04240b98c8c8c47188c12e83991dd5188e2cf81612bce00e40898c47268660cc58b833d0e0e3134622425d8b3e0584af384ad09ce2624a0c9331267e2fc495285b70de2198c28b851d0d6664cc3d184f3084221d40ee8173191a097479086231e55097612e971b1e5d3236015959c99174b34ba080e8991360bc8d34c87a24a2efc89e4c85b162183a641cefd15de3aea640ced7177e3b8263fc7d70a6131f65df91e68b770a1c2dd94f31e5221ea63dc8a523550c8688d8f7724960c82638d02921dd31b601e8461035e1b14a144c698512027a633d2850009221e44381b920d1313e016804d048252725b0d01b2cea408a4ebc40302ea05044eb45ef8bde12bc4bd49d7a71e02ca483c16b28710c86190912a91ab5584894488782ea567233bc04d110d0faebd68fa684bb1c346334005800a3e12112c5b709110146ab08fb0800b2a2c0028f37044a09741f58677120e175c02888d4920f089412e83eb0cee216c085890728fa275a483c10b170e3e54c7a8fba90b73a6c9258e928cef19cc2c882c30d4619da1f5c6ab04bb08941f58e890216097479c885b1e7a241c2eb8f3b005e5482483cf3d1e7e0924a1f806c90b73a2479c81a70216164442d8f3f0d5a3d0c205858f153e27ec542984e90b7092403681f983f21f2212ec3eb1e8218cc1128e89091e241c79e84a916c2175c79d802f1e7a162c08584f12e6a216cbd5884709b23ccc41d825d29d92d861f589071e7a3d041128f3f1d1218cc247804f284e2a84458884b1e761d944348f4311e616746068f32920f1ac41f582251d12042c0d389068a2b163c28a49079e823cfc2c884af0a3618cc74486730bda2a844588f3b0ec65b0c2bd8103262a1b3436886450be6570c994890693af3e44c7a8faa92d3024c29089b13056388a46ac8d52ac23e544438fa891ab313c7494887afea50da1f5c98707d6089402885d7306a1f2474897811f050fae1f5822513123a447c48f8b15423e0a1f5c3eb130d110e07a811a87d7123c11284670b223a447c496ab109e30343f58b611e8d089679b82250d46089423283eb0886221a2d8c59d2185110e22182ad034e19cc2ea8fbd12ae45b40ad819d1e9a0b0c2d8444388860ab4247851b095e1644245863100a231a4918488787d63dfa112c2251e6d09160bc89d6844b0fac122822507d619cc2c882c30cef1a9c7bf82ad249662ac7e344438ce606841d682ad12d108961f59331048a146c2578591044a110a122c2451f2e17547dd44439f2e31b47e14225a4960894b558f990b72211c31983df1076193c22187372b2d0fae35586730d62096c01d83eb1e7e3d042f68633094a235479d9675110e09d4c70867730ba0aac17986b325063d0c2c7870d0eca33742c88f3c87d71ac49988c710d660fac4e74c7198e23e221f5c25b07d531c612d97a70d660fae54b8051284e31c442383df1f163e3c7c085b90e726112002ca8b000a0faa63ac58f1495313e2ea8e9896ef446c9258f6c87d70fac79b49d782ea3d321f5ce91021612b47b5802d2b3a05cc0ba89d680a700b462740059516014c79b80050d460faa43cd4131f0d0fae7bf800508ca0faca34887916ee17547de4b7784f618cc1569231198e1f8c20583df261a1ab47d748798baa3dd2401c40b198d0faeb95800587d63cda000c24304f600140008418800b090c156827b00090fae7c48245a4963dfa112cf9124963eaa029cc750d623cd46938d23059619cc79f85ed11aa3cec02986ab1e8101562908b7680a716f401a85ed094a18cc443805531c2) (ReplayFast.packedGroup 6 0x23fa1c9c7bb0725106e3eb8806882f13943f9431f81260c7a10dd7a304350fa63198f8c874312dc37d4377809214aa185c6690e8103c618081eb095a1664c78830b1dfe46c47098e0f091e146cc0e80f10f961f8c2a8430bb1e21664773959b06164574834851b2f0a22448ac84d918590c2eacd84ad01160c2c0b08c4b22c50c2e02684ad011641f48d9863324be20f4a724301895e119c9a3917683a307441568599095e18a433982cb0592492c8c242f1a496475a0e8c0010312001400680010ce60744c78915d0593044c0b08a790b762c5a0e8d15b2962004c8bb8599022660cc35584af091e0584359853e83130984c1c400d800200142eb800d031207441c4824f059200aca1b81d30fca2124b9a918c859317549258f20849f51f48ae41d18bae01240e8823b051e167c952851d2bfe13cc12741d180ea45742cf89210e160742147c273005650dc0e987e30fca1f5c42493af2e6a481a139d24b1e31093e11d82ad095a167ca0c84e7124216dc382820910ea155c68c423b88c232ec9998113002a02145b2820b178a297a109d2b725b907462cf933109ce24843828d0b1c1a21d401588988313175cc62933f2b3607442ee8213031200aca1b860f03a61f8c11e87d7133a10cc04c4213a67e45720e8d33f318a175c8ae924b252a1f8c3eb8f19275e47ea0c7d24b23f50626773812da4963bc2006c005000201d4006410d8e4a1d5a082c6b90d7e1aecca240f5ae82499c1cf40d1895a19d2030c0f500c1003624685d700920034068810d073e11441bb85df0d6663dc096918b098e06242798915264a13e436680eb020a1d5c10288ab004d04b6246839f0bbe0124228859f02c26444c02812d12425ba49ff8725084230046db410d8ce6175c02480d130ba12342739727031e1134359827331ee04320c7c5d709ce5c9c27593b51bb21c5c26386b30d560626339918b16160624210815f2cf62ba20c4cac9230d03462eb89b5091a012413a828b01a20e7c22885df042604b477686b311920424c7b84c7061504b62cf81610d661e8a068c5d7136a012427384eb1dda0344b7897410bd61c5c2d1842d170a077a068c6730bae5c9c27380d1089a5a543598273021b2ed455940d189ce0a2c14784ad0ce64ed4359875d098e0bbc068810901b60fa464640d183c2077c071812d20020e4a006c9b5091a175c02484ad0ce6166425786ab2d624cfc35998f7049e1844226823b1dda043420b82f101a226040e8800d01d90346c7b804904ae2c4c18580d1038e08140c4810508360c020c4c70b262a5b8c2bf410db1ee093c2e685df267e01240c48109021a462c64683e9267e057cb7283a0821b04340248021040a07fc0f180ed05e6071416497e30b01062612b8b133066077c18580d10e161d740c4818f0e520bcc399890111fa286c56492028477093c2e685df267e0124105828b0426080c97482ef05c60c2c084918b11fa0e840ee80ed02e6063c00a8c8d047634442f843a1821a071406b97e30afe01841d08333121d0c2e58980ff01d5093eacd933f00920e7c5ab8dd9049e227c210841705e21d7410c80e101c6076c0c493c1067e2d1c354830b1cb5227e5bb8109113d2ddec1981e103be1d740718189031e04b41c093c096af0a2c97482ed05de2d5c10e80e101c607825abc1e304022d5c0848115113f036c0ee8173113e32346884b5783c2077c1b18189031e04b415993c08ceb2ac45598aab156e141433a855684e709cc8fc48b5916a3c624eac14903b926d62308b56800300040c190ca90b743ec10490d88acb516c26442258bda51e20c1c00118f6060c1128565188a216c00248c38d463bca42dc85b1932216c0188bbf0d46476242dc5d52285171601885c48acb15948ae4709ad5646da112c183000208946228709000a216c452cc99222d216e62491388e130ab425785990c531194264862914e9171614397a4844b08942b2c0051186328a112c18318f60004112912684af322c4ea80e6844b469445291b0830731ec000885b000a32a46228183044a060c2fd80310e123272112c5fb055a12b45bb822483070ab422f8cbb0f361ab42db86f70b8a082462194d3007a018c4da8dcd1b96455c2b2825720ca060c6044caba24e61bc8d94ca9800a31146548c859186321476a4ca988c2328c621d6cb0faa48ac62192489947492c88d4c81a49647ca622c00118f64572540c79b2e4e32ec2308113010a189458485a30d69216e63d80011502216a5bbd40f0699089676b8c811dc200a4112820895031a8cc628005150200c46518c9c90b731ec42d8c4519521c245bb4ca9b18a32a490d8ef0995363147734c45b18a311476a4b77ad3a458242dcb7710b61c245bb885b2d3a3e5a42dd8c510b5328e384915c990b00ac6424ca1aa262a040188c9d194209e4b5f4ca1a3621b3c8d94c9d9df62efc78d4a81a28a449c5408edc98f700040028c7b0d621aac64e8ca1015e1b3c8eb4ca18732476264ed145015e44e263dc00500ea000463d4c9b8bb213acb9b4c898e1a5a5a586c5ed299a32f42828b0c98f71ac463d8c87a22e00c477695b3230931ee35584610d6632ec9338113318a1e6cb938b092996004c271848d18da29fc9538337075214b409048b5b1c63c6a139d4cf23fd097674c952b1f79048625f848a80030004139825d0242)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25ea301c25b0bae32ec23085df010a17ac1b79331230917560a282890e72263a1b9c3730baa1ac48c245d58d620dcc7789331127203422e1d4f71d8116b60ce8a2a8b4f253c1b643738d560dca2aece3713a664d2223c36d2dae3ae21b9c37301a202ac1cc917d0d9e44521b9c0d106da0dccb6b96ab109e1facab28173088e4bec78d80d10d9e3b52223ceb70d9e3b0a1b9c0470bfa19cc65d879b08c22db4b4a94410b5a0dcc1f6c4610f3617f406796d906de23344824373810a01fc3128a8916190dbe23085fd148a448c62d436d8d560db406880ab000e0e64864436d8d560db400390ca86db034404a80ab0002175c00390cf01a20db404a80ab0002001c86894190b6e00ac31995870512490c4e290c686db001c76480072662432a180d42b27690bf656293d505f70cf4195811a80c3024c0308ade83a3149c98593a2830727d426389fa829f541ca46955281e3054c1b6955307ca63e449340d1815606e4002400da49645ea003c0d10c8e069c0558a8b012a060c0f5814f000e0744078800d088e4572078c0d10922074405581a71516053c0038095030607ac32380f1095a167c006844702c2457c353916718a60dca006c0f1001a3bbc2ea800d03a23b9a147c60314890036068828f0d5600342ea915c851f034435180f103a2003464091ae801b074406881a701562a2c04a81830d4619cc078803b029e00342cf811302c24fdc60781db0d4e5f0c279817304ae1364a0a8b9118b1074635580d0829f053c35180d0829f03440d380ab1516053c0e886ab0ce602ac0d38095001a1c74147992329450a3e05581a7012a0034787924b1df1053e0d380ab151602540c1800d01a203c43558113029e0a644ef8b65062e232c39f8a6702be0c14062968301d2172c2ed825f09da0dbc36183ec829f044c055828f029e14a2147d1770b3e05840ed86a7044723d44d641d1834e02ac545809503a1034699a80d083eb02ac1cc40d1851e07d40d380ab030607ac06880f1095a022c5458033060205f4111804d088e50dc17d82fd2ed1088e0fa828f1de505f6055839923663c042cf848f02c205f463f908282fb0134019817d044653d4646962f04ea050c084823d306e45c2180c0ab1e463984223839923710a3e14781f5034e02ac0c180d101e22a2c18085d5015601d48d98e190b3e504c423883b0226058406393f7282a076c1f884d92f160692180c0ab034e2a2c06880f1237247d42cf848f252a492c3f19207303a1194493428f834e02ac0688399151507d60fa80d1034e02ac545803306020a3c06883010156069c545915d01a218cc256859f091e05841b9c08b2826211c41d8851281a5052180c0ab034e2a2c0198bbf01e2457a147d66f0fba1f54445855c83eb03440d380ab015e2a2a068d335034e02ac006917d03ea03440d380ab001a170c2568eeb051e0ab4140834c851f069c055800d22b5034635880d083eb069c0558a8a81a3069c055800d0b8619cc54580d1051e07d435a8167091e167c0d380ab030603c433984250e9a58642d098190a3e0c5c27483d506f651bc1928c5083eb170c0d380ab001a2a2c068828f091e167c2d3874103ea388cbb883732b4d0a3e7858301234907d606885a70156069c545800d0b8603c43a081f5051e46920fac0c30292168c24794d881a3169c05581a71516060c00685c301e219cc23386b303ea0a2c47284f1008a057c18b985d2cf62dbc06894cd1e1d07d62e184670d6602ac0d38a8b2826211c39491c322ea167c0fa472987be1f5c144986525ba3c522e1d335034e02ac006917d034e02ac006818315161ca42e1915b041228b42db823d1759170e0d380ab001a060c54580f10b8606240d380ab030600343a08529300e031c703924b1c7d1d063af851920f60ab43a0475f96e65c6c8d445c3a56e469c8b682ad0b862e5c91847298156069c006872923b2390c3a8c59f188d1ca60d380ab0306096c53d87288e83638c84a47298156069c00687290d6247143a0971a8e5302ac0d38183001a1ca4a5885290292030c02d8c0b11451ca60d380ab1516169c5c087288e83169c0d380ab030600ec00685170a321ca429481130292388c06180e530924d0c1da4729834e02ac006906c8b4f069c05581d1801a45e4078d335034e02ac002800103d603c439487410c8e001c22381d10ffe3bb2223c033055a12b4045943703a61f8c3f4883b1116169c2234741834e02ac0028729006603c4156800103a212b43a09437069a1f8c13a89db17891d060198bbf1de51ca639486a3034e02ac00280f1055a0b2c00681d1095a3bac444834c8e53069c055800501e200340e88eeb0056074c8bd43018056074c63e40f181e21aac18080ab000a0a463ff915c81e302ac0d38005060200340e8800101e20a44394804d22ba00cc2cc851b091e0584bae981d09b21f2c9828067248209d4b14873382122ffa394c0ab034e0014180800d03a2000407882911dcd0c060e881a70156003418086b122b507460d380ab266a074237dc095184514fe257853e8abb12b42ae46c18ce21d42354c41d16b919d6024875e863f054418f4669919659f2314c03b1765183eb628b368b770cc459044f7891e13da2c0d273191515fe1658b0e8aa30b2c44e452b890e234a082c6c1020910ce24a8c0c871f0c9c1c7442d8922) (q (ReplayFast.packedGroup 6 0x1c04980c3020e054c9c19577026200e40b485211c464bec87495530b225dd40d180e506720cf402c81e9076615720b4c0ab000e03440e9808b01660ab40068005020e4e0c09881532aee379436088a4826319cc1618eed21d216742c887711dee19e47774107818619cc05582c3055a124409881690a424bec0aa897b29da5574aa9854d095e12ec2698107034505a64f181ee82633bb47748155028a282a059c08b001a034400380ab052e00140598131092245743aa816d18f241a4449915e826302ac06181532bb6457424881530a424bec87487552aa616742c891672e6210dcabd89c8816702ac002800d0066034405994f720d102ce0558005001a03448ac81452ba61f54915939b22b9022e055808b012a319c0fc408b801a022c05581f9000a1adc0b481d3049a41d429092fb02aa04c40b980b30fc61f5cb0d8275178a3bcc6fa8bf8849b003404580ab03f2001435b8169049a3264832424da5f605cc05987e30fae503cb0d41f9a30e05a60fc80ab02d20254633416983f2003404581d309260934b33816912ae45aa131c40321110936156824d0af202cc76e87e92d76262c37f424d82e605d40bc8ebf2b463c5a0fcc00d011602ac12680048117022c94282c6811703448b180ab058e0014247829701a206846ea808b095e164428d848b258207e409e813f028a22ec8ac906910fa030caa985b32bb64fac59841f9858e022c0558005001a574cc1a87d4811702ac1638005001a18cc24780d1095a022c0fc813d027e05148ac8263222216fc14395b926021f743ea84d91102207432a85172edd098e06880070156056c83441f98156001400680d12ba61f54422818fa826457a096d5792b7100360fc818f001a098c096928505e109cebab8bfa825b04b4127d68b0cce32ea096c1d3025900360c781f904c600340e9824f071251f4139424f81560014156841926621a9c925911b049e47fa20cc0ab190a0012131c6a3031d093e13c8802831f093c0c781d31dd6599c0b59176849f063c24981f9049e5a2cb33846104ea2b841318085009608f420c424f831e025412781d31dd9063e0fc818f22fa02ac00282ad095a0a041048a2d0c065d3c300917b0d5a200c8c04603910a223444587d7101e575cac0809c831f0ab40e980ab000a063c2eb85ef0b6e082433b9331230d17be2eb9419197622d20c7c0ab000a03442f786030b6e08243849331031d1c2606886030b6e082433bc1d324963c9a301d419197632822f7c04709125cac2db8209230d169e4bf84d68acb025412745578c4202121b7d561235d0d36257882e852f03440e98ee683f30dbc06881d322ba4cc477341d3800e074c0fc844683a7074c02697810f9620ec3eb802f095a042cace817502e62e1c33b829701a202ac2ab834d0009155e46495d311de505413a813d028a16dc26c9159326a46bc97a907c852f0a5c2ab81f9800e12b405582ad03f22a2a2abc007052e111e06890c4852f074c02697810f9620ec3eb802f095a042cace817502e62e1c33b80d1000e0a5c1a6c34d25f6568c8d7434d83a619dc01784ad0216221a14bc02f01560014ae992dd027a09d461989850f7a1e920e9c0ab03a62a2c08582970c06111c2ab834d29ba0a6c2f74557888e50dc3f4898b0c060a5c0858007069a0ab424980ab2d76155c2b285a713ae45a2301c29703a63e0a2f7d757168a05ac8e189d72121169e843938b212d159624985ee8aaf47649c591c2888f0dbc14bc10b088e0a5cc7f855718de313c948911a8aaf111c14b929101a2111c14b98ff03a6093c8d8969d224d111e2468297069a175c4838447055a31bca1b87e9131647ec9c596bb2395111e48382c6826b05440618135169a47221a6c10b03a6093c1638c4f222d0b1e068915c852f074c16385d7052e31bc7c442c780c603440558007021619cc14b82ad18de313c88d845f13ea29d4b2898ef058d0a5e0e980d11efd093e0558c6683a70344003802b049e0d3422390d7052e074c35190ee888f0254055800128fa15921a6c24f01a202ac01584ad0ce6042ca7398230aae1f2438e84ad0aae0ab4b958845306a0344384424f81a2001c2568447049e0d3486b424f812a02ac000802b01a2001c2eb8565219e074c1274565812a02ac00085d7005603440038c7103a64312223c0d1095a042c2ab82ad22b90dbe068915a86db12bc2b2434d855a07e630c834c81a30dbc0fc836d01a202acc788eea86e7224c75c436d83f20dbc2d38d0706da125403a837309ce50642e68447151a53b22d3c1f906de3bb21b6c37303f20dbc2eb8ef083f30db408580d1005612b42d381f929ce608cace87cb02ea123c301906d226a41c2301c5a70e5203420fcc36d01a200ac30181f929cd180e068836d06e6169ca8c810b005612b4be687408b4f0db408580d1005612b430194e7304656743e5918302e61f5c29396dd01310dce2d380d106e60db4085802b0e7e539cc1187c9306a446239fc0d106e60db435884ad0e7e5a743a0c10b20e605d4646473f8b4e03441b9872986da042c01584ad2f99180e015810b1839169e35880d1190e0dbe031837306de169c35580d101562a421b7c5a704b619cc2eb8cbb08c20e242ef80850bd60dbc8ca45a78d6219cc068836d0c06191c12d80ab12720e648bb848f2dae41b42d384af152e) (ReplayFast.packedGroup 6 0x23447c2913722ed0cc602882810afa1a5c198457da6e655848ea4331aac247ca0d4c4b1000a0b2c055848f02da096c0d485870d2e09cc28d82bf885631e4298899709c21d14269876f057e15f4bbd930706622a14972896e857f1d140b6803905964c9c96f819b06620ce4060810f12de0afc07283170c2609ac10f42738d2e162c002844704e619e6140843e888f111c84942738b1e162c34d8fc08353001416580ab04b605b424784b104e6146c2c8842b18f214c44cb84e10e8a134c3b786790afa1adcbbd9307150a06a233cc4b1091e096c0b68039033619e4060810f125a0c5c07246b789c2146c01c857d12662a24473896e8cf31d140b68039264e066c19880c1021e25bc072895f062e184a33bc2450ca919d62638a3084e71a5c055825b0156067413981750ca909ce00280ab04e6067432aca310c07131c51545ef89e64c9460745e3aac23d322d6c0051e8e16b4ab084468b5b02ac0888b8a8b2702ac0ce80050d2e28140ba827382f2111c088425b89621484c3c81a304e6096a2bcd8b30fca1f9c4249321295a65240dd45738ff206ea2b2c2a50aa22972298c51b0b250f764e48573122d0ab625883dd0559144e2c793b689a7164428d935b2d8512ee0bc84f1173d12d6990830e895b0a045b54475827e5392223cf4d21525d0c853441990861f7c48d8f86858f0a944a58435182d09ce2c892c0800b0b1c942800504e63dfa1f6c48f02da1a748468c78876b091418f8371821600bc253959c8347123c25880930a42055406192fb1c46554c46f81a306e25dd419e896f03ea03a49fe859d0769001e24a8006811713c4045436f82b603c212dc591091e12c4049825a863f3a6474585192ac50bf608589e685e320e44228878858f09cc8ae42ad89620824c4142978e4a19d2148c4750c861904a1784568513011c246845f0912644c2284273800a1a7c0dc824d80023e320f7c527094e042c25a82212b3a1f240b98845247a1b549d14005800a07bc8d9824d235655843ff91b884b723040fa424d83de00148d9933103de00148d98f01021600acc1194e7327e46e20f7c0ab073200140f7824d0d3e00048f697a72ac2483212ac4e7085509360f780050d3e0004796810b0056608ca73993f241907d6290809312de5b520f7c005230d0166ab091f4800b001401994f7000a01640f781f5049a09549b992b720d202ac148815a84ab55843ff91b6849b07bc9f887ff11a907d634b800500b207bc00095610ffe46ea0f7c1ef2362225c9b941ef8d2e04de00091b480b307d4002c09500b207bc002869f026e10fa002c1ef000a41b20f7c059000a07bc126869f03421e6c65d8075091a4cc412a85cd1c1650bcab088c1235d095634f8ae7224d093634f933120f907be00281ef09ce07e60fc813f01a2139c21f95612fe210ac77741f99d72042c01580d1304604f445d907083df07e40f742098d3616920fcc1051dd907be002906e80b3001402c814f800245fa02cc14f000201640f7813f22ca1184246825b010a2b8450741ef8bae118484290af2466096c00b83ed010901660a79331000246d49988461091a000405586b114fe074c0ba85ad02ea12bc264858700b20424a65808500260bb4245856d22a2288a02cc175027e0164143914683a70004851414f826a0004273814f051255840b4842b22e505a685581051e49053e0008b6b087e3b1209ac00121463c74082c13f01a300aca844059a5b20272002c093000a016425880d1020a1a7c09a410580ea1a7c246879b266204142718e0b11b60dba068c059000a034434f915a81e3123c4bd40d1896200e403a80c301261a7c2468cbb0f364cc427584e3224e382cadc88db26a21f548d7848b24565234a7c804b145d0166002800100b245fc03a9331236a175c65d85cd091a0414230825b010a63641f68ae11cee053a02cc0050002016489f95b90faa48ac9cd91da80b301d40009331236a4cc42308cbb091a00e40618093012a1ac40d786c5145e01648a8825501e25cf2002c09301a205a4258800503a604d670381352349074e773810b11924adc3d48896800b03440028ef931ae2daa002c131224e001477d4169800203448d68131236904d6247852112f6272c320848a81a3034434f800122fe000424682fd026a2af478e41358002042c60188c880c31234049806111b22304320942e826312344e34061891a4d7c02380c311b219042f186f901d663bc9ae806081a31a7c00080d1091a271c78e81f7228d034689f81f71e25028ebc093c52ca9022e22d884b10ae144a006c531278a2cca003c7a912f5001608582871191000600280ab1516001c00682ad0c32028c003800501562a2c0e980950002022c864947d292a1184766408b800a02ac54580950002074c06880070116003430c82ad01464322045c08b19764cc42db885a81173b2c76882ad041216dc2f7400d800e111c002c08b01a2001c33980ab000a5d5c00682c30aca4574156906f02ea28944ba8a730d4e252a006c08b000a00342208007016702ac5a28151250a5d5c24f96670166041e25782728167030c0a8803f063e2844b28977502690016045800d01a2001c33980ab01660ab400286b70586041c8378491026241ac3aa816d18f206748388179144904c613e81ee820f003405980ab000a0ab404581d301a2))) (q (ReplayFast.packedGroup 6 0x3edc11691cf1332100c04e87db2642070c0dd858703f205cc25781d0857f123c29081551c461b24aa9887118f10ab600080511f1909fe7db822d087e428a081c10300a209ce0009188848b05e48fb422da4020a047db420988c227d20fcc58b23ed040e081848f132507c677a8b872321040e02880ab020607e40ce8001020a05b411681f1041242aa116cfbf0413162c32a41f982da123c2158c7909c21d340adc51b0b2212bc62a84d329564c1a096d0b72422224c8f84111a1324dcc857410382da123c00282cb0156388c97d806102060ec496f8c790cd9040e9c18e23012605b42478051000a0b2c0818591069a31e4322976b077216ac45386dd141229940db8a5c8207014400282cb015605b4290955300c24bec247800102b61b24bba866d0dba0a8c081957b025a044460c8505183d04b657d81118816467a082c17502f242aa030c48f0b610146002806100a20b2c0884051800a018409680510d360414249897d03f2023c460875d0926252c0858063252e27cc06c9651272e0acc2899174825b01440308005059602ac082849312fa04b40d4c4b1086a0b844ba876b0b2e4c7a096c105025a0184002869b035107e6249808f02d614fa0d4c94b250a02849db412d80c20014165966702d61a6c4a58435025a2a7c2c7918a825b018400282cb0d3610d44a5936e820b018400282cb020a044634d8434820b0184002869b12960b2c2b240a18b1e3c7a02cc171279a2832028c00500c201440888059014248ec055819d22da100c83881750209028602c811100a202ac050917906e205d48384111800a018402c916d08060b2cc9d8051022201bc5b58fb082230014055819d020a2dac122410580c60b2c51493a505f90166c92805180a2044402c8061000a0b2c2bf82a9025a041434b8edf04da3c841218a3a825b01449989183000a0184028879b2e4e0b2c02c82a90afe04b40d49170825b0014165806100b215fc15480510f365c9c998812d0353100c05584bb09e24e5460c412d82f23e7c096913080a3016402881a900c2082400241a9892602acb338697035205ac0a881ef033a07e48ea909d02ea28ca0fcc58b02f219d2028c05900c20014165857f055201440828e991e463c349f88ede820b0b2c0558179144606749ca806f14ba100c7824051800a0b2c03082a90afe07e48c78061000a02ac028806f033a04120fcc00500c215fc0fc956122da3ec40a2914323aa16fc23841f9800a0b2c03082a90afe02ac037819d020a07e434b8679088d07e67ba8fa9048a16fc5cd83e317450416165858b02f22e842ce894b165d01be24784b112f50166082806f304e4cc402c410580c201bc8b88005015604140d48f231e2202842c581790fde0afa0d4c06122e20014b33816b02a214c40d191f4820b01bc0d44051a2e204145e28050835301848b88005059615441528105096202ac1b780ab033a14c40ba8a22820b47d47da91d90b1605e459692d72c3501be037810502230ab4942831e820b01bc082831f09ce04c40fc8e90820b4cc4088406f80c20014055806f020a06a2104c0ab0353028475c8eef1dd2068e0ba8b7c820b599c0b5811080df01bc0558eed1dde3bac7488d0503460dca037c061000a02ac037813d041208b408281a9171601420d4c209060601bc09e804500c2001416580ab136206a413082a51e1108260378111000a0184082813d059602ac0d181a908ca1ab416341a980c200140828987087e16b2037c061015601bcabb85931b06178c0a08d3880df0184002810500de0446ab09182820b09fc068d56122d901be05581a304e601842c986970156067439a867726e6289a030c6a5000a044434b81a900c201bc0688f1b020a4282068c28116d610fc75f406f9d2e3d2c7d9810b049201bcaa540618352034400280ab02221a5c10483311bca123446c864102a655dc5468060866301641408b6b063f558478b42098222034405586970352054cabb848d1a7e55847d888d900c2190454641a981a2001405581110d2e1ea40b684e7117606740d481f10a6212b475c41a981560674165831f139e091417e824931de4a7c510411181a24cc48c3800501a204443cd8461266206a434b869b2e8219e42ad41ef8962082426441a9a6623e12088c79b09c632ec37b84612662123416580ab0186054cabb86972bb61c5c9c18153018612c426485870d364b842d283e50da6236c96f83dd1cb5034600281a9022207bc1988f1b1f6a135c0684331876a3e1448d80330fb222b4b2d94f71d7d07be1988f1b23b200bc0f78058866345dc19893f105022dac98298671db90ed67d384ad1e150cc674b802f2cb6493c3e58f731076512cbd04111800a02ac0b6825b0c2604441da85c306610446055819d0222281463b813f1d7a648484945c3876a0a040198b6b06e6170a309c69708ce51a2198c0ab04b605b4198842b09b22a3c44d4331815606740f882bfa1522e1c76141a98352461c00280ab02da096c198917d0d2e02ac12d816d091e12c400282cb0c26146c2c882be8c2700cca7b8531aac242a2198c48f1ea25584c598fbd0fd21a5c63c853110ba1cdc7e5840b0b1e56643ca41a9800a06a41988f850502184c00281a906623e1483781752af2246a309c43f212115f6140937323090cc60d480050662149c5a786970596) (q (ReplayFast.packedGroup 6 0xbc0028fb111322bbc02281091e96093cc14425b82ee068c3168063000a167c34d86971f8e119c7dd858909e201140b085ef1959093e41c97cf0831068e0d181770d3e3e4c0028599005e12c4247851b126e074641c8da8834705dc34f8f9518ca3e4a0bbc17703463bcc0e8817703466082122c1610b0107e624788e283a305dc74881a38346074434b81f901560e648d99145297647ea108c62f02f107e600284b1268e1a5c34d83e303f21ffc88e94bb2d96612c90341f9800a1a5c34f91bd22561204a3188dd107206ec4229413237107460d186970872074489988ef10861f7c019966f03a70014057915c83a344cc46e80050d3606ec89981d111dd068e34b81a31ef21a7c7cc8fc3115e10e412188dd03a63ed20f8d5990c19074e7e180050d363f2c0dd95991f7a1834ad89412834700140d1869b0d2e22bc21c88dd1f0a06ee247851b0d0231320d1c1a303760014258859f268e1a5c34d83e303a507a642088390f862114a098f7516563f020e9c8af059624b41518f8728ca30fc2c48f7c83770bc45de41a38d3e3dfa0bbc1771de605dc0d181ba8363305498241a383460a049b986971de1068e00280af1dcd05de0bb81ba82f3586c3ea8845134905de0bb9187000a02ac34f817882ef00140c481d3000a02bc08981b10a5258a415281e90b321a6c314817709b20e3409e81a283d30014057857d17e645620e9c005015e02ac0bc41d1800a02bc0198839108621143ef94132cde457a0ddc69f1d22001405581791f0906c6089804502be232c18b8a95314a03a453880151bee1bcc2098bcc82f3044c2cf8161091e4fdc0ed869b07e205e415281a3943226b20bcc1610b52044c0228c0f062e2a544ef86e700422c0c471864117ed05d60af95d882d75a5c65f41698c32520a0a0c02b275e092459d4135ae724362059cc2715fa141461540058166001486541058a36164424e40f38d02134c2bd8a7d09965472059d285000200148698005020a02cc34f81350d2e1a4c86790d12e7203ca09ac0051d9104b608484d90a122402082d331020904460498521091504163498697000a1a7c05990c9000a431400286192fba4342079c005218902ce0028f5880a3096c0374005800200140598051020a04b407981350222154c0a090a282cb000477a4141a8e65d5c00091b5239e05040bc4111a8e65d5c08841358166014409680f3026a068a079d285020a0014a54947d09ce5064028800102d2146ca8e842b095e562c2c8866f0cbe5c0c0b280f282d302cc028812d02d60004ab0816882d704b402881ba825b0414002824f025a04140028051016600040b581b120ee05d40e886a70712451c8da920504f2102c5d595f283a3125ca6986a731ee00046a68d4b1f8a3e6c7e6950d0e1a0eb45dd897282d71aac002412da662041602880b3000a0004082816b03a604b4bab81b923b600048da817500023c748e7810b2cb60504201857282d74a140b54105820a154c02880b3000a04b494295ed2eae599c09e8001026e05e48e7412d81660144000812d02d70004028810522fe014400087ff1f1904b68ed8001034600cca7b90a2820b00140598051025a06e4bab816b020a00040f841058002041484c91ad23c62df48e3416bacce05ac0d8412d800a02cc0288001020a02ac0ce81d10d4e04b20e8c0b300a2000408280ab033a180a096c12d0b1e28c2096c12d1f99055e009801b0ed1041e24898ba81a3084424540b3800a0144068849f0166010c0ab937f02a21b84b338107022304dc00091cf08060442059c0d101660012068c05104e604c406841bb80023a7cc928fbe81a30144139800509220344257859121d225ea068d2fb02e602ac0aa957700020144068800509221b240dd833d038612840e891e3324a3c4a0e8c00100665584aef8f2483871484049848b13a61eaa0ddc0011d3e3eb45c38fbe836300040d840d181a2014413941b1aac247da068c093000a02ac29080d106fa06c4061815525f600e4aa984af057e19b4bba833902020394a5a81e900222702068c5210126001405581b108fa030c0aa8e2325f600e4aa984af0d925dd419c810101ca07a406883b31c6d06c629080050936024c055848b0c7a055471187ab29e255dc27089d3257e0cf426986c880a31a4c002c051000a09ca0bcc4030002428c4a185788223000478e817923ed040e21a82b2800b4a14156800500a2040c0888bc500022dac77a41798216162c0bc974529fe0702088c005000201440e1811104fd068e0008fb68223070c0818051000a00040d19331049a2f140e88145022210f48594111828a100c0dd811103622e2a088c145013a1f6c99087dd10ba100c0008949037e04440b986ad2d8642dc3b18790837702743ed9321000206ec187817502221ab485b41d1978a00048479171238e05d409f95f126e61f6c8e993210d5a252c71791748347070c0818051000a0004082933103462f140e88403028a02743ed9321269a06ec2c585091136478a0e8d08f22da224c8e341a380023d4c7d281a31f7d070e0288273038612bc08180f08387040c02880050002070c7db8bc51332074400081f9013a1f6c99082452699074600091ce8387070c08180ab0072030c0aa92fb0d920154072866d020252cc35e807c838704240818051000a0004055810f057e) (ReplayFast.packedGroup 6 0x4860a78001000a0034246859f1312139ca0c816117e212f4b74854f0d66611c97893e108422ba48cf401380260592043c4d90a1d004e002814f1976118400981130aad004e0098005029e0034c628a80802700140a7818f00ea118435998c50f365c9c65d848d136a021c089933314fe5b4463692a700262c2419b83a927ba04820c7d331029f053c0c4d3350009053e126818f029e003400081892401063e12681d3000200348bf800d000202ac1cc818f23823cb43ff9245241a09148aa418f800a0584247859f031e246c14087d5260a211426c88bb2b4e07d4af188c8831f000400680ab000a0e64247859f1e061ffc8dd818f06420a3a0b2c00d02c9074e0e9800d000a093c0028001001a096c723875084b7001412681d3001a02ac1cc824f8b3e4fdc62e87af0d69074e0a7824d049e003400081d3055a48020e9c24d049e096c0c4c005015e00cc006800103a6246c14093f10faa1f649829147108a22b41398189094e5d3478e4137801a04da12dc005015e096a126c00d0499053e006814e855b00340028001091e5dc43ff90b315de4832147c27f28e2246a13fc00d00022bbc8424273a36a5d0c8fe425b801a0014000980509b24c141409164849f00142cf823e848b093c4279412847f003413941f583ea3bba11dc23b12450036349800c825b240409689b30a1a23e2096c12d0a0e242a11dc9290a02247a0e8d325293106ee94f8940801b001499a800c82f35d04933966082ef5efc1bc848a801b05e434b918702f246140bc81bb001a1a7c0a0915c801b00340bc8177000a631477641bb82f23e120d7c69b1f1d05f65258a510a0e14042868a4714925dec4f4417b8d7e344a0bcc00d02ee4cfc002400d801a463c34b84ab02f200340bb800502fa1a7c0bd9911035e39bc73591bd31fa5cd20d7d735109e1f4c9d991b282f705ec57790ac82f75cd4577884f21061f4c9d94179801a05dc0bc8f2308c21a6c34b920f2da6481a0bcc00d02ee0744779400d8d2e05f434f800d22be05e40a0918c82f300347778177091a12c40be869f001a457c14080050d3606bc07a817b231900360be800d16ce05dc34f817d001a12c40028179037606bc77841bb800a08ec778417982ee1a7c0be800d0962001411f81af02f23b74c2596ca82f300140bc84b103ea06be246803d08c206ec53f81af02264ccc042801300b609ac2458351302237aa11fc00d02ee05f424682810d3603d411f8eed02f7012465d846102f6297c5598ab104160a3a11fc4b1000a06ec0bc81f595de3ae20bcc4b1037661c46838178801b05f434f817703ea001403a800d1c2a46c40bc86f0801b1234002800d0b3e1a6c8b398f704231c342c48ad4801b0034015912715de5cd444c907d108e04243eb93d5042507d600280750d36459c2c481f51a1622dc75d8efb02f312c42cf817883eb001434d84b108c21e6c0dd96d12e4e2d2c48841d18f365c9c230947a82fb1a5c0be8f86837711849a3417d82ee00140be81bb1f0a05dc258869f000a167c34d81d10262506495281f50b120844c58826d14950846055804924f61734aff93d915de34aa0facaef1ea9074600280751a6e459c0bc8589116e3d220ddc4b1000a3a5c67e8cfb0b3e05e45778e8a82fb12c4230879b0d365b449a38fb91f661c34b93891082f3125404995a70222190420b417782ee45f40bb817903761a7c34b817d22b506ee0bb91770d3e00140e8869b091e22540dd801302c2044c53c93a111d21b9c1ab832c83a31a5c0bb917d0d3e05e40bb81d103ea3c348d3814123bd07d60fa91a91e1e504c8a793ae83eb07d47758141234907d68bd81f51e1a05048d341f5a2f6119c34d80050b3e09140fa91672e723c520fac58927c907460bb81d1000a4754a098aef109e42443f58b8f2ac90746002859f0d36058408980390bde16040ed81730346477c8f2870d2db62b2a0d1c979282505f6775814122f505e67c1817782ee01340d1817902fa07443ff8211000207ac12781f51086213c124823f282a23bc26e84a70b8211720e8c177034607440be4211855a1f2cb39914483eb093c421802f009a01a4a8d87cb027a1f5c12d92dc82fb05e4055817703460e640be87ff236505f6055839927e21ffc0be81f5224d05f6421925f0d2e46c20bcc177034605f40e88179042205e413f9245229509fe01784ab04fe1f8c3f2883b115a2124ba6941484ff58f4b97817325f649148324179805e001413f8179178a093c0af884304b509fe002859f091e1a5c13f41d1805e0a04b37930511921f5427f88452c7d05f6055839900c600140e891b32372129c5c4817d2255074600293f103a244a43119735224e211c2cf848f31a107460e881f5109e5cd48d741d1800a167c24781d11086497c34b8c82855b1f5c31792dc849f1f7c4ec824e84ff00bc002804502c2093c421941509b2152428e825b1192042407380e9018261aa12dc2750f7a2f12127c02f0fbe1f4c96e9609284209d43998bc483eb00bc02687df0fa64b7410995d3284201a413a813d0e650746017804d0fbe1f4c96e8213284201a413a81670e65068e0bb81a303ea07447da81d10c5a1a5c7d941d1891e00bc002983503a107d60bb81a3096200147c5924f049e34c46978f7515de3dcc7a2806f8b3e123c037938303e9093e0d1817704b6)))) (q (q (ReplayFast.packedGroup 6 0x480b449980023fc224ac001207912260008fe88903000481a446f800240ca234c00120351176000900888970004809444980023f8a223c001203d10fe0008fea887b0004808441b8002410220cc0011d59104e000902c87d7000481b43e58002410a1f1c001208d0f7600090188777000475243b58002412a1d8c0011d5d0ea6000904c87430004817438980023fb21bcc00120090dce000900286e300047f0436f8002401a1a6c0011ff90cc6000904e865b000480a432180023ad218fc00120550c760008ffe861f00046b2430580023552181c0011ab50b7612182dc85fb177c22584d485e30c744d042e585ca2c0461d850b185d0b961728aff0a0a30d2172c4ff09fa2c12170c33d06720cd4194955707410b1e2c596a6857f0a945d242b39926325c27e84ff193e5a7c58342b194a20b4c53542ad95362a9427e8a9c846f005400480e481930a04064406183a608dca34806082b31d34237406180020ab48b382b300c21ab48104061800201840ac8f39000217f480f86730d4e408c27885ed256e0ac45b042b380020ab48b3901f09523f4404685190d5a408435382b320450ad695b925a856718ccbe842ad8002407c2c48765095213c415692fb1fa2023428c856110ca219c42494d120421a8caba9022855b000480f84f10eca1dec33990012a7a32ca11bc48f00ae12cc954968d28d24d1caf58173055616748b38237067a383432482e5022221ac318849883a700640e9915c846f01d4c0b41d39dda00044cd40cb90ca2214172937903a5025e2638cb280e3154c2c584f12a7a5c1200cceed012e006403b8057012201c401d82cb0ce612ccb4698a910e6555c160808100fa0cec193823108c21c9c48180cb043a57d42db8f8527ae45da038c001201e0ab403880570c8e0b2c33984b32d1a62a4160833b046e208c21c96750bda25b456d42ad80ae19cc2328873051e4d5c88b863307d65b2c3ee8881261a45da147c465007a1e4c65d4071800240e4038911b2f5a475a04bceed0032025c8c3807700ae0b2c33984b32d1a62a41608237051e29a42f69184851f199c33982cb2d1a015c25998a9058208dc19388730d4e46142f68a4f15b618144188ae2812f1a8c8c340719ca2208a00cc0191dda01c416980770ce621ccb4686a3230a5fecc8040778002403a00cc0011dda403c00c80718d1e09d4b458f848033006402b8275059619cc259968d315201c4160954513c501c613a89d111a10066339887300ae09d44e884b3315234fcb4692a91a7a0b2c03b8a430d4e234401d8071003201f203bc0570ce65a2c351968d1a7a34fcc548fb304863dcc01d807d2ff617b4551807706b21a9c04b424f849e122a144d7b3251611120d1c5b92b4e5dc426c873708924a2c0d142238446076a13fd85d0bed09ce086872520b5096e31988b0849f2054122857a849b1b342928245128e15ea122c525047f1cac24542098da2191432b41f5a51a068a0f4ce8d074e3d8a0e9c63327f1068e2dc98448193027491395fa809b011c026897080370c1400d80c9291a2a4a0c7c48f0a8d0626319882482cb56bc3dd414f800241220a0c3c12fa502ae0c082b50d5e0524210883303b1021e28c846c80df09f4afc4051896e62fa026c4e3279d00d6258806e8027024c2588051091e148431d848a801b1a4c8be4005959a1a42000c001001a004c01a80870bf60014026802b028202acc5880690f961f5cb65911e8283021c0028013006a17ec0068001015637ec8cb867113da520a002c00d00023bd400980350bf6124400284610f36631408986a72e4e63dc104813793762aaa090d54f0a1d02ae000800d0242459201ac00d000245fc0908035010e0034000918900261244006800502c202acbae864d11d213840ad40ab800a004c248859f029e00ac0b281370f961f8cb0482490d46003400080ab02810596006800104fe46ea0a7c1610a42030c87494d68283482438f94a2826f004c00680010fae106c31b92dc810f00340028001266a3e3201ac00d000200d478e800d000a4cd400080351d3e3c4c0438ee300261aac78196cb0faa2114a0987ff1e4900d6090800502260034000803523b6167c0b08c5d0592076c8f18173034500d601a8121010e004c0068001026e46d48a394bb0d4647f209bc0350072001462e8136806b048401c80050226021c99a8013001a00047db8fad1ef63e6c2cf816118ba0b2401a86a71f8a095c2de84d903d21122043c00d00023bd4009800d0242001435180450002021c09b8e471c8a476c06382c921322bbc8f14137800a044c009800d000200cc8c4859f02c21a9c0ed825702e61364c2d844482431aac0094087800a044c99a8013001a00040558fb71a9a167c0b093f7188e1a9c0ed83bb1f363f341618bbb2a7a3efc2c484f118d5004e0c48013000200348cd4013829e00340028001049a021c09084af0b321ac403a8013026e46d414093af0faa48ac02384890b6e561c234941102e65f8c1448525126d04de0a7972b010d04860a780870bae0934006800100260134358972b026e4ebc3ea88452e6a524c8a6408780260934043800d0002465c006800102824592043c087029e001499f823e810f09340a7800d0002004c09091f7008e0004006802b000a47f4a098aef1132212c85181090d66215ca1680872409) (q (ReplayFast.packedGroup 6 0x63430a816106060fca30ac4af091e146c2b585950d0215ea2d6c03311c1156e24784af0a36156c127456b891e1654257851b049e06142adc24d0412156c2b5931487ef06140c6832c87e7146c25792c10c2909f699f864c830b06340c28693093906163169785031a16b42ca86ab08ba09f41fb81850c0a050c1ee84050a3619cc3b683f312aa1a8c4f086e711f90fce2ca81c72d860fcc3cf88aa8edb612433589128c5b5e140c685ad0b2a1aac22e827d0c59185645d84cb0c2918b6257848f0a36122c18192c106165474ac787930b310fde24784af0f3a0dd41fb96c28c37123c0b08c788b7b0a04bd489dc8af30c84a1d85788ad70cd43b9455b895e134a272ca7d1785137e0b386a8831b06349754497805e519a0c6c07503190ff645e93de831b06342cd84b71b6659a424b876d07fa4c7224bc59b031a5f8cb1a84b7180d1216c588adc85370d5c4e18380844f199cb54404d85361e343c38bfc804b191c24886a30d4e0094775949504da0134af584c90c5a0ec42ad84af04860f8c525404d890a00947758497292a09b4353804d0c5a0ec42ad83210e1a090c2058a512506290a026c4970d26009477586a71d72023ca4a84e5090a123404888b30c7e15ac26f86a700ea089c2058d21009915ae1368e9b1d3e0014b524227897e161ca4a8075044e340402644e5834e26242d24497890a0094775848d0ce257ac2728f011e4e3cbc205870d15324a0c5594485804a3bac2468eb90bae1a8c3568ee11e0219c479784b32bd6102c2c382271d3a0efe35185d70f290e962598091090a1a241228584844f04fc0188279101a027a012c8c3004a1a9c779402587760e9426f8eb9034e12cc0128e9d1e5e125c09f840b29c6283c4cf8a990b6e0efc1e183ef086e0d5c10c40259d72069c34988b3044e102c0128a9906fa10d2113cf2b2e763cc2012c693116612cc0d3840b15320fbc21b834f06b60d5c2b58e9b027e538c5228ab1150e089c012456b892257ac34984b3012232e432c8663091615ac54144df8c5a3bfc78086930f463c0a1d2c49309be57ac1d284e58b3a1a6c2b244df803219c21d2c3a51de5125e793844104da10e4b078ee10b7a2f5a1d2c1a70e520df44cf400f801e0eec35392eb1ddd003e3498565077612cc2a986a70122125c349886f001e348468e81e78b121e92007c3bb0966024434986a311661aac03a859f03ce063c242851f0a3a55341d2800f28aa2d54c02418f89660244185818e83cf024427284df0c3623ac0f3945488d71d9423547e5ab8e642c05d841d02be17c43d785a303c11f8e3a28ae88f5f1074259815f0be20c4c16f81e101d208dc93b926d2c625bf23d5c4b3268d1e963b287908f4722ccb9d43f9ae4a065450b83f9269e218c16047978d5a059233fc2810fae0f7c04f95fb027a567a2b3c33900ba296a2b0d7250e5e285a0ccc1991b2511ae25484f10bda5344426884b111621a42b0856708d605ccac8867e8f2b124cc60803f037264ba3c9c48f0a361644c0d470f8ee60664387479195b2131c55b477187be139cad6476ba94e15823b4cecd26e23c7a2f4c5e9100a16248f98249235d168622f848d0d3603d402484b125d62dc405d85a12f46642c6a88d451a82162438684f1098e33422d0c69f04e1109600b8797086209c49be83bd2a090776ae3816732161074354874531ce1f1a0b2c167091e167c35a88290b4255f4212851f124e1d140b281dc8ebf420c780990d23811d462599635269e5f4c0ee474582ce1c640f092732db258623a0d90d1f75127e6a88d411a8a062467e41039f423a548b88fa515423e72047d23b00321ca41be849f011e12cc0bb87412cc2010cafa80e329be49f4a39872906fa19ac353810283cf005c0f38a5a8e83199c93e473f87fa1c8a31fc4b70c7d02feb7d837b07ee02fa399c62104d91ca694287288e5b12cc61892228e535d5c8b5471dab5e1de4387c3fd269d103e557840f167d1a8652d805d033e1a822b2c1d31e390066349849d03720062161c08f012212b214dcbd10efe2f3a034c6a331610066567933508ba01a40319285003101a614d8565053a16b422e806904820eea034c2c308920eec13a86732d3a112cc7f80690e390b0e33982c305360a7451e870f14e6100c224471f83721172384c82724bd1bfe942807687c7162c2c783e28df312b494284d480d3013c017840326ca01a211fc7250f761cb411f46f38de60432045c4a301151bc627984f90d7e0ca438b46e7ae825c0ca8e434b8ea60d2a12bc4e702c2095a370c28108b91b5619d941e8c371bdc30d46d381222632000c00130611b060008bc08d7b000451a46b780023012357c0012c011a460008d6e8d1f00046b54679800235b233bc0011ae119d60008d628ce30004758466f80023aca336c001207519560008fd48c9b0004818463d8002408a31dc0011fdd18de000901c8c5b0004753462380023572302c0011f9d180e0008fdc8bf700047e845f780023f622f1c0011fad170e00090208b8300046b445b18002409a2d6c00120151666000900c8b2700047fb457f80023aaa2bcc0011d5115ce0008ffa8acb00047fa455b80023a8a2abc0011fe515460008fe48a6300047f3452980023f6a26ac001207112ee000903e895b000479b44ab80024112253c001204912860009050893b) (ReplayFast.packedGroup 6 0xeea012d8a90e4e488a007c4b3058a629c0c081490cfa642a003ceed030a02840038ec91dde003c77581310cf6000c75c400f85920094773827d001e0dec77b8185000e3b240508eef091e0b742598b5f2c363ae43ee81112f422204318930d1da9001e048827d001e0dec25980a1091e001cae3872300ea167cc0280bb0d2e1eacc75818505ba341c77b85f10f620772007c00704fa003c04e83f31d910276247827d29da061416e867b1d7202743ed9321060602847778b7b1dd10fce05d84b30d36123c048859f2b8e0584c0280750a9e1d6435c86f51681001e0078ef31dea5ec40038185091e0b7404484b304fa02840128eef1dce12a4b958eeb0b5a0fcc2df8ed5008a0f3475c85192fde52843ea8737013e57c409e85ff1d910fce0c282dd1b49001ebd8818505ba3bd477883f301423bbc0c2848f05ba12cc13e935f000e16dc75c8c1b29e50fce2ac8eea857f167c259934f04a61d44c4e868d02ce0afa0a6c18102990f36b15897a8763123422f972286f71674b0b4335a82a20e404482892f8e1cdc6e943218a2e15ba13ec27d09ce3bb213ec18505ba136413e42dd804a003c5618ef2859f09d416786dc85071aec82d40d9832a26aa050c0d901423a42064c5910d5a156a050c02505922b0c16480a10192117c775830312364c143ee84d911020a0c2bf842b0d5a1a5c2bc866e85070284064845f1dd64c1426c82c90b5a0a0c24786d32a3a18c4c3442b584124c52064c0a10d5a0324a34857e81930324247828381421a5c2b240c981421a5c0128ef701923c0c2b280a105920094141809b2b7216b42eb8ed6850716441648633004a1f74440865330ca1cdc22a91588193028434b807501220b2425785650b22146c369824f056a18c406487dd1102194c39b93072a3903260008ec90592003caf8809d1d7204f416e853e81430c8414180c900023b24012869b01423c6419a8eeb091a3bec78f840b0e1a0dec3b492832d310deeb7095ea866b4dcc16443218afe0a0e06480011d921a6c3738335076251a41418320866b032424786d30c82024434d851b0b2212bc00780750d0215ec26983f302da1392064c0c90607009477342dd8592246c77587a90ac903262b282c9091e0b74a8e88bb0e6e04f4064809d0cde1f7436988812f390b7626c930509ce3baa164c00f1de50ad619483350672243c4bb42838b1e322213fcc412e0624ea0c6c73106f500c63598030804b003c1dd80911dda1acc01280318b221a7c2ad40259dde1ac41dd84b30d663bdc2c48ef108d65f7a007c6ab0d2615940078eef0d4e3bdc1418ec91dce03647488d071a0a0eec2598491004a063477540258d4e341c68280d91d220a0c35183bb09660244349803124f601244dc830304fe23aa007c00f1daa036474883bb09220b746828d0705921b4c3558abf004a1d2cac587932b1e3baa012c2831d920b7435586a31de23ba47738403157e051477b8435004a1c3415a42dd820e0b2215ac8e5183d00c676a800f8d46003a012cec91dce0ad4012400f85921a9c3558ee7077612cc1418ec90922003c03a8185060600c432c8ee91a0e1572018c2790062044433d809f0fba262c15a82dc86073b2477384910cba0ad401281110cf50a0e1e683ba801f0eec355818500620c0c775800f1d920a0c0a28ee7013e1f744c5840305bb0b747784303830a0f34764814505060c0a1e6c6930aca1a8c00784670f550c0e5938ef0858b12cc0c0934f04a60fd458c40258d2619741818ef709223b241e6866f1e4a0244259858d09160b1426380250a4216921e6c69306063bdc06c83cd1d321d9424882c3095a12cc4378aa92d9a287a1e6c6930aca0c0c773865d1dee3b241e68275092202743ed932102223ae4a368eee879b3b2425984bf0832163416243038922197416486d307750b263498564858b2a7cb668a14856b102c77b427da60a3baa0d8c72524ad068e04884b3091506365af81c31d71061674880d9a50a3bb200ec247049242ea005c3a1117218a42fa857304862fb2000c18d00160074000859b031a061413e848f01b21bbc35981b108d2068c16284a6834700cc8ac81a3056a050c2fd40d9830a00040c686b301b218f213ec1850002063435986ad0b85061600e933f030a036400e82cb031a0b1413e85fd06060b24338430384fa0b140c280d9003a000424786ef178a06341818eeb0ab219ba181c27d0bfa0b2c16282c9003909f616582c5030a0074000818d0d5a0b241d8418581b200040c6818504fa1ab40a7427d803a4cfc13e42c58d36000213ed3af0fba220406c801d0002123c3778bc50a3606340b0975d3092136439b93052bf60f34237418581b20074000848f0dde2f140c6818526e616640d8d33f003906165e2818d036209f206cc01d135e000200ec18d00ed00060c68077031a0004005d335095900062ca851b031a06141fb83030ad61a7c35886e700161854000816708420f7416289948017165434f84af0606061404a851b05da18b430d8c5500165decb74400b803a002c0b381c501b20a9cb61888f043918b61778595256518562ca86b10dce23c42ca895f0d3e51a458a86150bce2584280930712b9185624784af0b2a146c2a38c2114fa594c62a456b831a0fdc370848f267e5d7426c93050b310c0e257848f0a36122c2b586410b2a))) (q (ReplayFast.packedGroup 6 0x157c2f141a9891e126431d8557087e1294bd686330eca13c41b8876b12d2146482941a585961ad42328927091e586c3ee8881155a606c1f18737093257ec31d414981de01dc0a48591095e123c23284c883430b2c1d6821e829300d403b81490b22146c0958033091e053c0ee83b482931a5c22540ef806a01dc095826700660b2c003930525ba13643ea87d9108a22b40778149249e0684110869707110686258800700ee123c2cf81612dd21524c02854f0a3a5cd4000809500ee00d420d830f0cea0c742e386d703e608f41a54149800e5cd411083e5000218ea077c12b000e099c96e87dd11021f5498284db09ba13643e0809d093a05240d0859f02c203bc0d298050e6e57ec347869107ca602c29441a58b3e0b2c24795a709b2101a0d0c033091e10fc31d81ab0c3212a431987d5260a277441584d90e6e4ff48294149893a02740958007006605241f28281275e604c982414980665482095d285095900d60958599006a19b42449335095a0e6419740358b3204ac2fe814900724a1425681a100660e640d480010b3e058408985ef27ee00d408087372e162c4c26c8445108220e43fe8845034a19dc1f280c7295e0dcc1fb923e834b00cc14082ae818f167c9fb81610226076c1f885a90002031c0d288cb0f5a088a080c59f27ee058408981db07e216a40008039091e6014bb8984911ea069423d84870b760cf4060810110fa5ff4a6440358b3e4fdc0b0811303b60fc42d48001250a12b41cc85fd0c7a188c223960d09e220e44228459295e129c02580350d364e840d28223119653220d4d285095a0e6431d8551250a08ea0a4c5990256112400382330bfa00042cf816103520f9411381490661089e0b09335095a08cc31e80ef06e6011433b86790b3e000424782272c364c143ec84d9115a6014b74854906f65b549e3874727b245c4294850909fe07940a188fb16f1089e13a9685178906a699a84ad0002001c92f88430fbe4ebc22381a922ce4dcc10982752d0a0e0a0d4c1610b3e17f43bd81498b020842095c1a7025616640a484ad073218dc31e84750bf6004c3708559094d052638f812b829212b409597430b3105260958149000e0b2c0d385fd092610a4b33968b250a5b0409e831f083216c432a85b90806000c1f5869b035212ec3ae86c10b1e104c6488227194904ae0a48007007219b432692850cda12b4a5d803306e6099c04d93050fba1f6426c898b251223bc2db8305047a2dfc256809b0fb64c843ee882d0cda0b2c8b893d1028a100c183812b07560d9439b8e232a3a14a45bd83e4860b13643368e3306620dec4b5917082930b2c9b687cb0fae10843268149095a0c14b0d4421a6da1f2c41d87d7275e497c2569285063d104e3bd870d0c521d740b54407860a4c121fbc63d04f20dca119c1b904650e0e14082870b250d360ce85fb0aa2111c1c19166865f5d0c31b43058dc20cb2161c30f32420c12133c281065908eeba184ac84670e64256406180c601842534229880e4d82079c5910a3612bc247869b01e506860d0844900b7167c000805b06660ce40b081132742076c1148b31034906860d08333065e0cec19c84d508ca099a0d0c03900b60ccc197833b067212240899477179a18dca5d834c8337106c1c493ef0bed055e0d085508107020c3cd859881431ba438b408381060ce49838461064e104c376822f0466016c199833b01422cc401c819b00fa036c06f80e108fe11dc24382c307ee055cb4a85f316b21b443658c950d4e1dcc26984c70a9a1aac49888290cd610dc8c9860f12c9055e209808308c208bc02d803900fa036c11980df2cce0ce40508b31260e0c9c3768157098e08ea1fbc22f06660cec49788dd16b21ada11dc2c30d2608ec49784d725a207f42dc88dc82af121c23b80db045e131c349854d125e1a7c95d86b711b90286117805b2741020e02d9333045e0fdc02d9355095a08cc59880390106036c06f8421131213640ab80a1027e1812050c551014214c2210c2330912195409f815688271194209441983a61252209c333065e0cec39043f786660c9c197833b0672258c04243f38a62000420943bb8dce4a0cba086f12e06573c2fa968f15ca0eec3c6878719ed0eee5728cdf0f023382181c41b32420e2216ec41b305e0ea204ec09d030b1bfc2564149a50a19b204ec077000e1274000818502920274164c02b0589027631d8575013905261648075030a12743678633095e164428d92c1000e00ac2a983a7058a211c3b881488593061424e85910a36123c003800105ba0b240da859885bb00acba182490cfe14c43e5936a859302542fe86e10d5d0b161d39459044106160c28001000e0b1416486370912135435186ad0bae19b425d834d0dfe102c13d8241095a4e9c96e42c9830a5cac0c28007250a09f2162c6b1089509f625680010712164401582210f961f5c12a84330e6a02620c2c18505961ac435e86f8830b061422541dd8c6616f20c2c4af0002127400386ff095a061423486370aa2068424785910a361ab4127981d09de211c67c4185800e127435181850dfe12b401580010c664ebc14087d913ba22b439b8077091e164428d981b044214c20c2c001000e19b431d864d091e164428d810b0dfe12b4c0e87cb2c39052618e800106e1028630c9304813b1aac2a84007800e) (q (ReplayFast.packedGroup 6 0x162424784b3022218c40dc98eb0d5611ac0058197000e056c7d6810b0b72497c420883f1102215c32785150e6e633a0d4c00b0d6212cc24781110c6206e4c75809303221aac0ed81a903563efa0edd1df036a3eea0d5c00b091e12cc0888631037263ac04981910d56065c00381a915423ea20d4c00b032e001c358802b036a43b4085858f0baa060cac2916d0b062a5c89d415b82b63d9a0c8c00b00ba064405c41a59c0202aa0c9c00b09660adc0c9934e834317742e7826c833725b489996c92289061600584932bea1b7c053401d803a2d220add0f3036a442a0abc0412be9014604980db00a1053e263814f2d2e13ec560414f89fa140455d414989f62bda09dc18d07a504b67ad82491ec504ae08584b4820f002c29381a3032a12dcac48585074a165c3978db080a301440054101ac5224ac7c540ef9b664c5206dc00b1032002c293819501fe48f400580db032a149c09d82bd096e0dd495584c5142d036e0058195096e4d3a063d687001502c6868809d919e3d62049c6b3001601ec25b8195269e0ae43558093098a1582049c00b0026065429380150276017425b81a30e62015498a868881233f1c7be95291f99020ebcc800a80f70b6c005405b80b600bc24785910002146c982981d0f96211c9f390d280ef1644247851b0002006494290d3218a3d64868803303b901ce00580131b66164424784b70a361ab412784e52629015600986cd0411006600c805500b7016c220861280b713dc005405580aa433434f86970d361a4c8c9805b2c5245b48c7918d0e722e6202dc0130016016c25c80b9030e123c34d91932b8e1c8c9a3859f01761a5c6f4807517521f8a02dc00b09724d1c34b84411c1101569428f868033460c00090ca80270244005c0130d4601dc0098019095a124403a86930d4e002c2cf8591097e0f7402a87050776070c24e85ed0335015600986a70d26002c2cf8591097e0f74263849100aa21bc541865b08c501560098019095a024c4d1870d0335002e00986a70d561a4c03a849100b6002c25781070a361b9c21a92c107ba0154270815b13a623f4245405580261a9c349800b28d212bc28d92c100b61aac08384350dce0154a8e866b061604b403d81a102ad002e02a808300e6004c3538491013a132400585e7018d01ce009849109f21344b938a772d01002e0098491013a13240418055016201ec039800b0a9a036c2a3400b8016004c353869300b61aac1ee8019095a015408786c903361c3424e85ed007201d424884870a3a147c437834d305e228418e830f087e59fc06683e304723372058c00b00261a9c349805b07ba020c00c84ad16261364a0a88391086211442987df016214840cd81a50e1a5b6c22c40b180260064256849113b2153204ec08300aa004c353849108f612f42a685472da2036cb938b088107016c00986a70d561d5421a97030d264bc457483dc80b7015401c80130d4e1aac00081610226016c9fb81010eaa088c4d6834f3021015600986a70d26124404e849d010602c423d848709a221bc02a82dc8163004c349809d003212b424e808302c2002c00386a709222244c24981d2e4e4bc442383a705b9020e005844108ce001c0098019095a1244493981d108e0e9c181400b8026124405880750d26002c64d933128322624273947d000e02742e498ed098e2fc42a380ef27b1002e00986a70d561a4c0588019095a0e842378469090217b42ba83bb0e1a001c0418cbd098e002c2c7858907e503be0098019058612b2063c8b92de249ccab540b189aa02c418f400b80261a4c04186ab08d21a9c65a800b19b9020e04185f88163004c3558693003212b40588461000e127401598010c6d02c600986a7092263dc0238693292a114cb4a866700261a9c3558693003212b405884a709420de43868279185502c600986a70d56006425685ed245e32f4386916704f20dba030cc252efd01560b0859f0002004c21e86a70bfa160410883dc8027004c0c2807726625cac003802b00c2027424e80b100aa0b14181405581620cb402a801300ee4cc4030849d013a001cb958389087e15440c486b30aad02c600980770b3e4a9428b801300ee4cc4030849d065a18cc0c2809d000e5cac044846d2b1a106a030c185002601dc998800700560184058863b324208841f287cb0d3e09543eb863d00de45c2058c01300ee0184b95814f2662001c0c280010d3e0f9431e973528b24eca030c0550d3e117202ac185002601dc9988007275e1f54422972b012a5cd4b9c827d083500d614080b0802701dc0958013006a015435e86b108ca1a5c03040558b32004c03b8035000e1af41cc8055018e111c34b809c818f64842a84055873218f400084470b3e001c0198089091e013cb9a84a309e2519c42384d90fae20ecb6a88ef0bf6021c32592dc802716641658077006a03bc009859f02c23174089805b27ee170408080c729925c3c11b93a0802700d403b814900aa004c095869b0d2e0e2420d83a916be17da02ac14901de00d402a8076834b126430188f30955067606b80df0a91015609582670066022424780550b3a1ab40a7841b076a246c31984a90faa2774bf7881d0e6e17dc28b938c80ab0b2c35a84650072022424781a50b0e12fc0d49305133e233426c816d10de01542f78a0f0f220674555813f1456) (ReplayFast.packedGroup 6 0x65c911934f02e6254cc9486b132663824055cb090b0e04c405591028263002c0cb987d000d018635986b100c20614098815b23f50616901815b8b3e056a098c061000204c42c3858923ea056e0b095e682631c34030869f0d660c940008777026211048c3800b00261a7c359832500021ddc21386b109660234049848f0b3e1eac704922305c6063413f84df16ea45c44728143100a087c34c413180021acc34f8093214242cc85a90a90207167c961406180161ac43598197000e024c0309053216a42b4085858f0e1a060c1b0969880c31ac4359800b032e001c04690d1232a04fc03094e3020644742db93f522e1040e005808d032e001c868919d2caa042c2c782288157002c0498197000e481c854814b229e5954046c1b9011a1aac7c5408d801602ac0cb80010d3e023435884b3071e17e40dc86b304ba1ddc081807504ce51ac21381310b3e3ec400580ab011a1acc081819700021a7c35884b3071e17e40dc825d0eee01d4133946b084e04c42cf8fb700161acc081815b032e06220adc00b01561acc08181b90d3e1ac40008093032e001c7e287411e9d04c600584b316e204c47e2982f1f7504c6005848d0966191c003870d02b63efc09881a90bda096c7ba878701ea329a0adc00b16e2162456c84f1192e204c3c0970315ad040e00580ab03721a7c259838f0d6217e40008b711f9a3f04bea8fc6811b002c05584b30d620234249818503b6072411d84c8811b002c08180ab0d3e0fa415586b10d6600040cb80070356064c0ad808d24be210441c888b044e63847df408d811a3f14bb08fba8207002c055825d0d621acc323869f00ea0004259838f032e001c911801500120174119828b04fa0bb4912826703ea51ac12c8223050a05d4081428b801612cc9a786b10d6602ac12e869f00ea00041c78197084e071ca35818504cd09f61798275037207d6005823301561ac435986470d3e065c003828b04fa4994081815b0016065c00380ab0d3e0004358873903ea3e3431997b3044e21ea145c0ab0b3e09f605586b10d661a7c00081b51f6505ae0b58785192108ce00584b3269e488c055800104ba1a7c35987770d6201d41c78197000e07340e281cb030a099ca3583611c124d1c55b8233084616243bf81f484cf127c6a6425d801612cc614423b851a002a108c6c30d8a1b1c296821084730234043415b82b63f1a0facfa91f7e07d47dd41938016024c0cb80071ea63d3c31994248157004c005825d0d621a7c11d80ab091e1acc259819310de06e40498197000e08e40c48f5330fe3d9a0c4c189000d097611d869f0d621acc0dc80931eaa3f347b497631f8d08ee00581b903261a7c7df86330d623eec35991931ec202ac24786470966024c0cb8007116604c47ba8aa10bda50947d482ab01ea4d3cc94939d02162c7a113c00b0126065c0038227300606247a942399f763f140f38fc6844f3eecc018f4e8327004c05585910d661a7c323855a8157002c00984b3044e06646d9869f0d621acc03a81b9071e024c0cb800704663d7c7db8fb31a7e18cca958aa1067e50947b98fa705560964246819301ea0bcc386858f05164ba418a818d1f3e05c4055816a84671acc7dc422780161a7c35886b30372024c0cb80071f663ec41138f551f9a023428c958c844f002c0dc8197000e06247db42239eea3dec88d81891ef9087e009800b09661c9429c87590506068a108c64503450826194951483e7004c3bc872b136d070e24d81c2837b64540de41dd93ca27ec0db89f2836b002c0cb800703ba07cc0da8aa11f6d06ae7d58fa903563eba0f9d1d50312476a0adc15b1f5d064e177819283bb47740da8fb883b7002c25980b9269e00241719224835706247d64193801612cc1c782e92e124e14911415b95423f320a5c3a72419024e359809282633efc12e8fba81570dfc1ce83a3072231ca049c69f0262064c04987770d56052c05586b90d861d5c0ad8e4f001612cc5b886b10356076a0adc00b096606049a782e90e0a2722055c00b096601d40c9809316e2052c09886b10eee056c0d580ab03b7025c86941ab801616240cb8007034e042c2d281ab0e1a022a0d5c1a7001612cc5b88197000e60bc0dc81aa834b550c58d415b812604c48c1414b8016024c8c981310d621aac259838f0bf22dc4902815b0296069c0dc81da8297002c8c990ff029606047e58fc7269e0aac462415b801604c40498197000e056c87f800b00ea06920add921232504c600586b1012612cc1c78197000e63ac24781b9022216bc0ad919302623f34c90910e8263002c0499193037263ac35884b3032e001c5b881db0262119c2789921299a44220edcfc71ed213c42f694cd098e54fa0adc13102b5025e3b284f1012e60ba0d5d2091f8a648488341a984ba17b40d48f748117013c04541a981ea32f42638cdc82b7002c35884b3037263ac0c980930eee1aac0cb800702b659648be802f035206ac7de846b1f9106ae0058197000e06ac9069921221506ae0058197000e06ac1629102835759643d241a9a4261e94903415b80161ac425981b90126065c0d4815b03563f143b28b7108ce317a0d5c589036a1e948f4415b801606a42c486b10966123c0888631037263ac0c886ab032e001c0d5802b036a079c0ad810b0baa56140c191c7227e160c54b41ab8016))))) (q (q (q (ReplayFast.packedGroup 6 0x77c0c0818d0e020a8c3f0417180620a8c585413580620c9c19984368163004c005804301aa1a5c05b8cbb091a12cc34d869316e250649af84eb31ee04340c480b101f2613c09a40b18026002c01881890d264d7c275810d31ee001c0b88177047a06141c580dd07de10dc1a7858f0162007441096cd127906160189167049247fa0bbc00b16e2002c018810b02ee0e2c0c283ef086e0d5c286850317d50626009800b123a1cfc9a74185801600c41c5840f07de5ad20bbc03122ce47fc7b49739221905c60058b710179052e15186dd161502f64ff89fb0a0227e2021c00b016e12340219661287201d4a27814b0a6e556c2a080bd067a0cdc0cf414b8062002ca1c80d50d3649f4a2796cd2cc202dcb93921f0bce235c14981358716464c16390fe822b00c4136929f1386581205bc0b701ab123402384c708a502de246935f00261a6c05b8075135102de00580130062527c227869701b6000424684b32e8213ac05b808f2bea49f4352810d01c65b3446b8177072502de0098031001632ec34b949f089e13ac2719741091a24d400084b301aa04d421a8a85309e1a4c08680b7022a3ee40c2803102e25d9c002411584ea052a05bc0010d26036c65d8007022a056c05b90fe822b00c465d8001026a2a14c27843501aa04540c2d6cd077a24f415141158062002c009848d096632ec34b949f089e13ac0868001026a10d406a84e32e82136449a8007029604540b89767316105c65d88bb90f122eda0a5c0010062002c25983ef086e0cac10d86dc826b004c005869709d65d0424684b3026a1a4c086814b02b60e2c340868b0ede14ac9a7415b80621d848b3414b9f721a5ca4f844f01aa00040a5413581aa32ec34b949f089e136400081351f72052e7af8cbb000e163c0858fb300625d0465d870d17de336458e80050c0263bc0dd98b5034904d601880db0002001c09a9167016e05a488440b78056540405b809e826b045401880db0002052c87c81350d2643ea0a5c40b02964b442c782491795052ec5b812b82561f6a08ac03101b6000421d98b70fb221548d890d90216145206ac00b002600c465d80db0d2e527c22784eb09c65d0424689350002001c259823d04da1bf44a880d5027a05c406986930e7604340c6827106460d5c14886d7059e5edcbfe804b25f20e2c1a18fb881ab00c4005800119761a5c23c858312a21bf4136848d126a61d414886d72f6e08bc4e18237016b002c9649222803b00c400e40af80620a8a049c00b0062004c6ac803d00ae5b7c65d879b067601fc91c81ff01bd00c63558030811b14cc0e28b1280c304540ba4031801600c403a84b3071e097403080010d3e023405780b5012651ac04a815b0d621acc0da91d68127002c04680890126065c0038e3b1c8e31846c240b5801600c412e807509660e3c24686b10d6663dc0c2946b0be20ca421380b504b25f9205ac00b0966024c018825d091a01d40008185071e17c4a3584270d661ac4c7b814b0d3e02d400a80c5244606249af80d505ce0d8a0c4c00b254e5e0c29681a2816b004c00584b3006200040a5848d071e024c03a818504ba17c44e6818d28d6109c19486b30d6263dc023869f10de0184046809502ea009c3ae93e3054e1f1c1cd917505360e0450482f301c602d49e784c703bd06160058031091a052c34f8001012608420a5c00b029600c42cf869f04ba01d4259838f02c2579c6fd946a829700c4030814b0016065c00386330b3e1acc358825d00ea0004259838f011a02240c2846d1cbe011c2f88256830b167c608414b801600c42cf808d00c202240cb800718225632098c4f10aaa333a018c0130262052c01890ca829701840a5813100160234319809320a602240cb8007010e43320a5d32d0263052c005808d032e001c015813101261a7c83b414b8d62002c0cb8007011a00ac0498221058a1f2c3eb9153013104c609f952281575684c5b40618d3e002c259838f026201840cb8007015600048f0920d091a1ac435985f90296481c8c9884d0bda1c343e1860b048e452c07a8ae28157002c0cb8007011a00ac05587d50fb221144568221031102ae00580ab032e001c046802b030a5b1c0c4414b8296481a0c9c00b002612cc2c8851b049d06260058197000e442c1d386b12209061642787d321a2002c0cb8007011a00ac11041318d3e002c0558519011a065c00381311cfa39fc35884b32e6a13c4c909213071e212c885885704ba1acca359219084e162442c9677021205cc0ec8161240104c600580ab0a3202340cb800732420bd409886b3221904c6005825d032e001c03a80ab0a320bd4259838f0d663a0c0c2946a8157002c0468093032e001c25980ab16e242a4c90905304ba1a7c35987772166025c85a40ab8016024c35890ad032e001c046802b00021a7c82982c521650186005809300ea0184259838f0d3e02ac6c890a121661acc85a8131215236ccc2f41318016004c25986b3091e02340498197000e154c2c4876509e264845b8886f19a6167c82940ab801612cc1c7806100ea02ac6d98199067e1b1c38384d31ca902ae005869f032e001c0558e651cfe146417a86b31d0502ae00584b3071e01d40308131056e0cfc02e80b902e603e4a358b710d3e11040cb86b13266119c0554131801612cc5b8807500c21a7c1c784410126) (q (ReplayFast.packedGroup 6 0x42140a18c688263002c01886470056022400885b7091a18cc0da81310f56167c0b298eb089a456495b865111061f7c04f813d0286152484085172b1904c60058031000212cc0da8b71008602240dc85a3236246bcbf3825b026206ca0dcc0310c8e1ad20dac00b0062000424684b308be1ab43d5916703122dc404b91ae834b00c416491b4825b00c40964197806243747b193df0c32520208ac4ff17cd038eb9a83a71f7d038600986f281ab13c48c940b1806210d44a58058809b002c11b80e52f7a02e2008c0d50021010e459800a8023002c01880431976001c24695eb08be004438289510162013407098b102f903860188e151c3e36eca958e18809b002c01880b1091a57ac22f8cbb0022254438380431166001c047804d1c2a387cb1180e28163002c018848d2bd6117c65d801112a21c1c382833b066e12cc021804901621dec35a8a5b02e210940da40b18062002c246839f2bd6117c65d801112a21c1438580431166001c05891671c2a387c35385ed1c3218cca1282ab2446541407081ec816300c4005848d2bd6117c65d801112a21c1402188b3000e02c4124841081c71c2c0d585ed17da14045f440b18062002c246839f009257ac22f8cbb002225442598043000e39ec73b86a71ce202c46a2943901c60482058c7070e0a1c2c0448197275e0c842bd401180161234af5845f008612cc65d80b1011e1a9c0dc81a5009a00448cc800b006212cc021848d016232ecaf5845f011e1a9c0dc81a5009a05345ad80491166001c12484110dfa02dc08a89c3084a5724335829906ea0e4a026c00b00621a9c459800704da62c402681bb1496295420896f125061c44b818a3f14861b64529830d072e1f120ddcfc7242e292c0be83fd0a065d0493984fb15e901360058031000e62c413686a7116606ec00081c92236013463a8f62837700c40058007316209b435388b3037607265258a5508221e1c3bf92832e062f3a0ddc00b09662dc4c5886a7223601347e280971f7501360cc8a4b02fa19ac941804c834b002c01884b3091a010caf580b10d4e06e422f8cbb22ce00440d291bf03762dc404b91b68377002c0189167000e00046d990dd0216163c4fd879124e6613c17b41b98026002c437824d0e1d0046009800b006202c424695eb08be010c259839f0d4e2d6c0248cbb0372048449f8171002219ac02f838b07de10920b8c00b006205c20dcc00b006212cc021848d0162053435395eb08be2d6c0248cbb0dfa02dc08a89c3084a57240dac66b07150696005848d01621a9c04795eb08be010c65d81a9034906ae11283a68353004c005803122ce001c2598005048e44b4164801d000221bc5b8809707cd069624681a502ea4d7a0d2c00b00621234af5845f197609b425980b10d4e010c45981a50bce10420d2c00b006209b422b800914b60c9c418926e833309e451d4177806262c424291bc82eb002c9838db32e4d05260a48af8829714242818be08293052457a40bd8062584a058c047001600c42598043029a1234af5845f197602c435a8457260e02f4150927d0202052c1928375161600c408082a1000e5bc438c87a70e021f820a5c6ed161502f6009800b006212cc021814d091a57ac22b930708be02c405e922314b608c419380270dda034cafa814a8277004c09d40bd801600c400984b300be010c24695eb08be02c40a69307017a0c94160934f0d6a107c3528313054605d43d3813baf0e04ea0bac031029502f601886ed0d4a052a058c00b008612cc02480b1017a0c5c09040258016004c25980248243002c018821d2a0a078c52d40bd801600c4058848d073e0124af5845f008612cc4598075017a053409095f5054a05c64d3937d14b5048600584b3024262a40719504829b002c01885668243002c009833f00be4abc0698726817b002c01880b1008612cc19383250f7e296a058c00b0062004c246839f0092010caf5845f09661ad465d84790dfa253498380b7253e270c138835701620454ae48121269e0a9411f80310016004ca1c848d073e010caf5845f09661ad465d8007140e1eec3b1871d000215dc2458631029a042c05e414da1a622c486741218062002c65d848d2bd6117c37e80b700860b0208ac031001602dc02184b314b502de005805f0456488a058c00b002600c434a8479260e253437e823d0966001c193835706a20d7452d80150096572413a817501620fe40c680b7079e045205bc3d5027a0d0c59a80bc8163002c01884b327aa1a82021c013001600c465d848d096602dc06a8697008602c4ae3869b01761a4c391812104da49fc23c8951253e09c4024839f24f20d5c0c081e101a606340ba801300620d5c38182a507160a6c8ba41218062002c05880750d26010c0b880490242642c0a6831527a10486018848d02e20e7c26c869b01aa1a5c07a8693016e32ec003832b02ee065c8b38e151c1a013c09094ae829b002c0098171009202c4246869b01aa1a5c07a839f00ea1a4cae380b70966642c188841d043a54140a697f703ca02e4911818d038a105c34183d502f603420cbc17d049239c45b38e5e830b00c46eb41778016123406a80b12bd6010c65d85a082e300c434980430dba002c05b80b10966035434b848d0d36010c65d800b16e21a4c0b8800b002600c434995c7000e5bc493992832e06) (ReplayFast.packedGroup 6 0x2c22f805d003a0044933800109662dc4226814e80bb002c0188011003a1a6c30885a3007a001c22f8035000212cc5b8844d0b6e01747cb95fd1f3606ac071405d801600742d1869b002200f422f8007006a017400084b316e211342db82491f8a3eec2789735108e0f7ca7982d3029e200454e40678062459c1248fc680bb007422f803d0195007600e80110b9e175c3ca8031003a117c008861d0bae00f43998697000e00d47ab8f5b1ece00b4120804f17b6017443d887f108a22b467c850500d50176018803d000e00d400e85d71eae3d6c00885cf1eca09ec34b973f1ecd007601e8007006a00442db80d31ec604b400e8f672b6a07a200ec01d007a001c01a80d30d3605fc7af401d8016017401e8007006a034c09684b3013a004400e85dd089a2dc4045809300cd034e018800b091a12cc04e8011003a177c02e844d24fa50e40698b7101de03d45898717064e0c94b6086a081eb002c018803d096663bcb28923b0d4103be0058031002200f49df808b000e123446b869b01ea5b3494282930bd2459c124910881a7002c0098031002200f493e93bf003a1234b5d94390966027403a85dd0b9a177c02e844d000e0934069852300aa1a0434d80f5246a5b341c590d481a700c402986d7011636bc1248da2813b131c02e4093806209d493e809d1ec90076069801c811749bc37585eb0292052c08a8be280a7002c0778b70803b00c401e826d000e0074008805d089a00d47ab8f6300a6131c35386931ed2595c7b3870d17ca120ca9440538062017401e8007006a3d8c7ab826d003a3d9401e8007006a54ac7b3804f00221134263869b1ed2595c386805309062f9202ec047006200f4003803500220174399820b24fa3d6202ec00b0116004402f92cb091a57ac07d809302ba36ac0058013091a12cc00893cf0dee01d40b4848b3212002c018848d0116004402f92cb01f657ac9e785dd0126017498386b50f664a6409b90d282d3002c246808b0022017c96580fb2bd64f3c049815d00ba4c1c03a84cd0602149494c81ef0b4a434c3d98137961a433a049c03d000e00d404940fb801600449e786f7091a57ac01e8007006a03ec0d1852f1ebe034e04787948117002c00893cf0dee1234af584b3017205cc04580fb0346145c2b6852f01a6023ca1c9441025e37aa069c00b007a001c24695eb0b0e00d4b3b8f608117002c9e7808b0022488c343803d000e00d406980939a5a024a069c01324fa50e41018bf48127002c03a803d000e00d47b1812d17b217b47b383771ebd022e0058031002612ccc5480110dee01d401e8007006a12344a880b70e66082c106847904e2083c2e6927d06ae133c06986d703620f6c398829b1eb900f6005805708c200f4040828f012500d6009800b00221234259808b006a00040b4845f0ba6173c35695eb0f56595c0c4810d0b0e2dc409b8aab15662a0c27e8511232505a60318011032e05a42ee98b10195065e005800109662dc40318011091a1eac2cf844d00ea053c065870524ce1bac3d398b12632151a0b4c00b000212cc5b880630022032c12498b10092177c0b4844d032e053c2f581b3157627dc2818ab8836706cc27d84ff13f506ce563850913f1053e0a78ac71572141c565419780c6032c12498b10092131c0b4c00b000212cc5b88011091a57ac9e785870b461364070926703122a0c09b85112415032e0058031000212cc5b880110196291405b8625253e036e09b89f48197002c018800109662dc4008844d019602dc312929f098e2c4a065ca49148e13ec27f84fd149627a452885a324e5019e01880b7277e189494f82e4806b019c0458095002200d42ee98b102d2065a033c0110b9e00d6868808b002216dc01a90d30d2e019c04593af0fb222b4c5893de80cf002c00985d7019600442e685df0092022c9d787d9115a1f5442287dd110218640158095091a05a46d78dad009e5cd403391010212036c49a942f0dae148c32b80c50c620bfc2c88ba6819700442db808b006a1864a4191068117032c09880310d3600048b3808b0b12457a045c00b00621a5c00880bb096600045b8848d0d36062493391672b8e37540d995eb089a2c4c43a81b90e1a022c70685f0837300c40058b130002375470a91b7321613c41ac8813056506ce018800122c200c438681a909e2457a0d4c4c7196105fe009992c826300c486240cb806200442db813121c2032c86e85ed074e21343e18609006243741d3884707be02542db801d0bba437c04e94f2820f1c349f640cb801600c4870802b002216dc24684b308be175c2e790bb21be1ab4143863322ce194443d888307be013c25288450fbe032c22d809f21b613bca348107087504c60058031012a0044098817f08be173c3d591b282ff002c018817f000200442db848d0966010c5b881a90b461a9caf591b9237a1134b9a84f1035717b44268ccf198a1f0c28393ec8353002c018800109662dc40bf8063002212348b381b3236e46e438685dd035206aa0d9c00b006212cc000818922ce002c0188589096660bc235859f236105fe00580310002018c00884b3238246ec2ee81a10b9e1a9c89691bf16e2499c0bf91668263002c01881310366117c3d591b4836704c4018800123765cd442387d7005606cc8da41b582be58820d9c00b0062191c0b298eb22b2))) (q (ReplayFast.packedGroup 6 0x2aa102c0110bba011c00e8005034e00f401698ef04760cc4195832306a60c7c0ca82168343004403584e7008e00140d3803d091a00b400b82052cba0f34c9480b8818f01ac273804700220674063830d264a0814b2e40c780d60044246802d0202076c2d580c70b2205fc126869b0c890676008848d005a04040ed85ab018e139c00e8b6d2a76547427941018a361342063c4e7002200b4173951d068501ae00881010bba001401e80070056025400e81a70b6e067488d8279021601ac0378b932396548496880c723e5067600881010bba001401e8007005660040ce91471b863714171992122850676002803d000e00ac9c087cb0fae60040238101034e2e4c09e98752ae600446f2918305c64622080d187007a001c9d787d9115a4dac002403180620682079c031020101de01880768027004c0ce400f802603ca005c00b0062003a15fc00b00620afa1cbc7af00150e4e01886a100150e46018872d00150e3e0098730831b004c0c643898e1e002a1c1c03123610dfe018875e86f300c452d800a8347068c0054165806205921bbc7e500150dce3d5800a856b004c15a4371806217a205fc0bf0015036606c800a86df00c43cb436d8da6002a0d8c01303610d2e018834a86cb004c31f800a831f063c005434d8026156a064c01301910936009824c848b004c1224273802609ca170c00b00620b8217ec01305f90d0e5b8800a866700c41b6414180620502086c01302190a5e009829681a3004c06841f9802607e2109c03104250cc60098442865f004c29f432d8062315a190c031178d0c7e0098918863b00c4be94315802600c4592431180625322187c01310dd0c3600988fa8617004c43e429580620a52183c8d700150c16c85800a86071924005430180624ada17fc03113210bde018899e85eb00c41db42f3806210ea177c0311111075e01881d685db00c434242e980620f02173c0130cbd0b8e00987a085bf004c2a742dd80621b7216dc03110510b4e009890e859f00c44c142cb806210ba164c03113f90b1e1f7800a858b004c4864235802608d2129c253001502b601880ac858700c444b42c18062234215ec8bf00150aee0098902857310b400542b780260c2a159d89d00150abeb1a800a855300c4c9d42a78062544a152c03122b10a8e0189166854363ac005429f806258a207cc0f900150a6ec54800a853300c41fa4291802623da147d72500150a366d9800a8517004ca4742878f7e002a142d535001509fea35800a84fb4f6c005427b9c12002a138c909001509b600988ea84d7362400541238246002a134c031277d099eaf5800a84bb00c4b6640df8026037a12dc0130e490966009872684af571c00540bb8176002a127c0312711091e41b800a847f254c005423b80624a7a119d26d001508be0188e1a845300c435a4227806241fa02fc05f001508960188f98844700c48d9421f806246e210dc031236d084601891ae841f00c48ae420d80624202105c0311a6d080e0188e1e83ff00c470c41f5806238320f8c0311c1507b60188f9283d300c486c41e5806246ea0edc0130915035e00980d683b300c416041cd806242120e4c0311e9106ee15e800a83730aec00541b3806210d20d5c031086d065e0188430832b00c4152418b80620a7a0c3c0310541060601882a882d300c48ad415d806245820a5c03104d505260188270827700c4134405780ae002a09bc03104d904b60188f6c822b00c489440278026009a07dd34f001502e605c800a81eb488c00540ef832a002a070c181001503560c3800a81a7062c00540cb80623e52059c0311efd02460188f9a80cb00c47cb405d896e002a016c4b3001500761df85d708be017400e89891ee5007602e801d077e001401e8007002216dc120809104f65cac085802d1c661ab47dc402d805a202440587fb00c9024602e83bf0022173c22f89891f69017600e83bf0022173c2eb8005034e00f400385b7005601741d8972b0c5e45147298e550482042c035806f013e169c8b8406b8fba525c3ec4067b242452a02ec03d003a001c9d787d9115a00ac1108004803b0074b958697006b00c48da401d877e00442e785d708be16dc4c4803119563e4a002c01d289e002c01880130966123400e800100ba57ac2d1818901221a5c00880bb16e2571c03596570f5600f400380350166032c00280670bbe043454140b38062002c009826d041a4efc94f82710bbe02cc1ab810d020204ec16782df269e1cc4b7d40cb80022f6c5ef8bd509fa14145e98af301c207345ee8b950efa157c8c940918062004c005806b0966123400e800100ba57ac2d181890022595c3d5803d000e00d435a85d70ba618840868b710122024e018809304823e548b380971f35024e7bd8f75012e3df2048cbdb17be2f745ea877d01a901ae018800b0966123400e800100ba57ac2d181890022595c01e8007006a191c2ee81a10b9e1a4c331806b16e2001c5ed8bdf17ba2f543be850501210176018800b002200f4003803508be0174035801d000212cc5b8844d0126032c7e140938062002c008803d000e00d422f805d00d6007400084b316e2113404980cb83420276263808a8127004401e8007006a117c02e806b003a00042db8fbd2e6a21343e181f11f961a6c5b48fc880d700c400380050bba5ebc7cc405d898e) (q (ReplayFast.packedGroup 6 0x1d40fa821f03ca171408a804500de1364270830b066a1b2c13a8319060101be0b082df300a0fec1a5875880cf013c0248089005e018c25184f10b12025c1bf808728ce333c5f38ccd045e18d437284db10d901960328049009e04c403380a30092123c01795210442089c89a87ca80cf04c4032848f005a01d404185210686019c35381c305720a8c0c4808b012e080a033c083009200bc0339521043e07dc08a406782aa020c024802f2a42088410f87cb0fae20ecb0d8c37042501960f48049005e0194110983f027a091c1794065809200bca90821080ab4004b7f80fa8093000c0b4404782520c0a01ec48f02b100c601682b906f100a61eb83d5062e02ba00ec18d07a900460d3801d035a2a7c00889fa803b28a44f38011858e0d640d54005956e323c0b540038052023c3ca8029091a00b404796bb000a0a5c0014005a50a00a2001c029000a069c246800300aa07bc008803d003a49f41349439008e001c263869b060e05e4151825d06e1000e02a802d0686011c00e8005007a001c0248065007a001c027802924fa09d40478055008e00442db80030062087a001c005007a001c085801d00225a540149439027a011c2c584f10a22000c26c81cd2cca17b4b824065841a61fc10d4049a47600a2018c53b03c900a602a804700620074002803d000e0044246802d00ca032c085858b0a2213640149695012217b4a94812d0092177422882250c66509403882ab01f500a6018804700aa032c002803d000e013c00e8065295e212c43488f30392213c3e9858b0216144426c820b00ea0044246802d273253ac014812d08a2543c0c181d105f9015601e80070062011c02a801d00ca019c04883a7109a1f0c1058075000a00442db848d005a042c0839529054604b42cb85dd00dd0156033804700ea007400281a7007a0044246802d011e49f4a1c828d06661134082809d0d4a01540c39315052e026c2cb824d16721c1417d8b128137023c0d381790546097417f809a813b011c00e838280cf011c00e8067011e50e4055809d02b902ae0b7800e813b011c24680670d360a8c00e8179000a069c93e943904ba023c01686a50f2a0bfc14b809b86420b32033c69b02fe00c40f68047803a00f40038067026e62c404d8047148d026e00e803d000e019cc58813700221134522404789b2007401e800700ce62c409b8005034e00b404e80f90236011c1b0809b279d0276002803d000e0074033813731622bb204dc4c702f9019e002803d000e042c03393c70f92211400885cd0bbe00c40d3848d005a026c91d809d30ee0beca4681db151a030c00380ab318e0e3c321828f01c502aeb289653264a0dd406c409d807a001c002810b0022027431289f513fe11344fb850703050276033803d000e0014085824913d1026e002803d000e042c03393c70f9e4c843e8898b049200442ef801d013a49f4a1c809b04ea09a409e8e3313d24da42f5928502fa462c2cb9182813b001401e80070216019c9e387d10f86092401880110b6e183438681af007a001c002810b278e1f24422804f284e00c47c6409b800a00f4003810b00ce092400e81a70022123493e94392d7609a44f4965105924a141318a4280cf0074033918480df093402a942a80cf007400885dd0b9a177c002803d000e00c4246802d250a139c6a18d45063e4f647d0840300ce3eec2c8817f2a3a093434d81b105c20ad4a4c406782165cd42c5812510963d3c99097b525f500c600e8005007a001c008802b0062019c12498b10bba026c11087cb0fae4ebc03780aa8137004400e8031007a001c03398b10bba0924002802b23f601aea80966e80cf019c27380110062001401e80070056007403540678062001401e800700560074008806700d70a9c2ee95010135019e03a8031000a00f4003802b003a0274033806b02ee07dc110992122361f2c17a87d70856084a04ec005007a001cc90808b805a1b1c38384d303e901ae00885dd007a001c03a800500560254016831f054a05140799752806300f4008809d011601ac0188005000e07c403a81a532420b8c108409d811600c4002803d000e568404dc0070056088c161809a811701ac0188005007a001c008802d26d61f2c3eb808b0bba0272045c4e7003a00f40088137033a022c2ce9267082a0a8a04ec4e700ea069c003809d063e0beca8b409d854a0a7cafc406b803a00c40ae406780221774016819d030100c6002803d000e00ac00e801100d6019c4c484e7018e4dac3e587d700de59bc0558031013902ae00e8005007a001c8b8992104aa481a033c06b000a00f400384e700ce05fc45d842b2b1604f40554067818e01ac2738005007a001c01581a7002200b40d080e7021201b43e587d10fae262c037966f05f661dc0c0917100ce0dec3d48279172638cc09f90b48303139c2e485d90475039e063806b09ce011c008802d267a5e7c0c085c90bb2039c102823ba7b252641364205808e00140d38011005a0cf41958b6301d6005418140e7af3e011c273933d000a069c016828b02da0cf419b80e7033e005405c418180d6011c273933d003a00f40d08137000a069c003802d030205b407380c1802a03041814181812a2f140c0810b15e1068603584e7008e025400281a7007a001c00885dd0342081499e951701565ce478340ab978a) (ReplayFast.packedGroup 6 0xb5c92082ab009603d2049c05b0d46024c001894506e61a4c8fe40938d4600b424886a7031246340f3919880df016c0328f591f0a021c34b80f31f6e3efc251804f005a123c1b9859f0d5a0624351862b0c3e3f341a1858909e22f9c24b809309b201ba079c0030d4603cc150815b1f7a5eb40698f7482b700b4356848f0312056c7e58c631ea903ce3518fb11a7e3ed431980f282b700b41a1809682af154c00c405b80023d6400080650c32016c8654155892219840d14151816e018a064c02d000a034c02380c902a2015c0bb803b05364d64092415180ca15f41f4928f1f1103ce11c800b1e950326000802d0686057400280d3008e1ab402a80c901e63edc7d880971f7103ce96e9305155603cc08cc4f123ed03ce3ec88ad0faa211401793e6819300b400280c881a703cc08c80f301a602941b9859f000a011c0ca812f0c4e29acac19304825f00b413d80f505364d644a2812980760496089807c81e700140798195005a123c000869b031202ec34b837300ea167c472894504f605dc0388181143a0c1428f86b90eb20e2c70040f3814a069c00c86970d360dcc2cf815501e61ae436285e11be216e4c218e0081a70dcc00280d30d2e01d44a280711a6a0c12069c02d091e0464002819507d2167c000804706863e1c15f84f10946034c4ad8c3903e630f42aa881f08da22040bb803b0ca216dc0b74119805a00141b98165019318ac06440f380ea1a5c182808700e10296052807501e605740b280711bbe0c12038c03b00e103ce1b9802d000a021c31586970193187c09040a5800a011c0ca80a4815b1a2c0f940a59f060a8483691690286058450440718232022a002c0050d2e00fc352800500e202b499a802d029a57d424980a50d5a020c0d982ff0192042c2c789f3153e092c1b085431391032600280ad0d5a45d48c5955b0192464c0929078815b4a1499a90ca8123189c0a74071805a015c0bb803702b20a6c34b8041a6b20202002d2850f2a4cd424980030082055c34a80ad01e61a6c4a28267060e161c0388003128a1d740d980910006251400290d481e702b400180f3128a08a424982670f66010c016814d02ae4a7434a8041266a0544060830300be0e4c192824b00c604a465c966d219d04a6aaf98dd01d503ce05680030926251419940ad82ae0104016805702ee0a6c07993350d3602ec94e8041005a015c05c80f702ee000c056869502ae124c0d9875d02520c0c0718285106204bc2b68180825f1c1c1c58e5a825300b402b80b902ee124c097818082474d640e2807c81e70de49ac823101ae01f2071c117011705ac03e4087800625141b9404784ea2b3c09480e305020b74079815b04ea06141618317005a015c05c8123010e05b4045804682b70a0403240e3a30e056c01680f305ba09d4071805702ee0de411597f281c704a401680f300ca466c0c986190002038c8c7805503ce46720c9c1291bea000c177803301e60b7413a816d0f7a210c3ef87d32caa5e0483a804b0115056e09491870d36056c13a82dd0326463c2c4869711ca2b448ca41938006021c34b894528d104a60948f8a828b015c08b8024824701d40b3802d0246167c247805702ba0a6c0b2818d0d520c1201ec03d0289021e247836d000600b402b817702ba00ec14d86830506021c0b7412980060bbc07982dd04ea3e1469a8d33091e04a41b683ed0b5616cc453412982da123c18b8d351a6600b47c3819300ae05dc0a4815901160a6c05c82ab1f12063409488c507a2067c7c6841d0609064e017981f0f79061e1c780be81fb0d8412540f7865203f407b82c500fa07ec18a4181834600c4341822882ff02dc1bc40a1832202ec19f407380063e0a02ec0a10dda5472009cf850026003ea348003001e251435180728027146c02e805702ee123c2c8828d0536027401c817f022e004c010825882ff05dc247836d0d06015c02e829b00724d6403e40bd82fe011405e417f81d2039453886f705e202f60ca80bd141105f61ac824a824301140448171040204820bcc327064a07620aec03b02ba05640404177805a015c119416fa6b205c20a4c057007202e4119813b81022494003406380c6052209bc063027501fe0318136800f01fc00340818102001a03ec07d000d0216042800682330464003410f821e001a08bc117000d05ae12f800682d30944003415d84c2001a03cc079000d056623280068227044c0034037806e001a01cc039000d00ee01d800680af015c00340b1834e02c20a7c4c7029d05563138744828b16441a6400f8522003a046c537011904b623e8272823706640324115845a00d2083c48f065d041638480648183030c060408381060c3a05ac6170169039e247819281c71a9c1b740d980ba0932065ca370091031e13b80488167256402440ad84de02b2055d57100c9028e2478c7880ff015c03f408180ae020203ec05700f9027602e92c0813709240324091834e0bda047c3570355022e0228b82811301140b8821d062e0652043c5ab0bc1020e122838880cb01941074071ade25d0493996572e26259c075406580ca4a14059406781c22c42032c20f00ca0dcc150859f091e0004024802f00c600b4220834308ce1ab435186970c2e18ac30f82a3031201c404b8067039901c61b9861f0c561a8c0b0859f091e000404a802d0092)))) (q (q (ReplayFast.packedGroup 6 0x21e003848f014e02340438097062602b451d80b7062e04da056c00700f22cd40568091062e001c0328003005a01e485f98b100b6035435684d929360d0c17240ad80ca07ac120811b016e0d4409b4097800e01e424780a7011a2cd4032808706fa00b452c80ad012e07ac120811b016e00dc09b807f14ba0f6c192835f0bfa29ac1a3850d0f0a299453785910f3102b6247859d0e9a099c53283db0e3202962868a6a812f02340438a09012229641be83450612205c3f88147023a025c1ed8753014a1c54535850d14ca1ed45a840a5805a01e40528a3b06be29ac282850d14c629942c882090565029611e836314be189c3884097805a01e4047835b14d61434282850b14ca298c530859109ea0aca048c10b000d02364f580878086011a03cc043000601e400c80a480f30064001804322fa010c0029627000e01e4043800706e6014c7d680011f52123c01686ad0686062404b8fae80f3001c0328001275e1f743ea87d91316211445680f304825cd489d40538d2e2512003c039000e000402b8053005a123c2cf817701720a6ca9e80ad00f2024403e80b701ce03c40f087bb011a0602078c0430006001c048807d016e006402980a50621039e04880070002014c2478057005a02e4a9e859f00f22c4c03e80b702ee14d42a287ad03010246089800680f3001c02b802d0172167c02980d300f25b640e2854a80f3001c029805d0d360dcc0bb807d06be040cbec405da4e65c4c03e4007800e014e02b802d00ea056434b837906760522003c057005a05dc247805d01f2001c133809100f2014c06dc379072203261188ade80bb0174003c59d0b22015c016829b017205dc2478043098e001c1148683022101760bb8057005a0a6c05c848f00860014133805306860174057803b01ee01f4048935880bb011c53289eb0a06298a029c48f005a010c023800506da1a0cac98179007a014c02e81951615022e30c8f58810b00ec0454043810a000c35189450d4e00b4064869300ea51a41a1814d0086036c19581c30411036e418824b01b5010e00186a3010a2514016946906862aac24d86a70d26020c55b8043055e03ec05c8a2b03b20c740bc80170abe0cdc54c883102b61ee48c940c9819202160428057005a0a6c0bb869326b202d2042c0570d2601d424d80e70eaa00b43538379010a0cec332811081cf039c01680f081cf015c35380858d2600b405c83910202039a003d1490412001c042803b2fb10406016870b0ae2040402984cb031d0276351809d02ed03661ad808e813b05e4418406380be015cae4937d06a2018a03bc48f024604541b6851b013a055c03b80d90d4e063c0ba88148247164408ac0192199035600c806f0c320452069c7a72e0502462478003005a251413d81770d0607e40888302811f0b1c0d54037858e023a00cc0030126167c1b9809100ae056401680b901aa00dc089803902c2303c0f0871900fa02dc188807505360d5c13f8123047a10040bb82ab034e000459e84d9008e0de4069869b003207fc741850f05aa203c430412381a639c2081c159000604ba01bc02d0122015c14d81770d264d6401b40b58072049201bc0910252024c1b9809100ae02d42cf8693005a0de419d81770462056c353815902f220c4247829b0542063400080ad006e048c1c5962522ea0e04a598161020500de04983730122015c05a859f0d2600b41bc833b02ee08c401b848f00ea199c0c5945502ce0c2c31c415b80ea00b43a7865b0cc616d415b4123805a015c05c81cb023300e403e409181260244064c6a3010d02460d3800500de011c04840938192024c35186930232074c8fe41198192024c0008057057a1a8c01686a70d2600dc1a180b902e6074c8fb90a31f6e481408c85190b12128c386856310ca219c01c81131076215403e941510b249fc26c81a910e9024e06481a700ca4cd4049806f297617f4016849100021a9c0c4807502d61c3409187050d265d04418927f24ce0c9c192815b228e079c8a1416b8d4e462a091c003128a2aca064c0c9230d00de016805701720a6c0bb8037024657d20a1c64700090456982806e8193191c0d380c9022a001403741158192019414080908193191c000802d00ae074c05c82bd02e605940ac80c902d60454023838d00ea000c8378de502860ddc8b54115a82a20fc42b883910a621143f680950c8e47dc85191fd0232045428c8b9d0a1e128ca57856902861d9c987416b8c8e00147c240c9a66a3e140b581d300ae00b40b28113007201f405b93350536191c03a8e59022a032413f416b82ca191c03a80471bca0c14064c0710191059601c8113000d032606484d90c8e000c0ac819b08e204f4081c039022601f407480b706a2052a064c00125ba4fc43ea97cf228502460d380652c361f6445687dd13164c1426c809501e6026c04980c90206000401681950686024452f4103834e0194b0d87d9115a1f744c580f30136032404a8093000606544a28a5e8193069c032961b0fb222b43ee898b01e608f43e085b7260a136404a8093019226f4c5840c980ca586c3ec88ad0fba262c0798241047a1f042db930509b2000c34b86ad02060324032961b0fb222b43ee898b01e609043ea8845260a00bcb9a800127ce4532081c02d000201540af83fb22ae45548a581032289056e2f8887681e7) (q (ReplayFast.packedGroup 6 0x226016805701721dec044856d02aa001c03a802d011a0524260812d0345023600386b90d861d5a044c075005a1dec335822902b205249628266805300a4003877b0b4a000c0168ae900ee1ba4476949b081a0f3c1dc832901d208dc181955909d9021e02b8039004e08c41bc4029800e00b4060877b0006062402a881b010611cc2489691005202bc1e48045010e1dd493b80eb22921a2c07d408787fe06ec07d405380a605da041d6f9168603ea03bc07715522a9c3bf8a9e80ef01dc575878d15b101de3c0878715ad00c6007802d0ef6097416381b3011e00dc16783c506b60d6403b80310106001c3bd85a5023201941b480dd0482163c8604083805a0304b024079853a0012018c0070ef6003c12e802d006e06cc1e2808f06b60d6403b8a39048e0b1c167813500061a9411b80e909b204641b4809b25a2020c53880e50dee0bc401880dd05f21a8c03c930503f9020e003877b001e0974123802d006e06cc1e2808f06b60d6403b8a390d4a0464032836901364b4416382cf046e03d4155800301d2325426c81350802011401880dd0d460b64a23880905f220ec03c941503f901e600387b6806300b405c856d006202ba03bc02d011e0d6416382cf04ba001c001823701d203d493b98da80a700b43bd868b00a900f60038b8d1f4d003e0298a6f001e29743c3803d14c9003e0298a6f001e00b43bd808f06b6297c5358783098e2992029c02d0ef6014c037c0430311014e2618a5e808700b4041876f05a61a2c2bb80fa801f001c03a8003005a1dec00080930092003c5378707103601540c48257060a1244ade8a6d0c0e10741e98a5d06a20d543c582b0801f001c049800100061d8c01e800f23aa1a5c3b291da807b131c52f402381c22b4c13580e108f602e200fc32b066e06aa00ec3c70365003e5328a6f0f061e1c3bf8a6b14ba1f345364007803e0074003800f027a008c942802f044254843e587d72ba6004c7c34023801e05b400e800700460124007813d00064a140098f9d1f52100c99c97cf0fe9008e00e8007001e04f40018043012a00ac00f85e52ea5007e0b6800e803b01e400e80032191007603c8007005e003c09e92851eb2026403b87d5108a5cd40034011830e0f62007c48f005a01e40038043002203e4942824b064e0c941ae801d003e003c023897b141228ec1c9809b0d2e1cd200fc01d0022001c03c802d01f2092c1ae8353064a0c9c0be83d1000e0194247802d0086011c0c68a5d147604441688a570d060a6200ec011000e01e401680f904960d4c192832b02fa4a14021801f015e1a740228023003a22ec06080ec803b123c03a802d09d24d440ed81110a6a0072011c00700f200b407c824b06ba0c94193832b091e010c0ec8379050e03ec01e9149022216ac4e5401fa50a010c0ca40118022001c085806f005a01e40219285015e065400f867327aa0c5c11b960501ea0a6c1c8802126b251a405180890c3e0b6a00fc043250a01bc0ca80af00f23d6413a8baf00864a140378195015e01d4001802d00f243cc6d383172a2e1a74b0284e926a207e4060401180de09d42478003005a01e400380430022021c39b825b003e27bc1e582070dea27a43ac809b0b3a1ab434d87a721de44144fd910713fe00bc2838288803f021c4f2806f00f2007c1ca802313e5007e043801100de010c046801f020e45d48b685890305007e04885fd011a0f144f989f5003e189c4ff401f93ea001c032800300f2010c0c180530f1e141c88790f5221a007c4084091811a01e4b8189ff0122000c00389f500a60b6a048d1750e1a439a046c00300f2001c02186ad0e9a45c4871810521cd021e4f2806f091e000c0038a010146021c4f783a3011a1674356894504cd0236247802d00f2001c0c48a03012227cc04681b281231c6c1a087810dc5021e0518a0100222794037848f005a01e4048808706fa0e740d989f28123028c2478003005a01e42ce86ad0d36099c2a6827b2de2147c14d80b92b5e0b2c3dd40878312526c50189ff0efa1c6c36d91750e7a0ef445489f3106a0d241f0401180de001c032848f005a01e4043809106fa00444fd85910312280c04689f308160294500871b012e0ecca4d89f113fe1b6c1b34097810e123c016801113f616440c48a03012e029603c806f010e024400889fb079614f4074409794021c6c003806500f201bc048808d13e61024205837d0dc627ba046c37d00ca00dc047835b077a0f144f489ff13de280404d82411bdd004603c808701222794037848f005a161c0db81dd0022008c04789bf30320822043c06f091e000c03c859d0d5a1a6c13381dd04f6008c2a689bf0a420e42037c00700ca123c00180790086029c043808d13d617945e2806f002602442ce89fb0b160aa48b6409183660bfc4f9408d810e001c03c8065091e029c0018043166a2f145048091011a296404b86ad036629741ca90e32f2e035204bc00700f2019424780a700862cd45e2808d14b228240488003012e06cc52e839522e2438c9b990e6812f01e42478003005a16741338a6504f602e42868a6b01a615342a589bf0a420824376408d800e01e4032848f014e010c59a8bc5011a16743568a652de20292046c00700f2019424780a700862cd45e28091000600b40d98107293629740c48a6b14de1e1487a850b01a9) (ReplayFast.packedGroup 6 0xc04986a723b2001c00580010006024c35384010b46005c0168011003605cc09e815f0092506c3ee88810faa1fb48bc90912386146409383852bf61a6c8ed401b802e00ac0248095036a077c05c8bc5007a042402588c7013d005e07089d4802b026c35691d68023002c99a80070016024c039400f800e002487f400b800e432a004c77b0016011c349800f013a002c0048015001e00440bb400f8ef6002c0238491001e005c0048015005a019400d80650016005c004801504ea2b3c01a840b0ef6011c248800f26de01da00dc03701b201a41b44015800e000c04980470052058c06391148013002c13a802d0012011c34986a300c603d414d80228023005c005802d0ef6011c2488693001e05e404789c88013002c13a8017005a1dec02384910d26176c2e8800f00360054004821501ea02e41bc8179003a04d417481c7057a004200ec77b0e26007200dc77b0016011c248800f002e1a4c01680b726360de402b815106ae272200ac02d001609d40238693029a1744248877b00360de400a9385259a007c163834f0152065c54a808e803f1dec007801d802e272200dc007005a002c13a80470ef612442e585d10bb6017c19d832703c603d40138713042e006c00e80930ef6002c0238491001e005c13a8693253a000c18b8b53007a0504065832d16510076157833b092201d40168c13148219640ed4017801609d4016801d008e010c02f833b017602dc00b81e300a605c200bc0410ef6010c19392c7002e04d400580470922003c00f8275003a4a7401d806515d2131c9e18f5880a700b4248825b00ea0114b3f826505cd010e0038041005a002c023849104b61dec13a801d25c21a4c03183788083002c3518046803f00cc005801f00ca005c30c80410256574a020c0070ef6002c023801f00ca278c3a180170c32102c00e802d027a04fc8378247230616340208a9f25c22c8c0474041800e1692019c007000645da00fc003003e001c8bb401f8016007c0188693008d007e00580170082102c00e815d00061decb81801f0b1e00ca00fc0070e16007c6fb82ac8067001c00e800b002e0104205804309b201d401d8177005a015c05c813b0ef60574b81803302e609d402981c1037a1fdc41d86fb032201ec27c814e80a70424285807d006e2a92021c007005a015c05c8173007601d4a0a889b107e04fc99081c1021201f404280b704fa41ba020c0070c3207a200ec007001600741604035811604c200ec007005a002c023849104b6005c13a877b244a5df43948009003a0dac1be80f5290a0e1a018c00703a600d200bc0070016000c0499335002e00a60599114802f002c0238663001609d4023801701ea00b414d8693004701140b740178ef6002c99a8023008e09d402b801700120054b4488a700c217440a84023800e024c13a8003005a1d7409c849104b64b4c9738693043257240bf400f805a01ba006c09b1489002e0038023001e1dec01682c7059e00a40498003001a191c018800b1c72001c20e9335005a0b1c03a800304fe02dc15781cb015e03a433480450dee29c2005c007266a0b3c0cb829505d60d64005803d017900c699a83c303290036003877b005a024c00180310786071c17480fb001a0c72018c77b005a0b1c167803100ea01040e5835901f202e4129824f002a0cfc1e283af0266047a020c00701260004001802d01d2019c93b93dd22fa124432e81da80630b1c0ea81cf03ae08dc05c402380621314003800f0052008c01884930922000403a8003005a1dec03b870700aa0ddc0ca4031804600a4000802d0ef606244e48029004600c435d86bf0ef60004016818900822ad455b87811531010600380010006189c13d883101ea0af4193852d030100c63bd800f0e2200c4351803f800a0652018c0070ef61c5419283270e221c14014807500061a8c1cb40238052003c3bd8023000e1ba401682930cd6611c262810c8047001c3bd802d00520004007829325d20ee4011803102ee00fc2618164807f001c335817b01a21a0c0964031800e00a43bd800f05264ba41dc8023000601e4335809322fa05ec016800101061cdc024803101a218c4329887b110621143ef93af2e6a3ea2018c4c515d100a6003800f0ef600c4014807925d201643bd84930086014c01f828d00f201044e480fd1392019426393c300b50106016877b00ae05dc02e80b9012e010202dc4c7000e1decb2b971300ca2ad402d86a321f61ce4872405b8ef6526cba08ab72c961e04c588bc880a701e43bd805280b3001c2498079005a1dec2d2818900a7023403b4029800e00c4007877b005201642d28089011a014c032805b153d014e003877b0b4a014c02e838a811b001c9744089800e163c2c490f680b7001c3bd82ff080a439202cc02d00a201640bb80390112031402d802d00ae0a6c0bb8075032a062c0ec935909220d9419d807d2cfe0332044c08700b71a4c0ca4059800e000c3bd806500b202c402d82ec805300c4007802901120234032840b0a250236003800300b643aa044c075005a1dec04487070086130c0a440898ef601740168057017205dc14680750112025c3498039011a02bc0718284812f0e2c2b684c50d06068a044c77b00ba00e404480410715017601c8075005a1c1402e809182b20522020c02d00ae0a6c0bb84c70081))) (q (ReplayFast.packedGroup 5 0x64007804d0016008c0048005001a00ec00a800701c600a419c8169037208c4021807d009603fc06b80df2d3e284a014c00b003a1a6c022401580120054038803f02d202d2006c023003a0024014800580460014006403182e60052016c2ab001d00660058040802b002c00a400f801205da005c057001300b4004800b0d5a00aa004c0090c8e0014006800f001201940279809275d003e00c802d001e1ab4018404d82860022016c0650012191cb9c802d000a01ca016c04f01560022009c02d0025006e016801a8007000c3ad404b805a0482023c02d032101160168378800f001c00181fc808701d411a4041805a0a6a01fc075047d000600081be807b000c6ef4037800e395201ac00723f500c600390f8805f001c8a1402b800e000c8eb400b8006002a013c003000e44e2010c0072181005601680b8801b001c7c240098046001c8c3400180020074006800908061a6c018401380420134a6094bc802300e40878144801300743538009054a0074006802d00ae02e401c81770002069c34d8005007e036c00381a70aa6004c0778271178a4dd2006c00100120194201801d034e019435686a7328200140088015178a026c0064015800e472a008c0031f3a2cd40828fa0801b01949d787dd0fb2262c45680f28013001c00e800300120034032801100fe62c4353843903362932008c6ad0039003600e86ad005a015c01c817700120074013800d002a01f400880d6802b00b400a40278626009c08c80b70295009e016805702ee0aec008c23100550036003800d005a015c14d803902ee0024352801d00ea000c2008a71022e004435380af31d1004601c805715be1b54017400d807200b435c831b001a030c0a98191028a0392006c31b003a1d2435d802d00ae00243528401017e0f4c35380ae8013002418b81eb0d4a0df40168001034e009c0088b35006a2a1c4fa80f901fa092c559835d001a204201ac01d0d5a000c4a28011803a0c5c022802d00ae05dc0ae8011053600d49ac808700fa268407f80cf2d3e053a01ac69b003900be02b829b0142006a015c69b06f100460168057053605dc02280110101009e013815d003a1a9c0198029808e00a49b9800703a61a6c9004027800e0074353800300020194015802700d64762013c023004d00a60039184804f00bc00080472a02586a011c6a70039007e03a802d0121007600380092315006e02b80c906f1002e00491808003002c00080070012000c04991808003002c0008017805a02d400ac057053605dc008c69b26b10006003800b0022024c0018401000200542d181e1021200ac353806d008e217a000c0070016) (q (ReplayFast.packedGroup 2 0x576400940018066008c00280092ba61f643ed92892642005c0008b2724b200dc00f8034800300340038031005e00842c58000802f008c02682dc802b011c001400d80a2000e00e86ad0005001e00480170039000e004801d002e01340118005005a005400680490006001c013802b0486538200ac00d007a) (ReplayFast.packedGroup 1 0x3001e002400e800100761a6c00d4001800204f40048003001600e456f86d5000600540058009000e0064006803915be030c00880250232)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40073 : (runProg 6 (evenMask 217) (s40073,get4 s40073 0) p40073).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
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
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4337 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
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
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6435 := (m.poolC false [20, 51] [58] 0 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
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
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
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
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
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
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h35 h36 h38 h44 h46 h72 h74 h85 h99 h104 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u33 := (R u37 (R u35 (R u1 Z1672 1) 35) 37)
  have good : Claims4 f s40073 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3512,Z7091,(R u1 Z3 1)⟩,⟨Z914,(R (R Z4749 u8 8) u72 72),(R Z7840 u46 46),Z914⟩,⟨Z1606,Z5425,Z1606,Z1606⟩,⟨Z2651,(R (R Z6448 u21 21) u85 85),Z2651,Z2651⟩⟩,⟨⟨(R Z190 u72 72),Z3816,Z7339,(R Z190 u72 72)⟩,⟨Z1111,(R (R Z4825 u8 8) u72 72),Z1111,Z1111⟩,⟨(R u101 Z1898 101),Z5675,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u120 Z2834 120),Z6706,(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨(R u91 Z555 91),Z4094,Z7479,(R u91 Z555 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4958,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2229 44),Z5976,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6826,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z752,Z4478,(R (R Z7596 u21 21) u85 85),Z752⟩,⟨Z1502,Z5175,Z1502,Z1502⟩,⟨Z2432,Z6249,Z2432,Z2432⟩,⟨Z3268,(R (R Z6960 u21 21) u85 85),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3589,Z7114,(R u65 Z31 65)⟩,⟨Z935,(R (R Z4768 u8 8) u72 72),Z935,Z935⟩,⟨Z1646,Z5462,Z1646,Z1646⟩,⟨(R u120 Z2686 120),Z6496,(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨(R Z294 u72 72),Z3873,(R Z7385 u46 46),(R Z294 u72 72)⟩,⟨(R Z1143 u85 85),(R (R Z4853 u8 8) u72 72),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1958,Z5736,Z1958,Z1958⟩,⟨(R u120 Z2896 120),Z6730,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z622,Z4160,(R (R Z7500 u21 21) u85 85),Z622⟩,⟨(R u27 Z1377 27),Z5065,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2311 101),Z6028,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z3118 57),Z6874,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z774,(R Z4572 u36 36),Z7633,Z774⟩,⟨Z1518,Z5215,Z1518,Z1518⟩,⟨Z2477,(R (R Z6300 u21 21) u85 85),Z2477,Z2477⟩,⟨(R u120 Z3298 120),Z6988,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3639,Z7163,(R u65 Z67 65)⟩,⟨Z1001,(R (R Z4787 u8 8) u72 72),Z1001,Z1001⟩,⟨Z1712,Z5491,Z1712,Z1712⟩,⟨(R u101 Z2738 101),Z6558,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z3994 u8 8) u72 72),(R Z7405 u46 46),(R u74 (R u65 Z434 65) 74)⟩,⟨(R Z1196 u85 85),(R (R Z4873 u8 8) u72 72),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u104 Z2048 104),(R Z5787 u36 36),(R u104 Z2048 104),(R u104 Z2048 104)⟩,⟨(R u121 Z2934 121),Z6774,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z674,(R Z4276 u36 36),Z7530,Z674⟩,⟨(R u27 Z1395 27),Z5093,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2369,Z6084,Z2369,Z2369⟩,⟨Z3192,Z6898,Z3192,Z3192⟩⟩,⟨⟨(R Z802 u8 8),Z4640,Z7685,(R Z802 u8 8)⟩,⟨Z1539,Z5334,Z1539,Z1539⟩,⟨Z2563,Z6362,Z2563,Z2563⟩,⟨Z3322,Z7030,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3732,Z7309,(R Z139 u99 99)⟩,⟨Z1031,(R (R Z4804 u8 8) u72 72),Z1031,Z1031⟩,⟨(R u104 Z1857 104),(R Z5545 u36 36),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2788,Z6677,Z2788,Z2788⟩⟩,⟨⟨(R u74 Z501 74),(R (R Z4038 u8 8) u72 72),Z7432,(R u74 Z501 74)⟩,⟨Z1229,(R (R Z4893 u8 8) u72 72),Z1229,Z1229⟩,⟨(R u74 Z2150 74),Z5846,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u57 Z2952 57),Z6803,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u74 Z710 74),Z4358,(R (R Z7574 u21 21) u85 85),(R u74 Z710 74)⟩,⟨(R u91 Z1430 91),Z5141,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2403,(R Z6146 u46 46),Z2403,Z2403⟩,⟨Z3210,Z6941,Z3210,Z3210⟩⟩,⟨⟨(R Z829 u72 72),Z4726,Z7760,(R Z829 u72 72)⟩,⟨(R u27 Z1560 27),Z5382,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2588,(R (R (R Z6425 u21 21) u46 46) u85 85),Z2588,Z2588⟩,⟨Z3382,Z7068,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3546,(R (R Z7095 u21 21) u85 85),(R u65 Z19 65)⟩,⟨Z921,(R (R Z4753 u8 8) u72 72),Z7844,Z921⟩,⟨Z1623,Z5440,Z1623,Z1623⟩,⟨(R (R Z2670 u36 36) u56 56),(R Z6469 u46 46),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3823,(R Z7347 u46 46),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1115,(R (R Z4836 u8 8) u72 72),Z1115,Z1115⟩,⟨(R u101 Z1903 101),Z5696,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u120 Z2840 120),Z6713,(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨Z565,Z4104,Z7485,Z565⟩,⟨(R Z1328 u10 10),(R Z5013 u36 36),(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u44 Z2236 44),Z5982,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6837,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z757,Z4522,(R (R (R Z7621 u21 21) u46 46) u85 85),Z757⟩,⟨Z1506,Z5180,Z1506,Z1506⟩,⟨(R u44 Z2441 44),Z6273,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3276,(R (R Z6967 u21 21) u85 85),Z3276,Z3276⟩⟩⟩,⟨⟨⟨Z35,Z3596,Z7124,Z35⟩,⟨(R u91 Z964 91),(R (R Z4773 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1650,(R Z5468 u36 36),Z1650,Z1650⟩,⟨(R u120 Z2691 120),Z6513,(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨Z298,Z3879,Z7389,Z298⟩,⟨Z1147,(R (R Z4858 u8 8) u72 72),Z1147,Z1147⟩,⟨(R u37 Z1972 37),Z5750,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u120 Z2900 120),Z6737,(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨Z643,Z4178,Z7507,Z643⟩,⟨(R u91 Z1381 91),Z5076,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2320 101),Z6032,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3138 121),Z6879,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z778,(R Z4584 u36 36),Z7648,Z778⟩,⟨Z1525,Z5282,Z1525,Z1525⟩,⟨(R u121 Z2516 121),(R Z6325 u46 46),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3302,Z6996,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3645,Z7167,(R u65 Z71 65)⟩,⟨Z1008,(R (R Z4791 u8 8) u72 72),Z1008,Z1008⟩,⟨(R (R Z1737 u33 33) u38 38),Z5496,(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨Z2758,Z6566,Z2758,Z2758⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4006 u8 8) u72 72),(R (R Z7413 u21 21) u85 85),(R u65 Z450 65)⟩,⟨(R Z1200 u85 85),(R (R Z4878 u8 8) u72 72),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u104 (R Z2059 u72 72) 104),Z5799,(R u104 (R Z2059 u72 72) 104),(R u104 (R Z2059 u72 72) 104)⟩,⟨(R u121 Z2938 121),(R (R Z6780 u21 21) u85 85),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u74 Z698 74),Z4286,Z7557,(R u74 Z698 74)⟩,⟨(R u27 Z1401 27),Z5099,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2377,Z6092,Z2377,Z2377⟩,⟨Z3197,Z6920,Z3197,Z3197⟩⟩,⟨⟨Z807,Z4662,(R Z7718 u46 46),Z807⟩,⟨Z1543,(R Z5363 u36 36),Z1543,Z1543⟩,⟨Z2573,Z6389,Z2573,Z2573⟩,⟨Z3351,Z7034,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3754,(R (R Z7320 u21 21) u85 85),(R (R Z164 u8 8) u36 36)⟩,⟨Z1036,(R (R Z4808 u8 8) u72 72),Z1036,Z1036⟩,⟨(R u37 Z1880 37),(R Z5550 u36 36),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u120 Z2793 120),Z6688,(R u120 Z2793 120),(R u120 Z2793 120)⟩⟩,⟨⟨(R u74 Z508 74),(R (R Z4046 u8 8) u72 72),Z7441,(R u74 Z508 74)⟩,⟨(R u120 Z1236 120),(R (R Z4902 u8 8) u72 72),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u74 Z2162 74),Z5854,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u121 Z2973 121),(R (R Z6807 u21 21) u85 85),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u74 Z714 74),(R Z4382 u36 36),(R (R Z7578 u21 21) u85 85),(R u74 Z714 74)⟩,⟨Z1470,(R Z5149 u36 36),Z1470,Z1470⟩,⟨Z2408,Z6156,Z2408,Z2408⟩,⟨Z3234,Z6945,Z3234,Z3234⟩⟩,⟨⟨(R Z878 u85 85),(R (R Z4735 u8 8) u72 72),Z7764,(R Z878 u85 85)⟩,⟨(R u27 Z1570 27),Z5392,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2592,(R (R Z6432 u21 21) u85 85),Z2592,Z2592⟩,⟨Z3388,(R Z7076 u46 46),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3564,(R (R Z7102 u21 21) u85 85),(R u65 Z23 65)⟩,⟨Z926,(R (R Z4759 u8 8) u72 72),Z7848,Z926⟩,⟨Z1634,Z5445,Z1634,Z1634⟩,⟨Z2676,Z6478,Z2676,Z2676⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3835,(R Z7356 u46 46),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1135,(R (R Z4842 u8 8) u72 72),Z1135,Z1135⟩,⟨(R u104 (R u101 Z1934 101) 104),(R Z5715 u36 36),(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨(R u120 Z2887 120),(R (R Z6718 u21 21) u85 85),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z596,Z4126,(R (R Z7489 u21 21) u85 85),Z596⟩,⟨Z1344,Z5021,Z1344,Z1344⟩,⟨(R u44 (R Z2245 u36 36) 44),(R Z6008 u46 46),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R Z3099 u108 108),Z6845,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z761,Z4546,(R (R Z7625 u21 21) u85 85),Z761⟩,⟨Z1510,Z5191,Z1510,Z1510⟩,⟨(R u104 Z2463 104),Z6284,(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨(R Z3288 u56 56),Z6972,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3614,Z7134,(R u1 Z41 1)⟩,⟨(R u91 Z973 91),(R (R Z4777 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1654,Z5474,Z1654,Z1654⟩,⟨Z2700,Z6524,Z2700,Z2700⟩⟩,⟨⟨(R Z323 u8 8),Z3886,Z7394,(R Z323 u8 8)⟩,⟨(R Z1169 u21 21),(R (R (R Z4863 u8 8) u36 36) u72 72),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u104 (R u101 Z1987 101) 104),(R Z5765 u36 36),(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R u120 (R u104 Z2904 104) 120),Z6745,(R u120 (R u104 Z2904 104) 120),(R u120 (R u104 Z2904 104) 120)⟩⟩,⟨⟨Z660,Z4222,(R Z7516 u46 46),Z660⟩,⟨(R u91 Z1385 91),Z5082,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2358,Z6048,Z2358,Z2358⟩,⟨(R u121 Z3149 121),Z6883,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z784,Z4600,(R Z7674 u46 46),Z784⟩,⟨Z1530,Z5320,Z1530,Z1530⟩,⟨(R u121 Z2529 121),Z6345,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3306,(R Z7022 u46 46),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3661,Z7172,(R u35 (R u1 Z101 1) 35)⟩,⟨Z1018,(R (R Z4796 u8 8) u72 72),Z1018,Z1018⟩,⟨Z1760,Z5506,Z1760,Z1760⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z6660 u46 46),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R u74 Z491 74),(R (R Z4014 u8 8) u72 72),(R (R Z7420 u21 21) u85 85),(R u74 Z491 74)⟩,⟨Z1206,(R (R Z4883 u8 8) u72 72),Z1206,Z1206⟩,⟨(R u121 Z2102 121),Z5820,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2942 121),Z6790,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u74 Z702 74),Z4314,Z7562,(R u74 Z702 74)⟩,⟨(R u91 Z1422 91),Z5115,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2381,Z6100,Z2381,Z2381⟩,⟨Z3202,Z6929,Z3202,Z3202⟩⟩,⟨⟨Z815,Z4670,Z7724,Z815⟩,⟨Z1547,Z5372,Z1547,Z1547⟩,⟨Z2580,Z6398,Z2580,Z2580⟩,⟨Z3357,Z7056,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z175,Z3763,(R (R Z7327 u21 21) u85 85),Z175⟩,⟨Z1040,(R (R Z4814 u8 8) u72 72),Z1040,Z1040⟩,⟨(R u101 Z1890 101),Z5576,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2804,Z6692,Z2804,Z2804⟩⟩,⟨⟨(R u27 Z518 27),Z4062,Z7450,(R u27 Z518 27)⟩,⟨(R u120 Z1245 120),Z4937,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u44 (R u35 Z2175 35) 44),Z5861,(R u44 (R u35 Z2175 35) 44),(R u44 (R u35 Z2175 35) 44)⟩,⟨(R u121 Z2977 121),(R (R Z6814 u21 21) u85 85),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z721,Z4404,(R (R Z7585 u21 21) u85 85),Z721⟩,⟨Z1483,(R Z5155 u36 36),Z1483,Z1483⟩,⟨Z2415,Z6160,Z2415,Z2415⟩,⟨Z3258,Z6949,Z3258,Z3258⟩⟩,⟨⟨Z901,(R (R Z4739 u8 8) u72 72),Z7768,Z901⟩,⟨(R u91 Z1585 91),Z5401,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2621,(R (R Z6436 u21 21) u85 85),Z2621,Z2621⟩,⟨Z3456,Z7080,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3570,(R (R Z7106 u21 21) u85 85),(R u65 Z27 65)⟩,⟨Z931,(R (R Z4763 u8 8) u72 72),Z7852,Z931⟩,⟨Z1641,Z5456,Z1641,Z1641⟩,⟨(R u120 Z2680 120),Z6484,(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3859,Z7360,(R (R Z269 u8 8) u38 38)⟩,⟨Z1139,(R (R (R Z4849 u8 8) u36 36) u72 72),Z1139,Z1139⟩,⟨(R u101 Z1938 101),Z5727,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u120 Z2892 120),Z6726,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z608,(R Z4152 u36 36),(R (R Z7496 u21 21) u85 85),Z608⟩,⟨Z1351,Z5033,Z1351,Z1351⟩,⟨(R u37 Z2291 37),Z6020,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z3103 u108 108),(R Z6870 u46 46),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z770,(R Z4556 u36 36),(R (R Z7629 u21 21) u85 85),Z770⟩,⟨Z1514,Z5211,Z1514,Z1514⟩,⟨(R u104 Z2470 104),Z6292,(R u104 Z2470 104),(R u104 Z2470 104)⟩,⟨Z3293,Z6979,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3632,(R Z7159 u46 46),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u91 Z982 91),(R (R Z4783 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1658,Z5481,Z1658,Z1658⟩,⟨(R u37 Z2714 37),(R Z6548 u46 46),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R Z348 u72 72),(R (R Z3978 u8 8) u72 72),(R (R Z7398 u21 21) u85 85),(R Z348 u72 72)⟩,⟨Z1184,(R (R Z4868 u8 8) u72 72),Z1184,Z1184⟩,⟨(R u101 Z2000 101),(R Z5774 u36 36),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2930 121),(R (R Z6766 u21 21) u85 85),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z669,Z4250,(R Z7525 u46 46),Z669⟩,⟨(R u91 Z1390 91),Z5089,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2365,Z6058,Z2365,Z2365⟩,⟨Z3173,Z6889,Z3173,Z3173⟩⟩,⟨⟨Z796,Z4624,Z7679,Z796⟩,⟨Z1535,Z5325,Z1535,Z1535⟩,⟨Z2553,Z6354,Z2553,Z2553⟩,⟨(R u120 Z3310 120),(R Z7026 u46 46),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3670,Z7303,(R u65 Z116 65)⟩,⟨Z1026,(R (R Z4800 u8 8) u72 72),Z1026,Z1026⟩,⟨(R (R u35 (R Z1786 u33 33) 35) u36 36),(R Z5532 u36 36),(R (R u35 (R Z1786 u33 33) 35) u36 36),(R (R u35 (R Z1786 u33 33) 35) u36 36)⟩,⟨(R u120 Z2780 120),(R Z6668 u46 46),(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨(R u74 Z497 74),(R (R Z4022 u8 8) u72 72),(R Z7428 u46 46),(R u74 Z497 74)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z4888 u8 8) u72 72),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2117,Z5840,Z2117,Z2117⟩,⟨Z2946,Z6795,Z2946,Z2946⟩⟩,⟨⟨Z706,Z4334,(R (R Z7567 u21 21) u85 85),Z706⟩,⟨(R u91 Z1426 91),(R Z5128 u36 36),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2389,(R (R Z6117 u21 21) u85 85),Z2389,Z2389⟩,⟨Z3206,(R (R Z6933 u21 21) u85 85),Z3206,Z3206⟩⟩,⟨⟨(R Z824 u72 72),Z4700,(R Z7756 u46 46),(R Z824 u72 72)⟩,⟨Z1551,(R Z5377 u36 36),Z1551,Z1551⟩,⟨Z2584,(R (R Z6405 u21 21) u85 85),Z2584,Z2584⟩,⟨Z3375,Z7064,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z182,Z3799,(R (R Z7331 u21 21) u85 85),Z182⟩,⟨Z1107,(R (R Z4820 u8 8) u72 72),Z1107,Z1107⟩,⟨(R u101 Z1894 101),Z5661,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R Z2829 u56 56),Z6698,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u91 Z546 91),Z4086,(R Z7475 u46 46),(R u91 Z546 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4945,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R (R Z2221 u99 99) u108 108),Z5890,(R (R Z2221 u99 99) u108 108),(R (R Z2221 u99 99) u108 108)⟩,⟨(R u121 Z2981 121),Z6819,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z733,Z4436,(R (R Z7592 u21 21) u85 85),Z733⟩,⟨(R Z1498 u85 85),Z5165,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2427,(R (R Z6241 u21 21) u85 85),Z2427,Z2427⟩,⟨Z3263,Z6956,Z3263,Z3263⟩⟩,⟨⟨Z909,(R (R Z4743 u8 8) u72 72),(R Z7836 u46 46),Z909⟩,⟨(R u91 Z1592 91),Z5415,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2645 u99 99),(R (R Z6442 u21 21) u85 85),(R Z2645 u99 99),(R Z2645 u99 99)⟩,⟨Z3472,Z7084,Z3472,Z3472⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3539,Z7092,(R u1 Z9 1)⟩,⟨Z916,(R (R Z4750 u8 8) u72 72),(R Z7841 u46 46),Z916⟩,⟨Z1620,Z5431,Z1620,Z1620⟩,⟨Z2656,Z6450,Z2656,Z2656⟩⟩,⟨⟨Z191,Z3817,Z7340,Z191⟩,⟨Z1112,(R (R Z4826 u8 8) u72 72),Z1112,Z1112⟩,⟨(R u101 Z1899 101),Z5677,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u120 Z2836 120),Z6708,(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨(R u91 Z557 91),Z4096,Z7480,(R u91 Z557 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4959,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2230 44),(R (R Z5977 u21 21) u85 85),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6827,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z753,Z4480,(R (R (R Z7618 u21 21) u46 46) u85 85),Z753⟩,⟨Z1503,Z5176,Z1503,Z1503⟩,⟨Z2433,Z6250,Z2433,Z2433⟩,⟨Z3270,(R (R Z6961 u21 21) u85 85),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3591,Z7115,(R u65 Z32 65)⟩,⟨Z936,(R (R Z4769 u8 8) u72 72),Z936,Z936⟩,⟨Z1647,Z5463,Z1647,Z1647⟩,⟨Z2687,(R Z6509 u46 46),Z2687,Z2687⟩⟩,⟨⟨(R Z295 u72 72),Z3874,(R Z7386 u46 46),(R Z295 u72 72)⟩,⟨(R Z1144 u85 85),(R (R Z4854 u8 8) u72 72),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u37 (R u35 Z1969 35) 37),Z5737,(R u37 (R u35 Z1969 35) 37),(R u37 (R u35 Z1969 35) 37)⟩,⟨(R u120 (R u104 Z2897 104) 120),Z6734,(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩⟩,⟨⟨Z639,Z4162,Z7501,Z639⟩,⟨(R u91 Z1378 91),Z5066,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2313 101),Z6029,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3132 121),Z6875,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z775,(R Z4578 u36 36),Z7640,Z775⟩,⟨Z1519,Z5216,Z1519,Z1519⟩,⟨(R u104 Z2481 104),Z6304,(R u104 Z2481 104),(R u104 Z2481 104)⟩,⟨(R u120 Z3299 120),Z6989,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3641,Z7164,(R u65 Z68 65)⟩,⟨Z1002,(R (R Z4788 u8 8) u72 72),Z1002,Z1002⟩,⟨(R (R (R Z1733 u33 33) u36 36) u38 38),Z5492,(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R (R Z1733 u33 33) u36 36) u38 38)⟩,⟨(R u101 Z2740 101),Z6560,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R Z3996 u8 8) u72 72),Z7408,(R u74 (R u65 Z437 65) 74)⟩,⟨(R Z1197 u85 85),(R (R Z4874 u8 8) u72 72),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u120 (R u104 Z2049 104) 120),Z5789,(R u120 (R u104 Z2049 104) 120),(R u120 (R u104 Z2049 104) 120)⟩,⟨(R u121 Z2935 121),Z6776,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z679,Z4278,(R Z7552 u46 46),Z679⟩,⟨(R u27 Z1396 27),Z5095,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2371,Z6086,Z2371,Z2371⟩,⟨Z3193,Z6900,Z3193,Z3193⟩⟩,⟨⟨(R Z803 u8 8),Z4646,(R Z7691 u46 46),(R Z803 u8 8)⟩,⟨Z1540,(R Z5353 u36 36),Z1540,Z1540⟩,⟨Z2568,(R Z6378 u46 46),Z2568,Z2568⟩,⟨Z3326,Z7031,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z141,Z3750,Z7316,Z141⟩,⟨Z1032,(R (R Z4805 u8 8) u72 72),Z1032,Z1032⟩,⟨Z1860,(R Z5546 u36 36),Z1860,Z1860⟩,⟨(R u120 Z2790 120),Z6678,(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R u74 Z504 74),(R (R Z4040 u8 8) u72 72),Z7434,(R u74 Z504 74)⟩,⟨(R u120 Z1231 120),(R (R Z4895 u8 8) u72 72),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u74 Z2152 74),Z5850,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u57 Z2953 57),Z6804,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z711,Z4362,(R (R Z7575 u21 21) u85 85),Z711⟩,⟨Z1446,Z5145,Z1446,Z1446⟩,⟨Z2404,Z6150,Z2404,Z2404⟩,⟨Z3211,Z6942,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z859 65),Z4732,Z7761,(R u65 Z859 65)⟩,⟨(R u27 Z1564 27),Z5383,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2589,(R (R (R Z6426 u21 21) u46 46) u85 85),Z2589,Z2589⟩,⟨Z3384,(R (R Z7069 u21 21) u85 85),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3547,(R (R Z7096 u21 21) u85 85),(R u65 Z20 65)⟩,⟨Z922,(R (R Z4754 u8 8) u72 72),Z7845,Z922⟩,⟨Z1626,Z5441,Z1626,Z1626⟩,⟨(R (R Z2672 u36 36) u56 56),(R Z6472 u46 46),(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3824,Z7349,(R u37 (R u1 Z207 1) 37)⟩,⟨Z1132,(R (R Z4838 u8 8) u72 72),Z1132,Z1132⟩,⟨(R u101 Z1904 101),Z5700,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u120 Z2841 120),Z6715,(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨(R u44 Z583 44),Z4110,Z7486,(R u44 Z583 44)⟩,⟨Z1329,(R Z5014 u36 36),Z1329,Z1329⟩,⟨(R u44 Z2239 44),Z5984,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6842 u46 46),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z758,Z4526,(R (R (R Z7622 u21 21) u46 46) u85 85),Z758⟩,⟨Z1507,Z5181,Z1507,Z1507⟩,⟨(R u44 Z2442 44),Z6274,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3277,(R (R Z6968 u21 21) u85 85),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3602,(R Z7131 u46 46),(R u1 Z36 1)⟩,⟨(R u91 Z967 91),(R (R (R Z4774 u8 8) u36 36) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1651,(R Z5470 u36 36),Z1651,Z1651⟩,⟨(R u120 Z2692 120),Z6518,(R u120 Z2692 120),(R u120 Z2692 120)⟩⟩,⟨⟨Z300,Z3880,Z7390,Z300⟩,⟨Z1148,(R (R (R Z4860 u8 8) u36 36) u72 72),Z1148,Z1148⟩,⟨(R u37 Z1973 37),(R Z5758 u36 36),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u120 (R u104 Z2901 104) 120),(R Z6742 u46 46),(R u120 (R u104 Z2901 104) 120),(R u120 (R u104 Z2901 104) 120)⟩⟩,⟨⟨Z644,Z4180,Z7509,Z644⟩,⟨(R u91 Z1382 91),(R Z5078 u36 36),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2322 101),Z6040,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3142 121),Z6880,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z780,Z4592,Z7649,Z780⟩,⟨Z1526,Z5297,Z1526,Z1526⟩,⟨(R u121 Z2519 121),(R Z6328 u46 46),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3303,Z6997,Z3303,Z3303⟩⟩⟩,⟨⟨⟨Z88,Z3647,Z7168,Z88⟩,⟨Z1011,(R (R Z4792 u8 8) u72 72),Z1011,Z1011⟩,⟨Z1750,Z5497,Z1750,Z1750⟩,⟨Z2760,Z6568,Z2760,Z2760⟩⟩,⟨⟨(R u74 Z486 74),(R (R Z4008 u8 8) u72 72),(R (R (R Z7417 u21 21) u46 46) u85 85),(R u74 Z486 74)⟩,⟨Z1201,(R (R Z4880 u8 8) u72 72),Z1201,Z1201⟩,⟨(R u121 Z2093 121),Z5809,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2939 121),Z6781,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z699,Z4288,Z7558,Z699⟩,⟨(R u27 Z1402 27),Z5100,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2378,Z6094,Z2378,Z2378⟩,⟨Z3198,(R Z6926 u46 46),Z3198,Z3198⟩⟩,⟨⟨Z809,Z4664,(R Z7719 u46 46),Z809⟩,⟨Z1544,Z5366,Z1544,Z1544⟩,⟨Z2574,Z6390,Z2574,Z2574⟩,⟨Z3352,Z7035,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3755,(R (R Z7321 u21 21) u85 85),(R Z165 u36 36)⟩,⟨Z1037,(R (R Z4810 u8 8) u72 72),Z1037,Z1037⟩,⟨(R u37 Z1885 37),Z5559,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u120 Z2794 120),Z6689,(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨(R u74 Z509 74),(R (R Z4048 u8 8) u72 72),(R Z7447 u46 46),(R u74 Z509 74)⟩,⟨Z1238,(R (R Z4903 u8 8) u72 72),Z1238,Z1238⟩,⟨(R u74 Z2163 74),Z5855,(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u121 Z2974 121),(R (R Z6808 u21 21) u85 85),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u74 Z715 74),Z4392,(R (R (R Z7582 u21 21) u46 46) u85 85),(R u74 Z715 74)⟩,⟨(R Z1473 u21 21),(R Z5151 u36 36),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2411,Z6157,Z2411,Z2411⟩,⟨Z3245,(R (R Z6946 u21 21) u85 85),Z3245,Z3245⟩⟩,⟨⟨Z883,(R (R Z4736 u8 8) u72 72),Z7765,Z883⟩,⟨(R u27 Z1571 27),Z5394,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2593,(R (R Z6433 u21 21) u85 85),Z2593,Z2593⟩,⟨Z3390,Z7077,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3566,(R (R Z7103 u21 21) u85 85),(R u65 Z24 65)⟩,⟨Z927,(R (R Z4760 u8 8) u72 72),Z7849,Z927⟩,⟨Z1635,Z5451,Z1635,Z1635⟩,⟨Z2677,Z6479,Z2677,Z2677⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3839,Z7357,(R u101 (R u65 Z238 65) 101)⟩,⟨Z1136,(R (R Z4843 u8 8) u72 72),Z1136,Z1136⟩,⟨(R u104 (R u101 Z1935 101) 104),Z5718,(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨(R u120 (R u104 Z2888 104) 120),Z6719,(R u120 (R u104 Z2888 104) 120),(R u120 (R u104 Z2888 104) 120)⟩⟩,⟨⟨(R u74 Z602 74),Z4130,(R (R Z7490 u21 21) u85 85),(R u74 Z602 74)⟩,⟨(R u74 Z1345 74),Z5022,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z6014,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨Z3100,Z6846,Z3100,Z3100⟩⟩,⟨⟨Z764,Z4548,(R (R Z7626 u21 21) u85 85),Z764⟩,⟨Z1511,Z5192,Z1511,Z1511⟩,⟨Z2464,Z6285,Z2464,Z2464⟩,⟨(R Z3289 u56 56),(R Z6976 u46 46),(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3615,Z7135,(R u1 Z42 1)⟩,⟨(R u91 Z977 91),(R (R Z4778 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1655,Z5476,Z1655,Z1655⟩,⟨(R u37 Z2703 37),Z6525,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R Z324 u8 8),Z3891,Z7395,(R Z324 u8 8)⟩,⟨(R Z1170 u21 21),(R (R (R Z4865 u8 8) u36 36) u72 72),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u104 (R u101 Z1988 101) 104),(R Z5767 u36 36),(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R u120 (R u104 Z2905 104) 120),Z6746,(R u120 (R u104 Z2905 104) 120),(R u120 (R u104 Z2905 104) 120)⟩⟩,⟨⟨Z665,Z4226,Z7518,Z665⟩,⟨(R u91 Z1387 91),Z5083,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2359,(R (R Z6050 u21 21) u85 85),Z2359,Z2359⟩,⟨(R u121 Z3150 121),Z6885,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z787,Z4610,(R Z7675 u46 46),Z787⟩,⟨Z1531,Z5321,Z1531,Z1531⟩,⟨(R u121 Z2532 121),(R (R Z6349 u21 21) u85 85),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨(R u120 Z3307 120),(R Z7023 u46 46),(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z3663,(R (R Z7294 u21 21) u85 85),(R u35 (R u1 Z103 1) 35)⟩,⟨Z1019,(R (R Z4797 u8 8) u72 72),Z1019,Z1019⟩,⟨Z1761,Z5507,Z1761,Z1761⟩,⟨(R (R Z2777 u38 38) u56 56),(R Z6662 u46 46),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R u74 Z492 74),(R (R Z4016 u8 8) u72 72),(R (R Z7421 u21 21) u85 85),(R u74 Z492 74)⟩,⟨Z1212,(R (R Z4884 u8 8) u72 72),Z1212,Z1212⟩,⟨(R u121 Z2106 121),Z5822,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2943 121),Z6792,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u74 Z703 74),Z4322,Z7563,(R u74 Z703 74)⟩,⟨(R u91 Z1423 91),Z5116,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2382,Z6106,Z2382,Z2382⟩,⟨Z3203,Z6930,Z3203,Z3203⟩⟩,⟨⟨Z816,Z4672,Z7728,Z816⟩,⟨Z1548,(R Z5373 u36 36),Z1548,Z1548⟩,⟨Z2581,(R (R Z6401 u21 21) u85 85),Z2581,Z2581⟩,⟨Z3359,Z7058,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z176,Z3776,(R (R Z7328 u21 21) u85 85),Z176⟩,⟨Z1041,(R (R Z4815 u8 8) u72 72),Z1041,Z1041⟩,⟨(R u101 Z1891 101),Z5587,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2806,Z6694,Z2806,Z2806⟩⟩,⟨⟨(R u27 Z531 27),Z4072,Z7451,(R u27 Z531 27)⟩,⟨(R Z1248 u72 72),(R Z4942 u36 36),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R (R Z2217 u99 99) u108 108),Z5862,(R (R Z2217 u99 99) u108 108),(R (R Z2217 u99 99) u108 108)⟩,⟨(R u121 Z2978 121),(R (R Z6815 u21 21) u85 85),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z724,Z4410,(R (R Z7586 u21 21) u85 85),Z724⟩,⟨(R Z1494 u85 85),Z5159,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2418,Z6162,Z2418,Z2418⟩,⟨Z3259,(R Z6953 u46 46),Z3259,Z3259⟩⟩,⟨⟨Z904,(R (R Z4740 u8 8) u72 72),(R Z7833 u46 46),Z904⟩,⟨(R u91 Z1586 91),Z5402,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2641 u99 99),(R (R Z6438 u21 21) u85 85),(R Z2641 u99 99),(R Z2641 u99 99)⟩,⟨Z3458,Z7081,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3572,Z7108,(R u65 Z28 65)⟩,⟨Z932,(R (R Z4765 u8 8) u72 72),Z932,Z932⟩,⟨Z1642,Z5457,Z1642,Z1642⟩,⟨Z2681,Z6485,Z2681,Z2681⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3861,Z7361,(R (R Z270 u8 8) u38 38)⟩,⟨Z1140,(R (R Z4850 u8 8) u72 72),Z1140,Z1140⟩,⟨(R u101 Z1939 101),Z5732,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u120 (R u104 Z2893 104) 120),Z6727,(R u120 (R u104 Z2893 104) 120),(R u120 (R u104 Z2893 104) 120)⟩⟩,⟨⟨(R Z616 u108 108),Z4154,(R (R Z7497 u21 21) u85 85),(R Z616 u108 108)⟩,⟨(R u74 Z1352 74),Z5037,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u101 Z2304 101),Z6022,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z3106 57),(R Z6871 u46 46),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z771,(R Z4560 u36 36),(R (R Z7630 u21 21) u85 85),Z771⟩,⟨Z1515,(R Z5212 u36 36),Z1515,Z1515⟩,⟨Z2471,Z6294,Z2471,Z2471⟩,⟨Z3294,Z6980,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3633,(R Z7160 u46 46),(R u65 Z64 65)⟩,⟨Z985,(R (R Z4784 u8 8) u72 72),Z985,Z985⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5485,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u101 Z2729 101),Z6552,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z349 u72 72),(R (R Z3980 u8 8) u72 72),Z7399,(R Z349 u72 72)⟩,⟨Z1193,(R (R Z4869 u8 8) u72 72),Z1193,Z1193⟩,⟨(R u104 Z2042 104),(R Z5776 u36 36),(R u104 Z2042 104),(R u104 Z2042 104)⟩,⟨(R u121 Z2931 121),Z6767,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z670,Z4254,Z7526,Z670⟩,⟨(R u91 Z1391 91),Z5090,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2366,Z6060,Z2366,Z2366⟩,⟨Z3180,Z6891,Z3180,Z3180⟩⟩,⟨⟨(R Z798 u8 8),Z4628,Z7680,(R Z798 u8 8)⟩,⟨Z1536,Z5326,Z1536,Z1536⟩,⟨Z2554,Z6356,Z2554,Z2554⟩,⟨Z3313,Z7027,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3726,Z7304,(R u65 Z117 65)⟩,⟨Z1027,(R (R Z4801 u8 8) u72 72),Z1027,Z1027⟩,⟨(R (R u35 (R Z1787 u33 33) 35) u36 36),Z5536,(R (R u35 (R Z1787 u33 33) 35) u36 36),(R (R u35 (R Z1787 u33 33) 35) u36 36)⟩,⟨(R u120 Z2781 120),(R Z6672 u46 46),(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨(R u74 Z498 74),(R (R Z4024 u8 8) u72 72),Z7429,(R u74 Z498 74)⟩,⟨(R (R Z1226 u8 8) u56 56),(R (R Z4889 u8 8) u72 72),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u44 Z2119 44),Z5841,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R u57 Z2947 57),Z6796,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z707,Z4337,(R (R Z7568 u21 21) u85 85),Z707⟩,⟨(R u91 Z1427 91),Z5132,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2392,(R (R Z6118 u21 21) u85 85),Z2392,Z2392⟩,⟨Z3207,Z6934,Z3207,Z3207⟩⟩,⟨⟨(R Z825 u72 72),Z4704,(R Z7757 u46 46),(R Z825 u72 72)⟩,⟨Z1552,(R Z5379 u36 36),Z1552,Z1552⟩,⟨Z2585,(R (R Z6406 u21 21) u85 85),Z2585,Z2585⟩,⟨Z3376,Z7065,Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z187,Z3810,Z7333,Z187⟩,⟨Z1108,(R (R Z4821 u8 8) u72 72),Z1108,Z1108⟩,⟨(R u101 Z1895 101),(R Z5663 u36 36),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2830 u56 56),Z6700,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u91 Z548 91),Z4088,(R Z7476 u46 46),(R u91 Z548 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4955,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 Z2224 44),Z5954,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2982 121),(R Z6823 u46 46),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z737,Z4440,(R (R Z7593 u21 21) u85 85),Z737⟩,⟨(R Z1499 u85 85),Z5169,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2429,(R (R Z6242 u21 21) u85 85),Z2429,Z2429⟩,⟨Z3264,Z6957,Z3264,Z3264⟩⟩,⟨⟨Z910,(R (R Z4744 u8 8) u72 72),(R Z7837 u46 46),Z910⟩,⟨(R u91 Z1596 91),Z5416,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2646 u99 99),(R (R Z6444 u21 21) u85 85),(R Z2646 u99 99),(R Z2646 u99 99)⟩,⟨Z3489,Z7085,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3540,Z7093,(R u1 Z10 1)⟩,⟨Z918,(R (R Z4751 u8 8) u72 72),(R Z7842 u46 46),Z918⟩,⟨Z1621,Z5432,Z1621,Z1621⟩,⟨Z2662,Z6454,Z2662,Z2662⟩⟩,⟨⟨(R Z192 u72 72),Z3820,Z7341,(R Z192 u72 72)⟩,⟨Z1113,(R (R Z4827 u8 8) u72 72),Z1113,Z1113⟩,⟨(R u101 Z1901 101),Z5688,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u120 Z2837 120),Z6710,(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨(R u91 Z558 91),Z4100,Z7483,(R u91 Z558 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4963,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2233 44),(R (R Z5978 u21 21) u85 85),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6833 u46 46),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z754,Z4506,(R (R (R Z7619 u21 21) u46 46) u85 85),Z754⟩,⟨Z1504,Z5177,Z1504,Z1504⟩,⟨Z2434,Z6256,Z2434,Z2434⟩,⟨Z3271,(R (R (R Z6965 u21 21) u46 46) u85 85),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3593,Z7116,(R u65 Z33 65)⟩,⟨(R u27 Z941 27),(R (R Z4770 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1648,(R Z5464 u36 36),Z1648,Z1648⟩,⟨Z2688,(R Z6510 u46 46),Z2688,Z2688⟩⟩,⟨⟨(R Z296 u72 72),Z3875,(R Z7387 u46 46),(R Z296 u72 72)⟩,⟨(R Z1145 u85 85),(R (R Z4856 u8 8) u72 72),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u37 (R u35 Z1970 35) 37),Z5741,(R u37 (R u35 Z1970 35) 37),(R u37 (R u35 Z1970 35) 37)⟩,⟨(R u120 Z2898 120),(R (R Z6735 u21 21) u85 85),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z640,Z4164,Z7502,Z640⟩,⟨(R u91 Z1379 91),Z5072,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2316 101),Z6030,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3136 121),Z6876,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z776,(R Z4580 u36 36),(R Z7646 u46 46),Z776⟩,⟨Z1520,Z5221,Z1520,Z1520⟩,⟨(R Z2484 u108 108),Z6305,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3300,Z6990,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3642,Z7165,(R u74 (R u65 Z69 65) 74)⟩,⟨Z1004,(R (R (R Z4789 u8 8) u36 36) u72 72),Z1004,Z1004⟩,⟨(R (R (R Z1734 u33 33) u36 36) u38 38),Z5493,(R (R (R Z1734 u33 33) u36 36) u38 38),(R (R (R Z1734 u33 33) u36 36) u38 38)⟩,⟨(R Z2748 u85 85),Z6562,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R Z3998 u8 8) u72 72),(R (R Z7411 u21 21) u85 85),(R u74 (R u65 Z441 65) 74)⟩,⟨(R Z1198 u85 85),(R (R Z4875 u8 8) u72 72),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u120 (R u104 Z2051 104) 120),Z5791,(R u120 (R u104 Z2051 104) 120),(R u120 (R u104 Z2051 104) 120)⟩,⟨(R u121 Z2936 121),Z6777,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z685,Z4280,(R Z7554 u46 46),Z685⟩,⟨(R u27 Z1397 27),Z5096,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2374,Z6088,Z2374,Z2374⟩,⟨Z3194,Z6918,Z3194,Z3194⟩⟩,⟨⟨Z804,Z4652,Z7693,Z804⟩,⟨Z1541,Z5354,Z1541,Z1541⟩,⟨Z2570,(R Z6380 u46 46),Z2570,Z2570⟩,⟨Z3339,Z7032,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3752,Z7317,(R Z162 u8 8)⟩,⟨Z1034,(R (R Z4806 u8 8) u72 72),Z1034,Z1034⟩,⟨(R u104 Z1863 104),(R Z5548 u36 36),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u120 Z2791 120),Z6680,(R u120 Z2791 120),(R u120 Z2791 120)⟩⟩,⟨⟨(R u74 Z506 74),(R (R Z4042 u8 8) u72 72),(R Z7438 u46 46),(R u74 Z506 74)⟩,⟨Z1232,(R (R Z4896 u8 8) u72 72),Z1232,Z1232⟩,⟨Z2160,Z5851,Z2160,Z2160⟩,⟨(R u57 Z2954 57),Z6805,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z712,Z4366,(R (R Z7576 u21 21) u85 85),Z712⟩,⟨Z1447,Z5146,Z1447,Z1447⟩,⟨Z2406,Z6152,Z2406,Z2406⟩,⟨Z3219,Z6943,Z3219,Z3219⟩⟩,⟨⟨(R u65 Z866 65),(R (R Z4733 u8 8) u72 72),Z7762,(R u65 Z866 65)⟩,⟨(R u27 Z1565 27),Z5387,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2590,(R (R (R Z6428 u21 21) u46 46) u85 85),Z2590,Z2590⟩,⟨Z3385,Z7070,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3550,(R (R Z7097 u21 21) u85 85),(R u65 Z21 65)⟩,⟨Z924,(R (R Z4757 u8 8) u72 72),Z7846,Z924⟩,⟨Z1628,Z5442,Z1628,Z1628⟩,⟨(R (R Z2673 u36 36) u56 56),Z6476,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3825,Z7350,(R u37 (R u1 Z212 1) 37)⟩,⟨Z1133,(R (R (R Z4839 u8 8) u36 36) u72 72),Z1133,Z1133⟩,⟨(R u104 (R u101 Z1932 101) 104),(R Z5710 u36 36),(R u104 (R u101 Z1932 101) 104),(R u104 (R u101 Z1932 101) 104)⟩,⟨Z2847,Z6716,Z2847,Z2847⟩⟩,⟨⟨(R u74 Z592 74),Z4112,Z7487,(R u74 Z592 74)⟩,⟨(R Z1330 u10 10),(R Z5016 u36 36),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u44 Z2242 44),Z5986,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u44 Z3069 44),Z6843,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z759,Z4528,(R (R Z7623 u21 21) u85 85),Z759⟩,⟨Z1508,Z5184,Z1508,Z1508⟩,⟨Z2445,Z6276,Z2445,Z2445⟩,⟨Z3280,(R (R Z6969 u21 21) u85 85),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3603,Z7132,(R u1 Z38 1)⟩,⟨(R u91 Z970 91),(R (R Z4775 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1652,(R Z5472 u36 36),Z1652,Z1652⟩,⟨Z2693,Z6520,Z2693,Z2693⟩⟩,⟨⟨(R Z321 u8 8),Z3881,Z7392,(R Z321 u8 8)⟩,⟨Z1158,(R (R (R Z4861 u8 8) u36 36) u72 72),Z1158,Z1158⟩,⟨(R u37 Z1974 37),(R Z5761 u36 36),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u120 (R u104 Z2902 104) 120),Z6743,(R u120 (R u104 Z2902 104) 120),(R u120 (R u104 Z2902 104) 120)⟩⟩,⟨⟨Z647,Z4182,Z7510,Z647⟩,⟨(R u91 Z1383 91),Z5079,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2325,Z6044,Z2325,Z2325⟩,⟨(R u121 Z3143 121),Z6881,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z781,Z4594,Z7650,Z781⟩,⟨Z1527,(R Z5317 u36 36),Z1527,Z1527⟩,⟨(R u121 Z2523 121),Z6334,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨(R u120 Z3304 120),Z6999,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3649,Z7169,(R u1 Z89 1)⟩,⟨Z1013,(R (R Z4793 u8 8) u72 72),Z1013,Z1013⟩,⟨Z1752,Z5498,Z1752,Z1752⟩,⟨Z2771,(R Z6654 u46 46),Z2771,Z2771⟩⟩,⟨⟨(R u74 Z488 74),(R (R (R Z4010 u8 8) u36 36) u72 72),(R (R Z7418 u21 21) u85 85),(R u74 Z488 74)⟩,⟨Z1202,(R (R Z4881 u8 8) u72 72),Z1202,Z1202⟩,⟨(R u121 Z2096 121),Z5817,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2940 121),(R Z6787 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z700,Z4302,Z7559,Z700⟩,⟨(R u27 Z1403 27),Z5101,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2379,Z6096,Z2379,Z2379⟩,⟨Z3200,Z6927,Z3200,Z3200⟩⟩,⟨⟨Z810,Z4666,(R Z7720 u46 46),Z810⟩,⟨Z1545,Z5370,Z1545,Z1545⟩,⟨Z2577,Z6392,Z2577,Z2577⟩,⟨Z3353,Z7036,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3756,(R (R Z7322 u21 21) u85 85),(R (R Z166 u8 8) u36 36)⟩,⟨Z1038,(R (R Z4811 u8 8) u72 72),Z1038,Z1038⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),Z5572,(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,⟨Z2796,Z6690,Z2796,Z2796⟩⟩,⟨⟨(R u74 Z510 74),Z4054,Z7448,(R u74 Z510 74)⟩,⟨(R u120 Z1240 120),Z4910,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R Z2164 u108 108),Z5856,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 Z2975 121),(R (R (R Z6812 u21 21) u46 46) u85 85),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u74 Z716 74),Z4396,(R (R Z7583 u21 21) u85 85),(R u74 Z716 74)⟩,⟨Z1476,(R Z5152 u36 36),Z1476,Z1476⟩,⟨Z2412,Z6158,Z2412,Z2412⟩,⟨Z3247,Z6947,Z3247,Z3247⟩⟩,⟨⟨Z896,(R (R Z4737 u8 8) u72 72),Z7766,Z896⟩,⟨(R u91 Z1580 91),Z5398,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u35 Z2600 35),(R (R Z6434 u21 21) u85 85),(R u35 Z2600 35),(R u35 Z2600 35)⟩,⟨Z3441,Z7078,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3568,(R (R Z7104 u21 21) u85 85),(R u65 Z25 65)⟩,⟨Z929,(R (R Z4761 u8 8) u72 72),Z7850,Z929⟩,⟨Z1636,Z5452,Z1636,Z1636⟩,⟨(R u120 Z2678 120),Z6480,(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨Z247,Z3854,Z7358,Z247⟩,⟨Z1137,(R (R Z4846 u8 8) u72 72),Z1137,Z1137⟩,⟨(R u101 Z1936 101),Z5720,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u120 Z2889 120),Z6720,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R u74 Z603 74),Z4142,(R (R Z7491 u21 21) u85 85),(R u74 Z603 74)⟩,⟨(R u74 Z1347 74),Z5026,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6016,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R Z3101 u108 108),Z6847,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z765,Z4550,(R (R Z7627 u21 21) u85 85),Z765⟩,⟨Z1512,(R Z5198 u36 36),Z1512,Z1512⟩,⟨Z2465,Z6289,Z2465,Z2465⟩,⟨(R Z3290 u56 56),Z6977,(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3619,Z7136,(R u1 Z45 1)⟩,⟨(R u91 Z979 91),(R (R Z4781 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1656,Z5478,Z1656,Z1656⟩,⟨(R u37 Z2708 37),Z6526,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z343,(R (R Z3974 u8 8) u72 72),Z7396,Z343⟩,⟨Z1180,(R (R (R Z4866 u8 8) u36 36) u72 72),Z1180,Z1180⟩,⟨(R u101 Z1998 101),(R Z5769 u36 36),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u120 Z2907 120),Z6747,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z666,Z4242,Z7519,Z666⟩,⟨(R u91 Z1388 91),Z5085,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2361,(R (R Z6052 u21 21) u85 85),Z2361,Z2361⟩,⟨Z3155,Z6887,Z3155,Z3155⟩⟩,⟨⟨Z790,Z4612,(R Z7676 u46 46),Z790⟩,⟨Z1533,Z5322,Z1533,Z1533⟩,⟨Z2537,(R (R Z6350 u21 21) u85 85),Z2537,Z2537⟩,⟨(R u120 Z3308 120),(R Z7024 u46 46),(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),Z3665,Z7297,(R u35 (R u1 Z104 1) 35)⟩,⟨Z1021,(R (R Z4798 u8 8) u72 72),Z1021,Z1021⟩,⟨Z1762,Z5508,Z1762,Z1762⟩,⟨(R Z2778 u38 38),(R Z6664 u46 46),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u74 Z495 74),(R (R Z4018 u8 8) u72 72),(R (R Z7422 u21 21) u85 85),(R u74 Z495 74)⟩,⟨(R Z1223 u56 56),(R (R Z4886 u8 8) u72 72),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u121 Z2109 121),Z5829,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2944 121),(R (R Z6793 u21 21) u85 85),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u74 Z704 74),Z4326,Z7564,(R u74 Z704 74)⟩,⟨(R u91 Z1424 91),Z5125,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2385,Z6112,Z2385,Z2385⟩,⟨Z3204,Z6931,Z3204,Z3204⟩⟩,⟨⟨Z819,Z4684,(R Z7754 u46 46),Z819⟩,⟨Z1549,(R Z5374 u36 36),Z1549,Z1549⟩,⟨Z2582,(R (R Z6402 u21 21) u85 85),Z2582,Z2582⟩,⟨Z3372,(R Z7062 u46 46),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z177,Z3780,(R (R Z7329 u21 21) u85 85),Z177⟩,⟨Z1095,(R (R (R Z4816 u8 8) u36 36) u72 72),Z1095,Z1095⟩,⟨(R u101 Z1892 101),Z5596,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2824,Z6695,Z2824,Z2824⟩⟩,⟨⟨(R u91 Z541 91),Z4078,Z7452,(R u91 Z541 91)⟩,⟨Z1254,Z4943,Z1254,Z1254⟩,⟨(R Z2219 u108 108),Z5866,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2979 121),(R (R Z6816 u21 21) u85 85),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z726,Z4412,(R (R Z7587 u21 21) u85 85),Z726⟩,⟨(R Z1495 u85 85),Z5160,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2421,Z6233,Z2421,Z2421⟩,⟨Z3260,Z6954,Z3260,Z3260⟩⟩,⟨⟨Z906,(R (R (R Z4741 u8 8) u36 36) u72 72),(R Z7834 u46 46),Z906⟩,⟨(R u91 Z1590 91),Z5410,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2642,(R (R Z6440 u21 21) u85 85),Z2642,Z2642⟩,⟨Z3469,(R (R Z7082 u21 21) u85 85),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3574,(R Z7112 u46 46),(R u65 Z29 65)⟩,⟨Z933,(R (R Z4766 u8 8) u72 72),Z933,Z933⟩,⟨Z1644,Z5458,Z1644,Z1644⟩,⟨(R u120 Z2684 120),Z6486,(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3866,(R Z7383 u46 46),(R (R Z271 u8 8) u38 38)⟩,⟨Z1141,(R (R Z4851 u8 8) u72 72),Z1141,Z1141⟩,⟨(R u101 Z1940 101),Z5733,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u120 Z2894 120),Z6728,(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨Z618,Z4156,(R (R Z7498 u21 21) u85 85),Z618⟩,⟨(R u74 Z1353 74),Z5039,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u101 Z2307 101),Z6024,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z3112 57),(R Z6872 u46 46),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z772,(R Z4564 u36 36),(R (R Z7631 u21 21) u85 85),Z772⟩,⟨Z1516,Z5213,Z1516,Z1516⟩,⟨(R u104 Z2475 104),(R (R Z6297 u21 21) u85 85),(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨(R u120 Z3295 120),Z6982,(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3635,(R Z7161 u46 46),(R u65 Z65 65)⟩,⟨Z989,(R (R Z4785 u8 8) u72 72),Z989,Z989⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5487,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u101 Z2732 101),Z6554,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z350 u72 72),(R (R Z3982 u8 8) u72 72),Z7400,(R Z350 u72 72)⟩,⟨Z1194,(R (R Z4870 u8 8) u72 72),Z1194,Z1194⟩,⟨(R u120 (R u104 Z2043 104) 120),(R Z5780 u36 36),(R u120 (R u104 Z2043 104) 120),(R u120 (R u104 Z2043 104) 120)⟩,⟨(R u121 Z2932 121),Z6769,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z671,Z4258,Z7528,Z671⟩,⟨(R u91 Z1392 91),Z5091,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2367,(R Z6078 u46 46),Z2367,Z2367⟩,⟨(R Z3181 u46 46),Z6896,(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩,⟨⟨(R Z799 u8 8),Z4632,Z7682,(R Z799 u8 8)⟩,⟨Z1537,Z5327,Z1537,Z1537⟩,⟨Z2557,Z6358,Z2557,Z2557⟩,⟨Z3317,Z7028,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3727,(R (R Z7307 u21 21) u85 85),(R u65 Z125 65)⟩,⟨Z1028,(R (R Z4802 u8 8) u72 72),Z1028,Z1028⟩,⟨(R (R u35 (R Z1788 u33 33) 35) u36 36),Z5540,(R (R u35 (R Z1788 u33 33) 35) u36 36),(R (R u35 (R Z1788 u33 33) 35) u36 36)⟩,⟨(R u120 Z2783 120),Z6674,(R u120 Z2783 120),(R u120 Z2783 120)⟩⟩,⟨⟨(R u74 Z499 74),(R (R Z4026 u8 8) u72 72),Z7430,(R u74 Z499 74)⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z4891 u8 8) u72 72),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u44 Z2131 44),Z5844,(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨(R u57 Z2949 57),(R Z6800 u46 46),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u74 Z708 74),Z4338,(R (R (R Z7572 u21 21) u46 46) u85 85),(R u74 Z708 74)⟩,⟨(R u91 Z1428 91),Z5135,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2398,Z6124,Z2398,Z2398⟩,⟨Z3208,Z6935,Z3208,Z3208⟩⟩,⟨⟨(R Z827 u72 72),Z4722,(R Z7758 u46 46),(R Z827 u72 72)⟩,⟨Z1553,(R Z5380 u36 36),Z1553,Z1553⟩,⟨Z2586,(R (R Z6410 u21 21) u85 85),Z2586,Z2586⟩,⟨Z3378,Z7066,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3811,(R Z7337 u46 46),(R Z188 u72 72)⟩,⟨Z1109,(R (R Z4823 u8 8) u72 72),Z1109,Z1109⟩,⟨(R u101 Z1896 101),(R Z5664 u36 36),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2831 u56 56),Z6702,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u91 Z550 91),Z4090,(R Z7477 u46 46),(R u91 Z550 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4956 u36 36),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2226 44),Z5956,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6824,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z739,Z4444,(R (R Z7594 u21 21) u85 85),Z739⟩,⟨Z1500,Z5171,Z1500,Z1500⟩,⟨Z2430,(R (R Z6244 u21 21) u85 85),Z2430,Z2430⟩,⟨Z3265,Z6958,Z3265,Z3265⟩⟩,⟨⟨Z911,(R (R Z4746 u8 8) u72 72),(R Z7838 u46 46),Z911⟩,⟨(R u91 Z1597 91),Z5417,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2647,(R (R Z6445 u21 21) u85 85),Z2647,Z2647⟩,⟨Z3495,(R Z7089 u46 46),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3545,Z7094,(R (R u1 Z18 1) u33 33)⟩,⟨Z920,(R (R Z4752 u8 8) u72 72),Z7843,Z920⟩,⟨Z1622,Z5436,Z1622,Z1622⟩,⟨(R (R Z2668 u36 36) u56 56),Z6456,(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩⟩,⟨⟨(R Z193 u72 72),Z3821,Z7343,(R Z193 u72 72)⟩,⟨Z1114,(R (R (R Z4828 u8 8) u36 36) u72 72),Z1114,Z1114⟩,⟨(R u101 Z1902 101),Z5693,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u120 Z2839 120),Z6712,(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨Z560,Z4102,Z7484,Z560⟩,⟨Z1307,Z5005,Z1307,Z1307⟩,⟨(R u44 Z2235 44),(R (R Z5980 u21 21) u85 85),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6836,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z755,(R Z4516 u36 36),(R (R (R Z7620 u21 21) u46 46) u85 85),Z755⟩,⟨Z1505,Z5178,Z1505,Z1505⟩,⟨Z2435,(R Z6272 u46 46),Z2435,Z2435⟩,⟨Z3274,(R (R Z6966 u21 21) u85 85),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3594,(R Z7122 u46 46),(R u65 Z34 65)⟩,⟨(R u27 Z945 27),(R (R Z4772 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1649,(R Z5465 u36 36),Z1649,Z1649⟩,⟨(R u120 Z2690 120),(R Z6512 u46 46),(R u120 Z2690 120),(R u120 Z2690 120)⟩⟩,⟨⟨(R Z297 u72 72),Z3876,Z7388,(R Z297 u72 72)⟩,⟨(R Z1146 u85 85),(R (R Z4857 u8 8) u72 72),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u37 (R u35 Z1971 35) 37),Z5744,(R u37 (R u35 Z1971 35) 37),(R u37 (R u35 Z1971 35) 37)⟩,⟨(R u120 (R u104 Z2899 104) 120),Z6736,(R u120 (R u104 Z2899 104) 120),(R u120 (R u104 Z2899 104) 120)⟩⟩,⟨⟨Z642,Z4170,(R Z7506 u46 46),Z642⟩,⟨(R u91 Z1380 91),Z5073,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2317 101),Z6031,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3137 121),Z6878,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z777,(R Z4582 u36 36),Z7647,Z777⟩,⟨Z1521,(R Z5225 u36 36),Z1521,Z1521⟩,⟨(R u57 Z2490 57),Z6312,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R u120 Z3301 120),(R Z6995 u46 46),(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3644,Z7166,(R u74 (R u65 Z70 65) 74)⟩,⟨Z1005,(R (R Z4790 u8 8) u72 72),Z1005,Z1005⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),Z5494,(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,⟨Z2753,Z6564,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4002 u8 8) u72 72),(R (R Z7412 u21 21) u85 85),(R u65 Z443 65)⟩,⟨Z1199,(R (R Z4876 u8 8) u72 72),Z1199,Z1199⟩,⟨(R u120 (R u104 Z2054 104) 120),Z5793,(R u120 (R u104 Z2054 104) 120),(R u120 (R u104 Z2054 104) 120)⟩,⟨(R u121 Z2937 121),Z6778,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z694 u10 10) u46 46),Z4284,(R Z7555 u46 46),(R (R Z694 u10 10) u46 46)⟩,⟨(R u27 Z1398 27),Z5097,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2376,Z6090,Z2376,Z2376⟩,⟨Z3196,(R (R Z6919 u21 21) u85 85),Z3196,Z3196⟩⟩,⟨⟨Z806,Z4656,Z7695,Z806⟩,⟨Z1542,Z5361,Z1542,Z1542⟩,⟨Z2571,Z6382,Z2571,Z2571⟩,⟨Z3341,Z7033,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3753,Z7319,(R (R Z163 u8 8) u36 36)⟩,⟨Z1035,(R (R Z4807 u8 8) u72 72),Z1035,Z1035⟩,⟨(R (R Z1868 u99 99) u108 108),(R Z5549 u36 36),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u120 Z2792 120),Z6682,(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨(R u74 Z507 74),(R (R Z4044 u8 8) u72 72),Z7440,(R u74 Z507 74)⟩,⟨(R u120 Z1234 120),(R (R Z4901 u8 8) u72 72),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u74 Z2161 74),Z5852,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u57 Z2955 57),(R (R Z6806 u21 21) u85 85),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z713,Z4378,(R (R Z7577 u21 21) u85 85),Z713⟩,⟨(R Z1469 u21 21),Z5147,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2407,Z6154,Z2407,Z2407⟩,⟨Z3233,Z6944,Z3233,Z3233⟩⟩,⟨⟨(R u65 Z872 65),(R (R Z4734 u8 8) u72 72),Z7763,(R u65 Z872 65)⟩,⟨(R u27 Z1566 27),Z5390,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2591,(R (R Z6429 u21 21) u85 85),Z2591,Z2591⟩,⟨Z3386,Z7072,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3551,(R (R (R Z7101 u21 21) u46 46) u85 85),(R u65 Z22 65)⟩,⟨Z925,(R (R (R Z4758 u8 8) u36 36) u72 72),Z7847,Z925⟩,⟨Z1629,Z5443,Z1629,Z1629⟩,⟨(R u120 Z2674 120),Z6477,(R u120 Z2674 120),(R u120 Z2674 120)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3830,Z7351,(R u101 (R u65 Z227 65) 101)⟩,⟨Z1134,(R (R Z4840 u8 8) u72 72),Z1134,Z1134⟩,⟨(R u104 (R u101 Z1933 101) 104),(R Z5714 u36 36),(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,⟨Z2858,Z6717,Z2858,Z2858⟩⟩,⟨⟨(R u74 Z593 74),Z4114,Z7488,(R u74 Z593 74)⟩,⟨(R Z1331 u10 10),(R Z5018 u36 36),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u44 (R Z2244 u36 36) 44),Z5990,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨Z3074,Z6844,Z3074,Z3074⟩⟩,⟨⟨Z760,Z4542,(R (R Z7624 u21 21) u85 85),Z760⟩,⟨Z1509,Z5190,Z1509,Z1509⟩,⟨(R u44 Z2454 44),Z6280,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3283,(R (R Z6970 u21 21) u85 85),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3613,Z7133,(R u1 Z39 1)⟩,⟨(R u91 Z971 91),(R (R Z4776 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1653,Z5473,Z1653,Z1653⟩,⟨Z2697,Z6522,Z2697,Z2697⟩⟩,⟨⟨(R Z322 u8 8),Z3882,Z7393,(R Z322 u8 8)⟩,⟨Z1167,(R (R (R Z4862 u8 8) u36 36) u72 72),Z1167,Z1167⟩,⟨(R u104 (R u101 Z1986 101) 104),(R Z5763 u36 36),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R u120 Z2903 120),Z6744,(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨Z648,Z4210,Z7512,Z648⟩,⟨(R u91 Z1384 91),Z5081,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2356,Z6046,Z2356,Z2356⟩,⟨(R u121 Z3144 121),Z6882,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z783,Z4596,(R Z7673 u46 46),Z783⟩,⟨Z1528,Z5318,Z1528,Z1528⟩,⟨(R u121 Z2525 121),Z6336,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R u120 Z3305 120),Z7000,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z3651,Z7171,(R u35 (R u1 Z92 1) 35)⟩,⟨Z1016,(R (R Z4794 u8 8) u72 72),Z1016,Z1016⟩,⟨Z1753,Z5500,Z1753,Z1753⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z6656 u46 46),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u74 Z489 74),(R (R (R Z4012 u8 8) u36 36) u72 72),(R (R Z7419 u21 21) u85 85),(R u74 Z489 74)⟩,⟨Z1203,(R (R Z4882 u8 8) u72 72),Z1203,Z1203⟩,⟨(R u121 Z2100 121),Z5818,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2941 121),Z6789,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z701,Z4308,Z7560,Z701⟩,⟨(R u91 Z1421 91),(R Z5105 u36 36),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2380,Z6098,Z2380,Z2380⟩,⟨Z3201,Z6928,Z3201,Z3201⟩⟩,⟨⟨Z813,Z4668,(R Z7721 u46 46),Z813⟩,⟨Z1546,Z5371,Z1546,Z1546⟩,⟨Z2579,Z6394,Z2579,Z2579⟩,⟨Z3355,(R (R Z7055 u21 21) u85 85),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3757,(R (R (R Z7326 u21 21) u46 46) u85 85),(R (R Z167 u8 8) u36 36)⟩,⟨Z1039,(R (R Z4812 u8 8) u72 72),Z1039,Z1039⟩,⟨(R u101 Z1889 101),Z5574,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2797,Z6691,Z2797,Z2797⟩⟩,⟨⟨(R u74 Z511 74),Z4060,Z7449,(R u74 Z511 74)⟩,⟨(R u120 Z1242 120),Z4914,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2170,Z5860,Z2170,Z2170⟩,⟨(R u121 Z2976 121),(R (R Z6813 u21 21) u85 85),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z717,Z4402,(R (R Z7584 u21 21) u85 85),Z717⟩,⟨Z1477,(R Z5154 u36 36),Z1477,Z1477⟩,⟨Z2414,Z6159,Z2414,Z2414⟩,⟨Z3257,Z6948,Z3257,Z3257⟩⟩,⟨⟨Z898,(R (R Z4738 u8 8) u72 72),Z7767,Z898⟩,⟨(R u91 Z1584 91),Z5400,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2616,(R (R Z6435 u21 21) u85 85),Z2616,Z2616⟩,⟨Z3443,Z7079,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3569,(R (R Z7105 u21 21) u85 85),(R u65 Z26 65)⟩,⟨Z930,(R (R Z4762 u8 8) u72 72),Z7851,Z930⟩,⟨Z1640,(R Z5454 u36 36),Z1640,Z1640⟩,⟨(R u120 Z2679 120),Z6482,(R u120 Z2679 120),(R u120 Z2679 120)⟩⟩,⟨⟨Z264,Z3858,Z7359,Z264⟩,⟨Z1138,(R (R Z4847 u8 8) u72 72),Z1138,Z1138⟩,⟨(R u101 Z1937 101),Z5725,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u120 (R u104 Z2891 104) 120),(R Z6725 u46 46),(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩⟩,⟨⟨(R u74 Z605 74),(R Z4150 u36 36),(R (R (R Z7495 u21 21) u46 46) u85 85),(R u74 Z605 74)⟩,⟨(R u74 Z1350 74),Z5029,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2276,Z6018,Z2276,Z2276⟩,⟨(R Z3102 u108 108),(R Z6869 u46 46),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z768,Z4552,(R (R Z7628 u21 21) u85 85),Z768⟩,⟨Z1513,Z5199,Z1513,Z1513⟩,⟨(R u104 Z2469 104),Z6290,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨(R u120 Z3292 120),Z6978,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3620,(R Z7158 u46 46),(R u65 Z62 65)⟩,⟨(R u91 Z980 91),(R (R Z4782 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1657,Z5480,Z1657,Z1657⟩,⟨(R u37 Z2712 37),Z6528,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z3976 u8 8) u72 72),Z7397,(R Z347 u72 72)⟩,⟨Z1182,(R (R (R Z4867 u8 8) u36 36) u72 72),Z1182,Z1182⟩,⟨(R u101 Z1999 101),(R Z5771 u36 36),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 Z2929 57),Z6765,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z668,Z4246,Z7520,Z668⟩,⟨(R u91 Z1389 91),Z5086,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2362,Z6056,Z2362,Z2362⟩,⟨Z3158,(R (R Z6888 u21 21) u85 85),Z3158,Z3158⟩⟩,⟨⟨Z793,Z4622,Z7678,Z793⟩,⟨Z1534,Z5324,Z1534,Z1534⟩,⟨Z2541,(R (R Z6352 u21 21) u85 85),Z2541,Z2541⟩,⟨Z3309,(R Z7025 u46 46),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3668,(R Z7301 u46 46),(R u65 Z115 65)⟩,⟨Z1025,(R (R Z4799 u8 8) u72 72),Z1025,Z1025⟩,⟨Z1763,(R Z5511 u36 36),Z1763,Z1763⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z6666 u46 46),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R u74 Z496 74),(R (R Z4020 u8 8) u72 72),Z7424,(R u74 Z496 74)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z4887 u8 8) u72 72),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2112,Z5830,Z2112,Z2112⟩,⟨(R u121 Z2945 121),Z6794,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z705,Z4328,Z7565,Z705⟩,⟨(R u91 Z1425 91),Z5127,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2388,Z6114,Z2388,Z2388⟩,⟨Z3205,Z6932,Z3205,Z3205⟩⟩,⟨⟨Z822,Z4688,(R Z7755 u46 46),Z822⟩,⟨Z1550,(R Z5376 u36 36),Z1550,Z1550⟩,⟨Z2583,(R (R Z6404 u21 21) u85 85),Z2583,Z2583⟩,⟨Z3373,Z7063,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z181,Z3786,(R (R Z7330 u21 21) u85 85),Z181⟩,⟨Z1106,(R (R Z4819 u8 8) u72 72),Z1106,Z1106⟩,⟨(R u101 Z1893 101),Z5606,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R Z2827 u56 56),Z6696,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4084 u36 36),(R Z7474 u46 46),(R u91 Z544 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4944,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R Z2220 u99 99) u108 108),Z5868,(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,⟨(R u121 Z2980 121),(R (R Z6817 u21 21) u85 85),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z728,(R Z4432 u36 36),(R (R (R Z7591 u21 21) u46 46) u85 85),Z728⟩,⟨Z1496,Z5162,Z1496,Z1496⟩,⟨Z2424,Z6237,Z2424,Z2424⟩,⟨Z3262,Z6955,Z3262,Z3262⟩⟩,⟨⟨Z908,(R (R Z4742 u8 8) u72 72),(R Z7835 u46 46),Z908⟩,⟨(R u91 Z1591 91),Z5411,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2644 u99 99),(R (R Z6441 u21 21) u85 85),(R Z2644 u99 99),(R Z2644 u99 99)⟩,⟨Z3470,Z7083,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3575,Z7113,(R u65 Z30 65)⟩,⟨Z934,(R (R Z4767 u8 8) u72 72),Z934,Z934⟩,⟨Z1645,Z5461,Z1645,Z1645⟩,⟨(R u120 Z2685 120),Z6488,(R u120 Z2685 120),(R u120 Z2685 120)⟩⟩,⟨⟨(R Z272 u38 38),Z3868,(R Z7384 u46 46),(R Z272 u38 38)⟩,⟨(R Z1142 u85 85),(R (R Z4852 u8 8) u72 72),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z1941 101),Z5735,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u120 (R u104 Z2895 104) 120),Z6729,(R u120 (R u104 Z2895 104) 120),(R u120 (R u104 Z2895 104) 120)⟩⟩,⟨⟨Z621,Z4158,(R (R Z7499 u21 21) u85 85),Z621⟩,⟨Z1355,Z5048,Z1355,Z1355⟩,⟨(R u101 Z2310 101),Z6026,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z3117 57),(R Z6873 u46 46),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z773,(R Z4568 u36 36),(R (R Z7632 u21 21) u85 85),Z773⟩,⟨Z1517,Z5214,Z1517,Z1517⟩,⟨(R u104 Z2476 104),(R (R Z6298 u21 21) u85 85),(R u104 Z2476 104),(R u104 Z2476 104)⟩,⟨Z3297,(R Z6986 u46 46),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3637,(R Z7162 u46 46),(R u74 (R u65 Z66 65) 74)⟩,⟨Z995,(R (R Z4786 u8 8) u72 72),Z995,Z995⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5488,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u101 Z2734 101),Z6556,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z352,(R (R Z3992 u8 8) u72 72),Z7401,Z352⟩,⟨(R Z1195 u85 85),(R (R Z4871 u8 8) u72 72),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u120 (R u104 Z2045 104) 120),(R Z5786 u36 36),(R u120 (R u104 Z2045 104) 120),(R u120 (R u104 Z2045 104) 120)⟩,⟨(R u121 Z2933 121),(R Z6773 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z673,Z4270,Z7529,Z673⟩,⟨(R u91 Z1393 91),(R Z5092 u36 36),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2368,(R Z6080 u46 46),Z2368,Z2368⟩,⟨(R Z3183 u46 46),Z6897,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R Z801 u8 8),Z4638,Z7683,(R Z801 u8 8)⟩,⟨Z1538,(R Z5330 u36 36),Z1538,Z1538⟩,⟨Z2560,Z6360,Z2560,Z2560⟩,⟨Z3321,Z7029,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3729,Z7308,(R u65 Z126 65)⟩,⟨Z1029,(R (R (R Z4803 u8 8) u36 36) u72 72),Z1029,Z1029⟩,⟨(R u104 Z1856 104),(R Z5544 u36 36),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2784,Z6676,Z2784,Z2784⟩⟩,⟨⟨(R u74 Z500 74),(R (R Z4032 u8 8) u72 72),Z7431,(R u74 Z500 74)⟩,⟨Z1228,(R (R Z4892 u8 8) u72 72),Z1228,Z1228⟩,⟨Z2148,Z5845,Z2148,Z2148⟩,⟨(R u57 Z2950 57),Z6801,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u74 Z709 74),Z4342,(R (R Z7573 u21 21) u85 85),(R u74 Z709 74)⟩,⟨(R u91 Z1429 91),Z5136,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2401,Z6130,Z2401,Z2401⟩,⟨Z3209,(R Z6940 u46 46),Z3209,Z3209⟩⟩,⟨⟨(R Z828 u72 72),Z4724,Z7759,(R Z828 u72 72)⟩,⟨(R u27 Z1559 27),(R Z5381 u36 36),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2587,(R (R Z6412 u21 21) u85 85),Z2587,Z2587⟩,⟨Z3380,Z7067,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3813,Z7338,(R Z189 u72 72)⟩,⟨Z1110,(R (R Z4824 u8 8) u72 72),Z1110,Z1110⟩,⟨(R u101 Z1897 101),(R Z5667 u36 36),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2832,Z6704,Z2832,Z2832⟩⟩,⟨⟨(R u91 Z554 91),Z4092,(R Z7478 u46 46),(R u91 Z554 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4957,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2227 44),Z5974,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6825,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z751,Z4464,(R (R Z7595 u21 21) u85 85),Z751⟩,⟨Z1501,Z5173,Z1501,Z1501⟩,⟨Z2431,Z6245,Z2431,Z2431⟩,⟨Z3267,(R (R Z6959 u21 21) u85 85),Z3267,Z3267⟩⟩,⟨⟨Z913,(R (R Z4748 u8 8) u72 72),(R Z7839 u46 46),Z913⟩,⟨(R u91 Z1598 91),(R Z5421 u36 36),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2649,(R (R Z6446 u21 21) u85 85),Z2649,Z2649⟩,⟨Z3508,Z7090,Z3508,Z3508⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40073 ok40073)
